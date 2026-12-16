module

public import PoolProbe.HeatOffDiagonal
public import PoolProbe.VelocityCutoff
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Odd derivative kernels on concentric parabolic shells

The spatial cutoff is even. Consequently subtraction of a different spatial
mean on each shell is valid even on the outermost shell, where the cutoff is
not constant. No time regularity of that mean enters the cancellation.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Real

def shell (θ r : ℝ) := Q r \ Q (θ * r)

theorem shell_measurable (θ r : ℝ) : MeasurableSet (shell θ r) :=
  (measurableSet_ball.prod measurableSet_Ioo).diff (measurableSet_ball.prod measurableSet_Ioo)

theorem dKernel_odd (i : Fin 3) (s : ℝ) (y : Space) :
    dKernel i s (-y) = -dKernel i s y := by
  have he : shifted (kernel s) 0 = kernel s := by
    funext x
    rw [shifted, zero_sub, kernel, TauCeti.heatKernel_neg]
  have h := shift_partial (g := kernel s) (TauCeti.contDiff_heatKernel s) 0 (-y) i
  rwa [he, zero_sub, neg_neg] at h

def mirror : SpaceTime ≃ᵐ SpaceTime :=
  (MeasurableEquiv.neg Space).prodCongr (MeasurableEquiv.refl ℝ)

theorem mirror_preserves : MeasurePreserving mirror volume volume :=
  MeasurePreserving.prod (Measure.measurePreserving_neg (volume : Measure Space))
    (MeasurePreserving.id (volume : Measure ℝ))

theorem mirror_mem (θ r : ℝ) (z : SpaceTime) : mirror z ∈ shell θ r ↔ z ∈ shell θ r := by
  change (-z.1, z.2) ∈ shell θ r ↔ _
  simp only [shell, mem_sdiff, Q, cylinder, mem_prod, mem_ball, dist_zero_right, norm_neg]

theorem odd_shell_integral (θ r : ℝ) (f : ScalarField)
    (h : ∀ z ∈ shell θ r, f (mirror z) = -f z) : (∫ z in shell θ r, f z) = 0 := by
  let g := (shell θ r).indicator f
  have hg (z : SpaceTime) : g (mirror z) = -g z := by
    by_cases hz : z ∈ shell θ r
    · simp only [g, indicator_of_mem hz, indicator_of_mem ((mirror_mem θ r z).mpr hz), h z hz]
    · simp only [g, indicator_of_notMem hz,
        indicator_of_notMem (mt (mirror_mem θ r z).mp hz), neg_zero]
  have he := mirror_preserves.integral_comp' g
  simp_rw [hg, integral_neg] at he
  rw [← integral_indicator (shell_measurable θ r)]
  change (∫ z, g z) = 0
  linarith only [he]

theorem weighted_odd (j : Fin 3) (z : SpaceTime) :
    dKernel j (-(mirror z).2) (-(mirror z).1) * velocityCut (mirror z) =
      -(dKernel j (-z.2) (-z.1) * velocityCut z) := by
  change dKernel j (-z.2) (- -z.1) * (spaceCut (-z.1) * timeCut z.2) = _
  rw [dKernel_odd j _ (-z.1), spaceCut.neg, neg_mul]
  rfl

theorem shell_separation {θ r : ℝ} {z : SpaceTime} (hz : z ∈ shell θ r) :
    (θ * r) ^ 2 ≤ -z.2 ∨ θ * r ≤ ‖z.1‖ := by
  by_contra! h
  exact hz.2 ⟨mem_ball.mpr (by rw [dist_zero_right]; exact h.2),
    by linarith only [h.1], hz.1.2.2⟩

theorem shell_gaussian {θ : ℝ} (hθ : 0 < θ) : ∃ D : ℝ, 0 < D ∧
    ∀ {r s a : ℝ}, 0 < r → 0 < s → ((θ * r) ^ 2 ≤ s ∨ θ * r ≤ a) →
      (r ^ 2 / s) ^ 2 * exp (-a ^ 2 / (8 * s)) ≤ D := by
  obtain ⟨M, hM, hb⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 < θ ^ 2 / 8)
  refine ⟨max ((θ ^ 2)⁻¹ ^ 2) M, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro r s a hr hs hd
  rcases hd with h | h
  · have he : exp (-a ^ 2 / (8 * s)) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hv : r ^ 2 / s ≤ (θ ^ 2)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hs (by positivity), one_mul, mul_comm, ← mul_pow]
      exact h
    exact (mul_le_of_le_one_right (sq_nonneg _) he).trans
      ((pow_le_pow_left₀ (by positivity) hv 2).trans (le_max_left _ _))
  · have he : -a ^ 2 / (8 * s) ≤ -(θ ^ 2 / 8 * (r ^ 2 / s)) := by
      rw [neg_div, neg_le_neg_iff]
      calc
        _ = (θ * r) ^ 2 / (8 * s) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    have hv := hb (r ^ 2 / s) (by positivity)
    rw [Real.rpow_two] at hv
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sq_nonneg _)).trans
      (hv.trans (le_max_right _ _))

theorem shell_kernel {θ : ℝ} (hθ : 0 < θ) : ∃ K : ℝ, 0 < K ∧
    ∀ {r : ℝ}, 0 < r → ∀ z ∈ shell θ r, ∀ j, ‖dKernel j (-z.2) (-z.1)‖ ≤ K / r ^ 4 := by
  obtain ⟨D, hD, hb⟩ := shell_gaussian hθ
  obtain ⟨L, hL, h⟩ := gaussian 1
  refine ⟨L * D, by positivity, ?_⟩
  intro r hr z hz j
  have hs := neg_pos.mpr hz.1.2.2
  have he := hb hr hs (shell_separation hz)
  refine (dKernel_norm j _ _).trans ((h _ hs (-z.1)).trans ?_)
  rw [norm_neg, show (-((3 : ℝ) + (1 : ℕ)) / 2) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hs.le, Real.rpow_two, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he hL.le)
  ring

end DoubleExp.Pool.HeatKernel
