module

public import DoubleExp.Mass.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The terminal weight and its integrable spatial envelope

Both transitions have fixed width one. The transverse multiplier is the square of
the already differentiated restart amplitude at scale one.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Set MeasureTheory Real Filter
open scoped Topology ENNReal

def ψ (L : ℝ) := Slab.cutoff 0 (L / η)
def mu : ScalarField := Restart.multiplier 1 * Restart.multiplier 1
def weight (L : ℝ) : ScalarField := Conj.Cut.static (ψ L) * mu
def majorant (L : ℝ) := (region L).indicator (fun y ↦ mu (y, 0))

variable {L D : ℝ} {y : Space}

theorem psi_eq (L : ℝ) (y : Space) :
    ψ L y = smoothTransition (y 0 - 1) - smoothTransition (y 0 - (L - 2)) := by
  have he : Slab.right (L / η) = L := mul_div_cancel₀ _ Slab.η_pos.ne'
  simp only [ψ, Slab.cutoff, Slab.liftAxis, Slab.transitions, he, zero_add]

theorem psi_smooth (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ψ L) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space ↦ x 0) := (Gauss.proj 0).contDiff
  unfold ψ Slab.cutoff Slab.liftAxis Slab.transitions
  fun_prop

theorem psi_range (hl : 32 ≤ L) (y : Space) : 0 ≤ ψ L y ∧ ψ L y ≤ 1 := by
  rw [psi_eq]
  exact ⟨sub_nonneg.mpr (smoothTransition.monotone (by linarith)),
    (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)⟩

theorem psi_inner (hl : 32 ≤ L) (hy : y ∈ slab 10 (L / 2)) : ψ L y = 1 := by
  rw [psi_eq, smoothTransition.one_of_one_le (by linarith [hy.1]),
    smoothTransition.zero_of_nonpos (by linarith [hy.2]), sub_zero]

theorem psi_outside (hl : 32 ≤ L) (hy : y ∉ region L) : ψ L =ᶠ[𝓝 y] 0 := by
  have hx : ContinuousAt (fun x : Space ↦ x 0) y := (Gauss.proj 0).continuous.continuousAt
  by_cases h : y 0 ≤ 0
  · filter_upwards [hx (Iio_mem_nhds (by linarith : y 0 < 1))] with x h₁
    change x 0 < 1 at h₁
    rw [psi_eq, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    rfl
  · have hu : L ≤ y 0 := le_of_not_gt fun ht ↦ hy ⟨lt_of_not_ge h, ht⟩
    filter_upwards [hx (Ioi_mem_nhds (by linarith : L - 1 < y 0))] with x h₁
    change L - 1 < x 0 at h₁
    rw [psi_eq, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]
    rfl

def DerivativeControl (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ (L : ℝ) (i : Fin 3) (z : SpaceTime), |dx i (Conj.Cut.static (ψ L)) z| ≤ D

theorem derivative_control : ∃ D : ℝ, DerivativeControl D := by
  have hd := Slab.deriv_smooth smoothTransition.contDiff
  obtain ⟨C, hc⟩ := Slab.transition_support.exists_bound_of_continuous hd.continuous
  refine ⟨2 * |C|, by positivity, fun L i z ↦ ?_⟩
  have he := sqrt_le_sqrt (Conj.Cut.dx_sq_le (Conj.Cut.static (ψ L)) z i)
  rw [sqrt_sq (norm_nonneg _), Real.norm_eq_abs, ψ, Slab.cutoff_grad] at he
  exact he.trans (Slab.transition_bound _ _ _ hc)

theorem mu_eq (z : SpaceTime) : mu z = transverseWeight (Restart.tail z.1) := by
  simpa only [mu, Pi.mul_apply, ← pow_two, one_pow, one_mul, one_smul] using
    Restart.multiplier_sq zero_lt_one z

theorem mu_join (x : ℝ) (ξ : Transverse) : mu (join x ξ, 0) = transverseWeight ξ := by
  rw [mu_eq, Restart.tail_join]

theorem mu_pos (z : SpaceTime) : 0 < mu z := by rw [mu_eq]; exact exp_pos _

theorem mu_le (z : SpaceTime) : mu z ≤ 1 := by
  rw [mu_eq, transverseWeight]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))

theorem mu_smooth : Conj.Smooth times mu :=
  (Restart.multiplier_smooth 1).contDiffOn.mul (Restart.multiplier_smooth 1).contDiffOn

theorem mu_derivative (i : Fin 3) (y : Space) : |dx i mu (y, 0)| ≤ mu (y, 0) := by
  let f := Restart.multiplier 1
  have hs : Conj.Smooth times f := (Restart.multiplier_smooth 1).contDiffOn
  have hp : 0 < f (y, 0) := Restart.multiplier_pos zero_lt_one _
  have hd := sqrt_le_sqrt ((Conj.Cut.dx_sq_le f (y, 0) i).trans
    (Restart.multiplier_grad zero_lt_one le_rfl _))
  rw [sqrt_sq (norm_nonneg _), Real.norm_eq_abs, sqrt_sq (half_pos hp).le] at hd
  change |dx i (f * f) (y, 0)| ≤ f (y, 0) * f (y, 0)
  rw [dx_mul i hs hs (at_zero y)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left hd hp.le]

theorem weight_smooth (L : ℝ) : Conj.Smooth times (weight L) :=
  ((psi_smooth L).comp contDiff_fst).contDiffOn.mul mu_smooth

theorem weight_range (hl : 32 ≤ L) (y : Space) :
    0 ≤ weight L (y, 0) ∧ weight L (y, 0) ≤ mu (y, 0) :=
  ⟨mul_nonneg (psi_range hl y).1 (mu_pos _).le,
    mul_le_of_le_one_left (mu_pos _).le (psi_range hl y).2⟩

theorem weight_derivative (hD : DerivativeControl D) (hl : 32 ≤ L) (i : Fin 3) (y : Space) :
    |dx i (weight L) (y, 0)| ≤ (D + 1) * mu (y, 0) := by
  have hs : Conj.Smooth times (Conj.Cut.static (ψ L)) :=
    ((psi_smooth L).comp contDiff_fst).contDiffOn
  rw [weight, dx_mul i hs mu_smooth (at_zero y)]
  refine (abs_add_le _ _).trans ?_
  have hv : |Conj.Cut.static (ψ L) (y, 0)| ≤ 1 := by
    change |ψ L y| ≤ 1
    rw [abs_of_nonneg (psi_range hl y).1]
    exact (psi_range hl y).2
  rw [abs_mul, abs_mul, abs_of_pos (mu_pos _), add_mul, one_mul, add_comm (D * _)]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hv).trans (mu_derivative i y))
    (mul_le_mul_of_nonneg_right (hD.2 _ _ _) (mu_pos _).le)

theorem weight_outside (hl : 32 ≤ L) (hy : y ∉ region L) : weight L (y, 0) = 0 ∧
    ∀ i, dx i (weight L) (y, 0) = 0 := by
  have he : (fun x ↦ weight L (x, 0)) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [psi_outside hl hy] with x hx
    change ψ L x * mu (x, 0) = 0
    rw [show ψ L x = 0 from hx, zero_mul]
  refine ⟨he.eq_of_nhds, fun i ↦ ?_⟩
  rw [dx, he.fderiv_eq, fderiv_fun_const]
  rfl

end DoubleExp.Mass
