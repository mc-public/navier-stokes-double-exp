module

public import PoolProbe.CenterBudget
public import PoolProbe.CenterShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replace the pressure gauge inside each shell of the true heat integral -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Elliptic Real
open scoped ENNReal

def centerWeight (j : Fin 3) (z : SpaceTime) := -(dKernel j (-z.2) (-z.1) * velocityCut z)
def centerForm (u : Velocity) (p : Pressure) (r : ℝ) (i j : Fin 3) : ScalarField :=
  fun z ↦ centerWeight j z * centeredStress u p r i j z

variable {u : Velocity} {p : Pressure} {θ ε M r E K : ℝ}

theorem center_convolution (hc : Core u p) (i j : Fin 3) :
    IntegrableOn (centerForm u p 1 i j) (Q 1) volume ∧
      conv (lag (dKernel j)) (timeWindow (fullPrincipal u (atUnit p) i j)) 0 =
        ∫ z in Q 1, centerForm u p 1 i j z := by
  have := DoubleExp.Pool.spacetime_haar
  let f := fun w : SpaceTime ↦
    lag (dKernel j) w * timeWindow (fullPrincipal u (atUnit p) i j) (0 - w)
  have hi : Integrable f volume := lag_window_integrand (fullPrincipal_test hc.normalize i j)
    (causal_derivative_integrable j) 0
  have hm : MeasurableSet (Q 1) := measurableSet_ball.prod measurableSet_Ioo
  have he : (fun z ↦ f (-z)) = (Q 1).indicator (centerForm u p 1 i j) := by
    funext z
    dsimp only [f]
    rw [zero_sub, neg_neg]
    by_cases ht : z ∈ univ ×ˢ times 1
    · rw [timeWindow, indicator_of_mem ht, fullPrincipal, Pi.neg_apply, Pi.mul_apply]
      by_cases hx : z.1 ∈ B 1
      · have hs : z.2 ∈ Ioo (-1 : ℝ) 0 := by simpa only [unit_times] using ht.2
        have hl : -z ∈ univ ×ˢ lagTime :=
          ⟨mem_univ _, neg_pos.mpr hs.2, by change -z.2 < 1; linarith [hs.1]⟩
        rw [indicator_of_mem (show z ∈ Q 1 from ⟨hx, ht.2⟩), lag, indicator_of_mem hl,
          centerForm, centerWeight, neg_mul, mul_neg, mul_assoc]
        rfl
      · rw [velocityCut_test.vanishes z hx, zero_mul, neg_zero, mul_zero,
          indicator_of_notMem (show z ∉ Q 1 from fun hz ↦ hx hz.1)]
    · rw [timeWindow, indicator_of_notMem ht, mul_zero,
        indicator_of_notMem (show z ∉ Q 1 from fun hz ↦ ht ⟨mem_univ _, hz.2⟩)]
  constructor
  · rw [← integrable_indicator_iff hm, ← he]
    exact hi.comp_neg
  · change (∫ w, f w) = _
    rw [← integral_neg_eq_self f volume, he, integral_indicator hm]

theorem centerWeight_measurable (θ r : ℝ) (j : Fin 3) :
    AEStronglyMeasurable (centerWeight j) (volume.restrict (shell θ r)) := by
  have hk : ContinuousOn (fun z : SpaceTime ↦ dKernel j (-z.2) (-z.1)) (shell θ r) :=
    (dKernel_continuous_pos j).comp (continuous_snd.neg.prodMk continuous_fst.neg).continuousOn
      (fun z hz ↦ ⟨neg_pos.mpr hz.1.2.2, mem_univ _⟩)
  have hv : Continuous velocityCut :=
    (spaceCut.continuous.comp continuous_fst).mul (timeCut.continuous.comp continuous_snd)
  exact (hk.mul hv.continuousOn).neg.aestronglyMeasurable (shell_measurable θ r)

theorem centerForm_odd (u : Velocity) (p : Pressure) (r : ℝ) (i j : Fin 3) (z : SpaceTime) :
    (centerForm u p 1 i j - centerForm u p r i j) (mirror z) =
      -(centerForm u p 1 i j - centerForm u p r i j) z := by
  have hw : centerWeight j (mirror z) = -centerWeight j z := by
    rw [centerWeight, weighted_odd]; rfl
  have ht : (mirror z).2 = z.2 := rfl
  simp only [Pi.sub_apply, centerForm, hw]
  by_cases hij : j = i <;>
    (simp only [centeredStress, Pi.add_apply, diagonal, hij,
      ite_true, ite_false, Pi.zero_apply, centered, ht]; ring)

theorem shell_recenter (hc : Core u p) (hr : 0 < r) (hl : r ≤ 1) (i j : Fin 3)
    (hi : IntegrableOn (centerForm u p r i j) (shell θ r) volume) :
    (∫ z in shell θ r, centerForm u p 1 i j z) = ∫ z in shell θ r, centerForm u p r i j z := by
  have hs : shell θ r ⊆ Q 1 := fun _ hz ↦
    ⟨ball_subset_ball hl hz.1.1, time_subset hr hl hz.1.2⟩
  have hu := (center_convolution hc i j).1.mono_set hs
  have h := odd_shell_integral θ r _ (fun z _ ↦ centerForm_odd u p r i j z)
  simp only [Pi.sub_apply, integral_sub hu hi] at h
  exact sub_eq_zero.mp h

theorem shell_estimate (hc : Core u p) (hr : 0 < r) (hl : r ≤ 1) (i j : Fin 3)
    (hk : ∀ z ∈ shell θ r, ‖dKernel j (-z.2) (-z.1)‖ ≤ K)
    (hi : IntegrableOn (centeredStress u p r i j) (Q r) volume) (hK : 0 ≤ K) :
    ‖∫ z in shell θ r, centerForm u p 1 i j z‖ ≤ K * ∫ z in Q r, ‖centeredStress u p r i j z‖ := by
  have hs : shell θ r ⊆ Q r := sdiff_subset
  have hh := hi.mono_set hs
  have hb : ∀ᵐ z ∂volume.restrict (shell θ r),
      ‖centerForm u p r i j z‖ ≤ K * ‖centeredStress u p r i j z‖ := by
    filter_upwards [ae_restrict_mem (shell_measurable θ r)] with z hz
    rw [centerForm, norm_mul, centerWeight, norm_neg, norm_mul,
      Real.norm_of_nonneg (velocityCut_range z).1]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
      (velocityCut_range z).2).trans (hk z hz)) (norm_nonneg _)
  have hd := hh.norm.const_mul K
  have hf : IntegrableOn (centerForm u p r i j) (shell θ r) volume :=
    hd.mono' ((centerWeight_measurable θ r j).mul hh.aestronglyMeasurable) hb
  rw [shell_recenter hc hr hl i j hf]
  refine (norm_integral_le_of_norm_le hd hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi.norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hz ↦ hs hz)) hK

theorem shell_decay (h : DecayAt θ ε M) : ∃ A : ℝ, 0 < A ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ (i j : Fin 3) (n : ℕ),
        ‖∫ z in shell θ (θ ^ n), centerForm u p 1 i j z‖ ≤ A * E * (√θ) ^ n := by
  obtain ⟨K, hK, hk⟩ := shell_kernel h.pos
  have hm := zero_le_one.trans h.large
  let A := K * shellVolume * (1 + M)
  have ha : 0 ≤ A := by unfold A shellVolume; positivity
  refine ⟨A + 1, by positivity, ?_⟩
  intro u p E hc hn he hy i j n
  have hr := pow_pos h.pos n
  have hl := pow_le_one₀ h.pos.le (by linarith [h.small] : θ ≤ 1) (n := n)
  obtain ⟨hi, hb⟩ := shell_budget h hc hn he hy n i j
  have hp : 0 ≤ K / (θ ^ n) ^ 4 := by positivity
  refine (shell_estimate hc hr hl i j (fun z hz ↦ hk hr z hz j) hi hp).trans
    ((mul_le_mul_of_nonneg_left hb hp).trans ?_)
  have hf : fast (θ ^ n) = θ ^ n * (√θ) ^ n := by
    rw [fast, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one, ← Real.rpow_natCast_mul h.pos.le,
      ← Real.rpow_mul_natCast h.pos.le, mul_comm (n : ℝ)]
  calc
    _ = A * E * (√θ) ^ n := by
      rw [hf]
      unfold A
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hn) (by positivity)

end DoubleExp.Pool.HeatKernel
