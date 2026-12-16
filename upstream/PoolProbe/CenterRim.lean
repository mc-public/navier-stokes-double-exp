module

public import PoolProbe.CenterFlux
import all PoolProbe.HeatRemote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additional cutoff error from restoring the full pressure

The new term contains the regular pressure itself, not its gradient. Estimate
it on the cutoff support by subtracting the quadratic part from the actual
pressure in the chosen gauge. The kernel is separated from its singularity.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Conj Conj.Cut Energy
open scoped ENNReal

def extraRim (p : Pressure) (i : Fin 3) := dx i velocityCut * regularPart p

variable {u : Velocity} {p : Pressure} {E C : ℝ}

theorem extraRim_test (h : Core u p) (i : Fin 3) : Test univ (extraRim p i) :=
  test_mul (velocityCut_test.toTest.dx univ_interval i) (regular_smooth h.pressure).contDiffOn

theorem regular_inner (h : Controlled E u p) (hc : 0 < C) (hs : SplitAt p E C) :
    eLpNorm (regularPart p) (3 / 2) innerVolume ≤ ENNReal.ofReal ((1 + C) * E) := by
  have ht : interiorDomain ⊆ Q 1 := fun _ hz ↦ ⟨ball_subset_ball (by norm_num) hz.1, hz.2⟩
  have hp := (eLpNorm_mono_measure p (Measure.restrict_mono_set volume ht)).trans h.pressure_bound
  have he : regularPart p = p - quadraticPart p := (sub_sub_cancel p (regularPart p)).symm
  rw [he]
  refine (eLpNorm_sub_le q_ge_one).trans ((add_le_add hp hs.quadratic).trans ?_)
  rw [← ENNReal.ofReal_add h.nonneg (by positivity), add_mul, one_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_two]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right h.nonneg h.small) hc.le) _

theorem extraRim_lone : ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i, Integrable (timeWindow (extraRim p i)) volume ∧
      (∫ z, ‖timeWindow (extraRim p i) z‖) ≤ D * E := by
  obtain ⟨C, hc, hs⟩ := local_pressure
  obtain ⟨K, hK, hk⟩ := cutSize_bound
  let V := volumeCost (3 / 2)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨K * (V + 1) * (1 + C), by positivity, ?_⟩
  intro u p E h i
  have := innerVolume_finite
  have hE := h.nonneg
  have hp := regular_inner h hc (hs h)
  have hm : MemLp (regularPart p) (3 / 2) innerVolume := hp.trans_lt ENNReal.ofReal_lt_top
  have hl := inner_lone q_ge_one (by positivity) (by norm_num [ENNReal.toReal_div]) hm hp
  have hd : MeasurableSet interiorDomain := measurableSet_ball.prod measurableSet_Ioo
  let g := interiorDomain.indicator (fun z ↦ ‖regularPart p z‖)
  have hi : Integrable g volume := (integrable_indicator_iff hd).mpr (hm.integrable q_ge_one).norm
  have hb (z : SpaceTime) : ‖timeWindow (extraRim p i) z‖ ≤ K * g z := by
    have hn : 0 ≤ g z := indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    by_cases ht : z ∈ univ ×ˢ times 1
    · rw [timeWindow, indicator_of_mem ht, extraRim, Pi.mul_apply]
      by_cases hx : z.1 ∈ closedBall 0 (11 / 16)
      · have ht' : z.2 ∈ Ioo (-1 : ℝ) 0 := by simpa only [unit_times] using ht.2
        have hz : z ∈ interiorDomain :=
          ⟨closedBall_subset_ball (by norm_num : (11 / 16 : ℝ) < 3 / 4) hx, ht.2⟩
        rw [norm_mul, show g z = ‖regularPart p z‖ from indicator_of_mem hz _]
        exact mul_le_mul_of_nonneg_right ((hk z ⟨hx, ht'.1.le, ht'.2.le⟩).1 i) (norm_nonneg _)
      · rw [(velocityCut_exterior hx).1 i, zero_mul, norm_zero]
        exact mul_nonneg hK.le hn
    · rw [timeWindow, indicator_of_notMem ht, norm_zero]
      exact mul_nonneg hK.le hn
  have hg := hi.const_mul K
  have hf := hg.mono' (window_measurable (extraRim_test h.toCore i)).aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hf, (integral_mono hf.norm hg hb).trans ?_⟩
  rw [integral_const_mul, show (∫ z, g z) = ∫ z, ‖regularPart p z‖ ∂innerVolume from
    integral_indicator hd]
  refine (mul_le_mul_of_nonneg_left hl hK.le).trans ?_
  rw [mul_assoc (K * _) (1 + C), mul_assoc K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) hK.le

theorem extraRim_linear : ∃ R : ℝ, 0 < R ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i, ‖conv (lag kernel) (timeWindow (extraRim p i)) 0‖ ≤ R * E := by
  obtain ⟨K, hK, hk⟩ := kernel_off_diagonal (by norm_num : 0 < (1 / 8 : ℝ))
  obtain ⟨L, hL, hl⟩ := extraRim_lone
  refine ⟨K * L, by positivity, ?_⟩
  intro u p E h i
  obtain ⟨hi, hb⟩ := hl h i
  rw [mul_assoc]
  refine le_trans (remote_convolution hK.le (δ := 1 / 8) hk hi 0 ?_)
    (mul_le_mul_of_nonneg_left hb hK.le)
  intro w hw
  by_cases ht : w ∈ univ ×ˢ times 1
  · have hx : (0 : Space) ∈ closedBall 0 (1 / 2) := mem_closedBall_self (by norm_num)
    have hd := (velocity_error_separation (y := w.1) hx (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      ht.2.2.le).resolve_right hw
    rw [timeWindow, indicator_of_mem ht, extraRim, Pi.mul_apply, hd.1 i, zero_mul]
  · exact indicator_of_notMem ht _

theorem center_rims : ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i,
      ‖(∑ j, conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) 0) +
        conv (lag kernel) (timeWindow (fullRim u p i)) 0‖ ≤ D * E := by
  obtain ⟨K, hK, hfar⟩ := remote_rims
  obtain ⟨L, hL, hl⟩ := rim_lone
  obtain ⟨R, hR, hr⟩ := extraRim_linear
  refine ⟨4 * K * L + R, by positivity, ?_⟩
  intro u p E h i
  have hx : (0 : Space) ∈ closedBall 0 (1 / 2) := mem_closedBall_self (by norm_num)
  obtain ⟨hf, hg⟩ := hfar (u := u) (p := p) hx (by norm_num : -(1 / 4 : ℝ) ≤ 0) i
  obtain ⟨hu, hp⟩ := hl h i
  have hv (j : Fin 3) := (hf j (hu j).1).trans (mul_le_mul_of_nonneg_left (hu j).2 hK.le)
  have hw := (hg hp.1).trans (mul_le_mul_of_nonneg_left hp.2 hK.le)
  have hs : ‖∑ j, conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) 0‖ ≤ 3 * (K * (L * E)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hv j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [show fullRim u p i = rimSource u p i + extraRim p i from rfl,
    lag_window_add (rimSource_test h.toCore i) (extraRim_test h.toCore i) causal_integrable]
  exact (norm_add_le _ _).trans ((add_le_add hs
    ((norm_add_le _ _).trans (add_le_add hw (hr h i)))).trans_eq (by ring))

end DoubleExp.Pool.HeatKernel
