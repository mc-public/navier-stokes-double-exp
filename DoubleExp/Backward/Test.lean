module

public import DoubleExp.Backward.Pressure
public import DoubleExp.Backward.Return
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From integrated unit density to the original four-term bad-point test

The input smallness result is used at its linear strength, not merely with a
fixed small threshold. All constants are selected before the trial and the
return to the original solution preserves the strict seed inequality.
-/

public section
noncomputable section
namespace DoubleExp.Backward

open MeasureTheory Set Real Metric Conj Elliptic Stopping
open scoped ENNReal

variable {B M : ℝ} {v : Velocity} {p : Pressure}

theorem Trial.density_measurable (h : Trial B v p) :
    AEMeasurable (amount v p) (volume.restrict (ball 0 1 ×ˢ times)) := by
  have hm : MeasurableSet (ball (0 : Space) 1 ×ˢ times) := measurableSet_ball.prod measurableSet_Icc
  have hi : ball (0 : Space) 1 ×ˢ times ⊆ strip times := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hu := (h.smooth.continuousOn.mono hi).aestronglyMeasurable (μ := volume) hm
  have hp := (h.pressure_smooth.continuousOn.mono hi).aestronglyMeasurable (μ := volume) hm
  rw [show amount v p = fun z ↦ ‖v z‖ₑ ^ (3 : ℕ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) from
    funext (amount_split v p)]
  exact (hu.eNorm.pow_const _).add (hp.eNorm.pow_const _)

theorem Trial.cylinder (h : Trial B v p) :
    cylinderMass v p 0 0 1 ≤ ∫⁻ t in times, unitDensity v p t := by
  have hm := h.density_measurable
  have hi : DoubleExp.cylinder 0 0 1 ⊆ ball 0 1 ×ˢ times := by
    simp only [DoubleExp.cylinder, one_pow, zero_sub, times]
    exact prod_mono_right Ioo_subset_Icc_self
  rw [cylinderMass, one_pow, ENNReal.ofReal_one, div_one]
  refine (lintegral_mono_set hi).trans_eq ?_
  change (∫⁻ z in ball 0 1 ×ˢ times, amount v p z) = _
  rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl,
    ← Measure.prod_restrict] at hm ⊢
  rw [lintegral_prod_symm _ hm]
  rfl

theorem unit_mass (pressure : PressureBound (3 / 2)) (localize : NearFar) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B : ℝ} {v : Velocity} {p : Pressure}, Trial B v p →
      cylinderMass v p 0 0 1 ≤ ENNReal.ofReal (M / B ^ 3) := by
  obtain ⟨C, hc, he⟩ := unit_density localize
  obtain ⟨K, hk, hu⟩ := cubic_budget pressure
  refine ⟨C * (K + 1), by positivity, ?_⟩
  intro B v p h
  have hb := h.pos
  refine h.cylinder.trans ((setLIntegral_mono' (show MeasurableSet times from measurableSet_Icc)
    (fun _ ht ↦ he h ht)).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    unit_integral, mul_div_assoc, add_div, ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_right (add_le_add_left (hu h) _) _

theorem rescaled_smallness (hm : 0 < M) (hb : M + 1 ≤ B) {m : ℝ≥0∞}
    (he : m ≤ ENNReal.ofReal (M / B ^ 3)) :
    m ^ (1 / 3 : ℝ) + 2 * m ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal (3 * (M + 1) / B) := by
  have hp : 0 < B := by linarith
  apply small_power (by positivity)
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show 3 * (M + 1) / B / 3 = (M + 1) / B by ring,
    min_eq_right ((div_le_iff₀ hp).mpr (by linarith)), div_pow]
  exact div_le_div_of_nonneg_right (le_trans (by linarith : M ≤ M + 1)
    (le_self_pow₀ (by linarith) (by decide))) (by positivity)

theorem unit_test (small : LocalSmallness) (pressure : PressureBound (3 / 2))
    (localize : NearFar) : UnitTest := by
  obtain ⟨M, hm, hM⟩ := unit_mass pressure localize
  obtain ⟨δ, C, hd, hc, he⟩ := small
  refine ⟨C * (3 * (M + 1)), max 2 (max (M + 1) (3 * (M + 1) / δ)), by positivity,
    le_max_left _ _, ?_⟩
  intro B v p hb h
  have hp := h.pos
  obtain ⟨hb', hδ⟩ := max_le_iff.mp (max_le_iff.mp hb).2
  have hh : 3 * (M + 1) / B ≤ δ := by
    rw [div_le_iff₀ hp, mul_comm δ B]
    exact (div_le_iff₀ hd).mp hδ
  have hl : (-1 : ℝ) ≤ 0 - 1 ^ 2 := by norm_num
  have hs := (cylinder_control zero_lt_one hl le_rfl h.smooth h.pressure_smooth 0).trans
    (rescaled_smallness hm hb' (hM h))
  obtain ⟨hv, ht⟩ := cylinder_solution (by norm_num) hl le_rfl h.smooth h.pressure_smooth h.solves 0
  have htop := (he v p 0 0 1 zero_lt_one hv (hs.trans (ENNReal.ofReal_le_ofReal hh))).2
    ht 0 (mem_ball_self (by norm_num))
  have hu := htop.trans (mul_le_mul_right hs (ENNReal.ofReal C))
  rw [← ENNReal.ofReal_mul hc.le, ← mul_div_assoc,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
  exact hu

end DoubleExp.Backward

namespace DoubleExp

open Elliptic

theorem concentration_of_elliptic (small : LocalSmallness) (hi : Interior)
    (h : ScalarEstimate (3 / 2)) : BackwardConcentration :=
  concentration_of_test (Backward.unit_test small (half_pressure hi h)
    (near_far hi (solver half_ge_one h)))

theorem stopping_of_elliptic (small : LocalSmallness) (hi : Interior)
    (h : ScalarEstimate (3 / 2)) : StoppingPoint :=
  stopping_of_pressure small (half_pressure hi h)

end DoubleExp
