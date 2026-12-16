module

public import DoubleExp.Stopping.Top
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Subtracting the pressure mean on the original spatial ball

On each time slice the constant function with value the mean is an Lᵖ contraction.
We compare the L¹ and Lᵖ norms on the finite ball, keeping the exact volume factors.
Tonelli then gives the contraction for the time-dependent spatial mean, not a single
space-time average. Integrability is explicit to avoid the default Bochner value.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Stopping

open MeasureTheory Real Set Metric
open scoped ENNReal

def meanField (p : Pressure) (x : Space) (r : ℝ) (z : SpaceTime) := pressureMean p x r z.2

variable {x : Space} {r : ℝ} {p : Pressure} {q : ℝ≥0∞} {J : Set ℝ}

theorem mean_norm {f : Space → ℝ} (hr : 0 < r) (hq : 1 ≤ q) (hfin : q ≠ ⊤)
    (hf : IntegrableOn f (ball x r) volume) :
    eLpNorm (fun _ : Space ↦ (∫ z in ball x r, f z) / volume.real (ball x r)) q
      (volume.restrict (ball x r)) ≤ eLpNorm f q (volume.restrict (ball x r)) := by
  have hp := measure_ball_pos (volume : Measure Space) x hr
  have hv : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hw : 0 < volume.real (ball x r) := ENNReal.toReal_pos hp.ne' hv
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one] at h₁
  have he := (eNorm_integral_le_lintegral_eNorm f).trans h₁
  rw [eLpNorm_const' _ (zero_lt_one.trans_le hq).ne' hfin, Measure.restrict_apply_univ,
    ← ofReal_norm, norm_div, Real.norm_eq_abs (volume.real _), abs_of_pos hw,
    ENNReal.ofReal_div_of_pos hw, ofReal_norm, measureReal_def, ENNReal.ofReal_toReal hv,
    div_eq_mul_inv, mul_right_comm]
  refine (mul_le_mul_left (mul_le_mul_left he _) _).trans_eq ?_
  rw [mul_assoc _ (_ ^ (1 - _)), ← ENNReal.rpow_add _ _ hp.ne' hv, sub_add_cancel,
    ENNReal.rpow_one, mul_assoc, ENNReal.mul_inv_cancel hp.ne' hv, mul_one]

theorem mean_measurable (hp : IntegrableOn p (ball x r ×ˢ J) volume) :
    AEStronglyMeasurable (meanField p x r) (volume.restrict (ball x r ×ˢ J)) := by
  change Integrable p ((volume.prod volume).restrict (ball x r ×ˢ J)) at hp
  rw [← Measure.prod_restrict] at hp
  rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl, ← Measure.prod_restrict]
  exact (hp.integral_prod_right.div_const (volume.real (ball x r))).aestronglyMeasurable.comp_snd

theorem mean_contraction (hr : 0 < r) (hq : 1 ≤ q) (hfin : q ≠ ⊤)
    (hp : IntegrableOn p (ball x r ×ˢ J) volume) :
    eLpNorm (meanField p x r) q (volume.restrict (ball x r ×ˢ J)) ≤
      eLpNorm p q (volume.restrict (ball x r ×ˢ J)) := by
  have hm := mean_measurable hp
  have hp' := hp.aestronglyMeasurable
  have hq₀ := (zero_lt_one.trans_le hq).ne'
  have hpos := ENNReal.toReal_pos hq₀ hfin
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hfin hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hfin hp',
    ENNReal.rpow_le_rpow_iff (by positivity)]
  change Integrable p ((volume.prod volume).restrict (ball x r ×ˢ J)) at hp
  rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl, ← Measure.prod_restrict]
    at hm hp' ⊢
  rw [← Measure.prod_restrict] at hp
  rw [lintegral_prod_symm _ (hm.eNorm.pow_const _), lintegral_prod_symm _ (hp'.eNorm.pow_const _)]
  apply lintegral_mono_ae
  filter_upwards [hp.prod_left_ae] with t ht
  have h := mean_norm hr hq hfin ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hfin aestronglyMeasurable_const,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀ hfin ht.aestronglyMeasurable,
    ENNReal.rpow_le_rpow_iff (by positivity)] at h
  exact h

theorem subtract_mean (hr : 0 < r) (hp : IntegrableOn p (ball x r ×ˢ J) volume) :
    eLpNorm (fun z ↦ p z - pressureMean p x r z.2) (3 / 2) (volume.restrict (ball x r ×ˢ J)) ≤
      2 * eLpNorm p (3 / 2) (volume.restrict (ball x r ×ˢ J)) := by
  have hq : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have he := mean_contraction hr hq (by finiteness) hp
  rw [two_mul]
  exact (eLpNorm_sub_le (f := p) (g := meanField p x r) hq).trans (add_le_add_right he _)

end DoubleExp.Stopping
