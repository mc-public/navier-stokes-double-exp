module

public import DoubleExp.Smallness.Invariance
public import DoubleExp.Stopping.Mean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pressure on nested cylinders with a moving spatial mean

Only the centered pressure is known to be integrable in space-time. First
recover integrability of each original pressure slice almost everywhere, then
subtract its new mean. This works for any time-dependent change of gauge.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open MeasureTheory Set Metric Real Filter
open scoped ENNReal

def gauge (p : Pressure) (c : ℝ → ℝ) : Pressure := fun z ↦ p z - c z.2

variable {x y : Space} {r b ρ t : ℝ} {p : Pressure} {c : ℝ → ℝ}

theorem finite_cylinder (x : Space) (t r : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinder x t r)) := by
  have he := (isCompact_closedBall x r).prod (isCompact_Icc (a := t - r ^ 2) (b := t))
  apply isFiniteMeasure_restrict.mpr
  exact ((measure_mono (show cylinder x t r ⊆ closedBall x r ×ˢ Icc (t - r ^ 2) t from
    fun _ hz ↦ ⟨ball_subset_closedBall hz.1, hz.2.1.le, hz.2.2.le⟩)).trans_lt
      he.measure_lt_top).ne

theorem q_ge_one : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
  norm_num

theorem gauge_slice {s : ℝ}
    (hi : IntegrableOn (fun z ↦ gauge p c (z, s)) (ball x r) volume) :
    IntegrableOn (fun z ↦ p (z, s)) (ball x r) volume := by
  have hc : IntegrableOn (fun _ : Space ↦ c s) (ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  simpa only [IntegrableOn, Pi.add_def, gauge, sub_add_cancel] using hi.add hc

theorem gauge_mean (hr : 0 < r) {s : ℝ}
    (hi : IntegrableOn (fun z ↦ gauge p c (z, s)) (ball x r) volume) :
    pressureMean (gauge p c) x r s = pressureMean p x r s - c s := by
  have hp := gauge_slice hi
  have hc : IntegrableOn (fun _ : Space ↦ c s) (ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hv : 0 < volume.real (ball x r) := ENNReal.toReal_pos
    (measure_ball_pos (volume : Measure Space) _ hr).ne' measure_ball_lt_top.ne
  simp only [pressureMean, gauge, integral_sub hp hc, setIntegral_const, smul_eq_mul]
  field_simp

theorem gauge_cancel (hr : 0 < r) (hi : IntegrableOn (gauge p c) (cylinder x t r) volume) :
    centered p x r =ᵐ[volume.restrict (cylinder x t r)] centered (gauge p c) x r := by
  rw [cylinder, show (volume : Measure SpaceTime) = volume.prod volume from rfl,
    ← Measure.prod_restrict]
  change Integrable (gauge p c)
    ((volume.prod volume).restrict (ball x r ×ˢ Ioo (t - r ^ 2) t)) at hi
  rw [← Measure.prod_restrict] at hi
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hi.prod_left_ae] with z hz
  have hm := gauge_mean (p := p) (c := c) (x := x) (s := z.2) hr hz
  rw [centered, centered, hm, gauge]
  ring

theorem gauge_bound (p : Pressure) (c : ℝ → ℝ) (x : Space) (t : ℝ) (hr : 0 < r) :
    eLpNorm (centered p x r) (3 / 2) (volume.restrict (cylinder x t r)) ≤
      2 * eLpNorm (gauge p c) (3 / 2) (volume.restrict (cylinder x t r)) := by
  have := finite_cylinder x t r
  by_cases h : eLpNorm (gauge p c) (3 / 2) (volume.restrict (cylinder x t r)) = ⊤
  · rw [h, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hp : MemLp (gauge p c) (3 / 2) (volume.restrict (cylinder x t r)) := lt_top_iff_ne_top.mpr h
  have hi : IntegrableOn (gauge p c) (cylinder x t r) volume := hp.integrable q_ge_one
  rw [eLpNorm_congr_ae (gauge_cancel hr hi)]
  exact Stopping.subtract_mean (x := x) (J := Ioo (t - r ^ 2) t) hr hi

theorem oscillation_le (p : Pressure) (hρ : 0 < ρ)
    (hs : cylinder x t ρ ⊆ cylinder y b r) :
    pressureOscillation p x t ρ ≤ ENNReal.ofReal (ρ ^ (-(4 / 3 : ℝ))) *
      (2 * eLpNorm (centered p y r) (3 / 2) (volume.restrict (cylinder y b r))) := by
  apply mul_le_mul_right
  exact (gauge_bound p (pressureMean p y r) x t hρ).trans
    (mul_le_mul_right (eLpNorm_mono_measure (centered p y r) (Measure.restrict_mono_set _ hs)) _)

theorem unit_velocity (u : Velocity) :
    localVelocity u 0 0 1 = eLpNorm u 3 (volume.restrict (Q 1)) := by
  rw [localVelocity, one_rpow, ENNReal.ofReal_one, one_mul]
  rfl

theorem unit_oscillation (p : Pressure) :
    pressureOscillation p 0 0 1 = eLpNorm (centered p 0 1) (3 / 2) (volume.restrict (Q 1)) := by
  rw [pressureOscillation, one_rpow, ENNReal.ofReal_one, one_mul]
  rfl

theorem nested (u : Velocity) (p : Pressure) (hρ : 0 < ρ) (h₁ : ρ ≤ 1)
    (hs : cylinder x t ρ ⊆ Q 1) : localSize u p x t ρ ≤
      ENNReal.ofReal (2 * ρ ^ (-(4 / 3 : ℝ))) * localSize u p 0 0 1 := by
  have h₂ := rpow_le_rpow_of_exponent_ge hρ h₁ (by norm_num : -(4 / 3 : ℝ) ≤ -(2 / 3 : ℝ))
  have h₃ : ρ ^ (-(2 / 3 : ℝ)) ≤ 2 * ρ ^ (-(4 / 3 : ℝ)) := by
    linarith [rpow_pos_of_pos hρ (-(4 / 3 : ℝ))]
  rw [localSize, localSize, mul_add, unit_velocity, unit_oscillation]
  refine add_le_add (mul_le_mul (ENNReal.ofReal_le_ofReal h₃)
    (eLpNorm_mono_measure u (Measure.restrict_mono_set _ hs)) zero_le zero_le) ?_
  refine (oscillation_le (x := x) (t := t) (y := 0) (b := 0) (r := 1) p hρ hs).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_left_comm, ← mul_assoc]
  rfl

end DoubleExp.Smallness
