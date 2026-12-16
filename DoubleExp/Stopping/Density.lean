module

public import DoubleExp.Stopping.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of both local quantities by the uncentered cylinder density

The pressure power is 3/2 and the velocity power is 3. This comparison holds on
every positive radius, with the same factors r^(-2/3) and r^(-4/3) as in Lemma 2.1.
-/

public section
noncomputable section
namespace DoubleExp.Stopping

open MeasureTheory Set Real Metric
open scoped ENNReal

variable {u : Velocity} {p : Pressure} {x : Space} {b r : ℝ}

theorem amount_split (u : Velocity) (p : Pressure) (z : SpaceTime) :
    amount u p z = ‖u z‖ₑ ^ (3 : ℕ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) := by
  rw [amount, density, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← Real.norm_eq_abs,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]

theorem pressure_power {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ z, ‖f z‖ₑ ^ (3 / 2 : ℝ) ∂μ) = eLpNorm f (3 / 2) μ ^ (3 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness) hf,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

theorem scale_power (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) (m : ℝ≥0∞) :
    ENNReal.ofReal (r ^ (-(2 * s))) * m ^ s = (m / ENNReal.ofReal (r ^ 2)) ^ s := by
  rw [rpow_neg hr.le, ENNReal.ofReal_inv_of_pos (rpow_pos_of_pos hr _),
    show r ^ (2 * s) = (r ^ 2) ^ s from rpow_natCast_mul hr.le 2 s,
    ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) hs, ENNReal.div_rpow_of_nonneg _ _ hs,
    div_eq_mul_inv, mul_comm]

theorem normalized_power (u : Velocity) (p : Pressure) (x : Space) (b : ℝ) (hr : 0 < r)
    {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (r ^ (-(2 * s))) * (∫⁻ z in cylinder x b r, amount u p z) ^ s =
      cylinderMass u p x b r ^ s := scale_power hr hs _

theorem velocity_le (p : Pressure) (hr : 0 < r)
    (hu : AEStronglyMeasurable u (volume.restrict (cylinder x b r))) :
    localVelocity u x b r ≤ cylinderMass u p x b r ^ (1 / 3 : ℝ) := by
  rw [localVelocity, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu,
    ENNReal.toReal_ofNat, ← normalized_power u p x b hr (by norm_num : (0 : ℝ) ≤ 1 / 3),
    show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num]
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono
  intro z
  simp only [amount_split, ENNReal.rpow_ofNat]
  exact le_self_add

theorem pressure_le (u : Velocity) (hr : 0 < r) (hp : IntegrableOn p (cylinder x b r) volume) :
    pressureOscillation p x b r ≤ 2 * cylinderMass u p x b r ^ (2 / 3 : ℝ) := by
  have he := subtract_mean (x := x) (J := Ioo (b - r ^ 2) b) hr hp
  have hd : eLpNorm p (3 / 2) (volume.restrict (cylinder x b r)) ≤
      (∫⁻ z in cylinder x b r, amount u p z) ^ (2 / 3 : ℝ) := by
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
      ENNReal.le_rpow_inv_iff (by norm_num), ← pressure_power hp.aestronglyMeasurable]
    exact lintegral_mono fun z ↦ by rw [amount_split]; exact le_add_self
  rw [pressureOscillation, ← normalized_power u p x b hr (by norm_num : (0 : ℝ) ≤ 2 / 3),
    show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num, mul_left_comm 2]
  exact mul_le_mul_right (he.trans (mul_le_mul_right hd _)) _

theorem localSize_le (hr : 0 < r)
    (hu : AEStronglyMeasurable u (volume.restrict (cylinder x b r)))
    (hp : IntegrableOn p (cylinder x b r) volume) :
    localSize u p x b r ≤ cylinderMass u p x b r ^ (1 / 3 : ℝ) +
      2 * cylinderMass u p x b r ^ (2 / 3 : ℝ) :=
  add_le_add (velocity_le p hr hu) (pressure_le u hr hp)

theorem small_power {δ : ℝ} (hd : 0 < δ) {m : ℝ≥0∞}
    (hm : m ≤ ENNReal.ofReal ((min 1 (δ / 3)) ^ 3)) :
    m ^ (1 / 3 : ℝ) + 2 * m ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal δ := by
  let a := min 1 (δ / 3)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : m ^ (1 / 3 : ℝ) ≤ ENNReal.ofReal a := by
    rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num), ENNReal.rpow_ofNat]
    rwa [← ENNReal.ofReal_pow ha.le]
  have h₂ : m ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal a := by
    rw [show (2 / 3 : ℝ) = 1 / 3 * 2 by norm_num, ENNReal.rpow_mul, ENNReal.rpow_ofNat]
    refine (ENNReal.pow_le_pow_left h₁).trans ?_
    rw [← ENNReal.ofReal_pow ha.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [show a ≤ 1 from min_le_left _ _])
  refine (add_le_add h₁ (mul_le_mul_right h₂ 2)).trans ?_
  rw [two_mul, ← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_add ha.le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [show a ≤ δ / 3 from min_le_right _ _])

end DoubleExp.Stopping
