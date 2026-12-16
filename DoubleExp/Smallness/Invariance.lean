module

public import DoubleExp.Smallness.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact invariance of both summands of Y

The pressure is centered separately at the radius of each cylinder. The calculation
uses the pushforward of restricted volume, so there is no global measurability
or integrability requirement on arbitrary extensions of a local solution.
-/

public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Scale
open scoped ENNReal

variable {r ρ : ℝ}

theorem scaled_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SpaceTime → E)
    (y : Space) (b ρ : ℝ) (hr : 0 < r) (n : ℕ) {q : ℝ≥0∞} (hq : q ≠ 0) (hfin : q ≠ ⊤) :
    eLpNorm (scaled y b r (r ^ n) f) q (volume.restrict (Q ρ)) =
      ENNReal.ofReal (r ^ ((n : ℝ) - 5 * (1 / q).toReal)) *
        eLpNorm f q (volume.restrict (cylinder y b (ρ * r))) := by
  change eLpNorm ((r ^ n) • (f ∘ Scale.image y b r)) q (volume.restrict (Q ρ)) = _
  rw [eLpNorm_const_smul, ← (embedding y b hr).eLpNorm_map_measure,
    volume_Q y b ρ hr, eLpNorm_smul_measure_of_ne_zero_of_ne_top hq hfin,
    smul_eq_mul, ← mul_assoc, Real.eNorm_eq_ofReal (pow_pos hr n).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (pow_pos hr n).le, inv_rpow (by positivity), rpow_sub hr,
    rpow_natCast, show (5 : ℝ) = ↑(5 : ℕ) by norm_num, rpow_natCast_mul hr.le,
    div_eq_mul_inv (r ^ n)]

theorem combine_radius (hρ : 0 < ρ) (hr : 0 < r) (a : ℝ) (W : ℝ≥0∞) :
    ENNReal.ofReal (ρ ^ a) * (ENNReal.ofReal (r ^ a) * W) =
      ENNReal.ofReal ((ρ * r) ^ a) * W := by
  rw [mul_rpow hρ.le hr.le, ENNReal.ofReal_mul (rpow_pos_of_pos hρ _).le, mul_assoc]

theorem velocity_eq (u : Velocity) (y : Space) (b : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    localVelocity (velocity y b r u) 0 0 ρ = localVelocity u y b (ρ * r) := by
  have he := scaled_norm u y b ρ hr 1 (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)
  rw [pow_one, show (↑(1 : ℕ) : ℝ) - 5 * (1 / (3 : ℝ≥0∞)).toReal = -(2 / 3 : ℝ) by
    norm_num [ENNReal.toReal_div]] at he
  change ENNReal.ofReal _ * eLpNorm (scaled y b r r u) 3 (volume.restrict (Q ρ)) = _
  rw [he, combine_radius hρ hr]
  rfl

theorem oscillation_eq (p : Pressure) (y : Space) (b : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    pressureOscillation (pressure y b r p) 0 0 ρ = pressureOscillation p y b (ρ * r) := by
  have he := scaled_norm (centered p y (ρ * r)) y b ρ hr 2
    (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0) (by finiteness)
  rw [show (↑(2 : ℕ) : ℝ) - 5 * (1 / (3 / 2 : ℝ≥0∞)).toReal = -(4 / 3 : ℝ) by
    norm_num [ENNReal.toReal_div]] at he
  change ENNReal.ofReal _ * eLpNorm (centered (pressure y b r p) 0 ρ) (3 / 2)
    (volume.restrict (Q ρ)) = _
  rw [centered_eq p y b ρ hr, he, combine_radius hρ hr]
  rfl

theorem localSize_eq (u : Velocity) (p : Pressure) (y : Space) (b : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    localSize (velocity y b r u) (pressure y b r p) 0 0 ρ = localSize u p y b (ρ * r) := by
  rw [localSize, localSize, velocity_eq u y b hρ hr, oscillation_eq p y b hρ hr]

theorem unit_size (u : Velocity) (p : Pressure) (y : Space) (b : ℝ) (hr : 0 < r) :
    localSize (velocity y b r u) (pressure y b r p) 0 0 1 = localSize u p y b r := by
  simpa only [one_mul] using localSize_eq u p y b zero_lt_one hr

end DoubleExp.Smallness
