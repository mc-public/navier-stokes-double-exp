module

public import DoubleExp.Heat.Average
public import DoubleExp.Scale.Volume
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale-exact smoothing from L³ to L⁶

The heat clock is s = r². A cubic moment bound supplies the pointwise estimate,
which is integrated against the L³ contraction. The weighted L⁶ estimate remains
valid even for r = 0 and is uniform in the radius of the Gaussian truncation.
-/

public section
noncomputable section
namespace DoubleExp.Heat

open Set Real MeasureTheory
open scoped ENNReal

variable {w : Space → ℝ} {r A : ℝ} {f : Space → Space}

theorem nat_power_le {a b : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < n by positivity),
    ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  exact h

theorem affine_cube (hf : Continuous f) (x : Space) (hr : 0 < r) :
    ENNReal.ofReal (r ^ 3) * (∫⁻ y, ‖f (atScale (x, r) y)‖ₑ ^ (3 : ℕ)) =
      eLpNorm f 3 volume ^ 3 := by
  have he := Scale.affine_integral x hr univ (fun y ↦ ‖f y‖ₑ ^ (3 : ℕ))
  rw [preimage_univ, Measure.restrict_univ] at he
  refine he.symm.trans ?_
  simpa only [Nat.cast_ofNat] using Energy.norm_power hf.aestronglyMeasurable (by decide : 3 ≠ 0)

theorem scaled_cube (hw : Probability w) (hb : ∀ y, w y ≤ ceiling) (hf : Continuous f)
    (x : Space) (hr : 0 < r) :
    ENNReal.ofReal (r ^ 3) * ‖average w f r x‖ₑ ^ (3 : ℕ) ≤
      ENNReal.ofReal ceiling * eLpNorm f 3 volume ^ 3 := by
  have hm : Measurable (fun y ↦ ‖f (atScale (x, r) y)‖ₑ ^ (3 : ℕ)) :=
    ((continuous_eNorm.comp (hf.comp (scale_continuous (x, r)))).measurable.pow_const 3)
  have h := probability_moment hw hf (x, r) (by decide : 3 ≠ 0)
  rw [law, lintegral_withDensity_eq_lintegral_mul _ hw.continuous.measurable.ennreal_ofReal hm] at h
  rw [← affine_cube hf x hr, mul_left_comm (ENNReal.ofReal ceiling)]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact h.trans (lintegral_mono fun y ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb y)) _)

theorem scaled_sup (hw : Probability w) (hb : ∀ y, w y ≤ ceiling) (hf : Continuous f)
    (x : Space) (hr : 0 < r) :
    ENNReal.ofReal r * ‖average w f r x‖ₑ ≤ ENNReal.ofReal ceiling * eLpNorm f 3 volume := by
  have hc := zero_lt_one.trans_le ceiling_ge
  apply nat_power_le (by decide : 3 ≠ 0)
  rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow hc.le]
  exact (scaled_cube hw hb hf x hr).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_self_pow₀ ceiling_ge (by decide))) _)

theorem scaled_six (hw : Probability w) (hb : ∀ y, w y ≤ ceiling) (hf : Continuous f)
    (hr : 0 < r) : ENNReal.ofReal r * eLpNorm (average w f r) 6 volume ^ 2 ≤
      ENNReal.ofReal ceiling * eLpNorm f 3 volume ^ 2 := by
  have hm := average_measurable hw.continuous hf r
  have hc := zero_lt_one.trans_le ceiling_ge
  have he : (∫⁻ x, ‖average w f r x‖ₑ ^ (6 : ℕ)) = eLpNorm (average w f r) 6 volume ^ 6 := by
    simpa only [Nat.cast_ofNat] using Energy.norm_power hm (by decide : 6 ≠ 0)
  have hh : (∫⁻ x, ‖average w f r x‖ₑ ^ (3 : ℕ)) = eLpNorm (average w f r) 3 volume ^ 3 := by
    simpa only [Nat.cast_ofNat] using Energy.norm_power hm (by decide : 3 ≠ 0)
  apply nat_power_le (by decide : 3 ≠ 0)
  rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, show 2 * 3 = 6 by rfl, ← he,
    ← ENNReal.ofReal_pow hr.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal ceiling * eLpNorm f 3 volume ^ 3) *
        ‖average w f r x‖ₑ ^ (3 : ℕ) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, ← mul_assoc]
      exact mul_le_mul_left (scaled_cube hw hb hf x hr) _
    _ = _ * (∫⁻ x, ‖average w f r x‖ₑ ^ (3 : ℕ)) :=
      lintegral_const_mul'' _ (hm.eNorm.pow_const (3 : ℕ))
    _ ≤ (ENNReal.ofReal ceiling * eLpNorm f 3 volume ^ 3) * (eLpNorm f 3 volume ^ 3) := by
      rw [hh]
      exact mul_le_mul_right (ENNReal.pow_le_pow_left (three hw hf r)) _
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add, ← ENNReal.ofReal_pow hc.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_self_pow₀ ceiling_ge (by decide))) _

theorem weighted_six (hw : Probability w) (hb : ∀ y, w y ≤ ceiling) (hf : Continuous f)
    (ha : 0 ≤ A) (he : eLpNorm f 3 volume ≤ ENNReal.ofReal A) (hr : 0 ≤ r) :
    ENNReal.ofReal (2 * r) * eLpNorm (average w f r) 6 volume ^ 2 ≤
      ENNReal.ofReal (2 * ceiling * A ^ 2) := by
  rcases hr.eq_or_lt with hr | hr
  · simp [← hr]
  have hc := zero_lt_one.trans_le ceiling_ge
  rw [ENNReal.ofReal_mul zero_le_two, mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow ha, mul_assoc]
  exact mul_le_mul_right ((scaled_six hw hb hf hr).trans
    (mul_le_mul_right (ENNReal.pow_le_pow_left he) _)) _

theorem gaussian_six (hf : Continuous f) (hr : 0 < r) :
    ENNReal.ofReal r * eLpNorm (average gaussian f r) 6 volume ^ 2 ≤
      ENNReal.ofReal ceiling * eLpNorm f 3 volume ^ 2 :=
  scaled_six gaussian_prob gaussian_le hf hr

end DoubleExp.Heat
