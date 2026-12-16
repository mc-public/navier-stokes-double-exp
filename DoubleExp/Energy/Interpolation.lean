module

public import DoubleExp.Energy.Window
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cubic interpolation with extended nonnegative norms

The spatial inequality uses Hölder with exponents 4/3 and 4. Keeping one L²
factor out and bounding the remaining product by the sum of two squares makes
the time integral linear in the dissipation. No quotient of infinite norms occurs.
-/

public section
noncomputable section
namespace DoubleExp.Energy

open Set Real MeasureTheory Conj Spatial
open scoped ENNReal NNReal

variable {J : Set ℝ} {t : ℝ} {v : Velocity}

theorem norm_power {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ x, ‖f x‖ₑ ^ n ∂μ) = eLpNorm f n μ ^ n := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0)) (by exact_mod_cast hn) hf
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using he.symm

theorem interpolate {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ) ≤
      eLpNorm f 2 μ ^ (3 / 2 : ℝ) * eLpNorm f 6 μ ^ (3 / 2 : ℝ) := by
  have hc : Real.HolderConjugate (4 / 3) 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hm := hf.eNorm.pow_const (3 / 2 : ℝ)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hm hm
  simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by norm_num : (0 : ℝ) ≤ 3 / 2), ← ENNReal.rpow_mul] at he
  norm_num [ENNReal.rpow_ofNat] at he
  refine he.trans_eq ?_
  rw [norm_power hf (by decide : 2 ≠ 0), norm_power hf (by decide : 6 ≠ 0),
    ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul]
  norm_num

theorem split_power (x y : ℝ≥0∞) :
    x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) ≤ x * (x ^ 2 + y ^ 2) := by
  have h₁ : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by norm_num), ENNReal.rpow_one]
  have h₂ (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (3 / 2 : ℝ) = a ^ 2 := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 + 3 / 2 : ℝ) = 2 by norm_num, ENNReal.rpow_ofNat]
  rw [h₁, mul_assoc]
  apply mul_le_mul_right
  rcases le_total x y with h | h
  · exact (mul_le_mul_left (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)) _).trans
      ((h₂ y).le.trans le_add_self)
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 3 / 2)) _).trans
      ((h₂ x).le.trans le_self_add)

theorem sq_add (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  have he (a : ℝ≥0∞) : (a + a) ^ 2 = 4 * a ^ 2 := by
    rw [← two_mul, mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
  rcases le_total x y with h | h
  · exact (ENNReal.pow_le_pow_left (add_le_add_left h y)).trans
      ((he y).le.trans (mul_le_mul_right le_add_self _))
  · exact (ENNReal.pow_le_pow_left (add_le_add_right h x)).trans
      ((he x).le.trans (mul_le_mul_right le_self_add _))

theorem dissipation_sq (h : IntervalOK J) (hv : Smooth J v) (ht : t ∈ J) (D : Set Space) :
    eLpNorm (fun y ↦ gradNorm v (y, t)) 2 (volume.restrict D) ^ 2 = dissipation v D t := by
  have hm := (continuous_grad h hv ht).aestronglyMeasurable (μ := volume.restrict D)
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hm
  norm_num [ENNReal.rpow_ofNat] at he
  refine he.trans (lintegral_congr fun y ↦ ?_)
  rw [← ofReal_norm, Real.norm_of_nonneg (gradNorm_nonneg _ _),
    ← ENNReal.ofReal_pow (gradNorm_nonneg _ _), gradNorm_sq]

theorem cubic_slice (hv : Smooth J v) (ht : t ∈ J) (D : Set Space) {U : ℝ≥0∞}
    (hk : kinetic v D t ≤ U ^ 2) :
    (∫⁻ y in D, ENNReal.ofReal (‖v (y, t)‖ ^ 3)) ≤ U * (U ^ 2 + six v D t ^ 2) := by
  have hm := (slice_continuous hv ht).aestronglyMeasurable (μ := volume.restrict D)
  rw [kinetic_sq hv ht] at hk
  have he : eLpNorm (fun y ↦ v (y, t)) 2 (volume.restrict D) ≤ U := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
    exact hk
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (interpolate hm).trans ((split_power _ _).trans
    (mul_le_mul he (add_le_add_left hk _) zero_le zero_le))

end DoubleExp.Energy
