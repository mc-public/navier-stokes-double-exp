module

public import DoubleExp.Smallness.Split
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact interpolation giving the exponent 12/11 -/

public section
noncomputable section
namespace DoubleExp.Smallness

open Real MeasureTheory
open scoped ENNReal

theorem three_interpolation {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {f : X → V} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f (3 / 2) μ ^ (1 / 11 : ℝ) *
      eLpNorm f (10 / 3) μ ^ (10 / 11 : ℝ) := by
  -- These are the exponents for the normalized factors in the product |f| = |f|^(1/11)|f|^(10/11).
  let g := fun x ↦ ‖f x‖ ^ (1 / 11 : ℝ)
  let h := fun x ↦ ‖f x‖ ^ (10 / 11 : ℝ)
  have hp : (33 / 2 : ℝ≥0∞).toReal = 33 / 2 := by norm_num [ENNReal.toReal_div]
  have hq : (11 / 3 : ℝ≥0∞).toReal = 11 / 3 := by norm_num [ENNReal.toReal_div]
  have hh : ENNReal.HolderTriple (33 / 2) (11 / 3) 3 := by
    apply ENNReal.HolderTriple.of_toReal
    rw [hp, hq, ENNReal.toReal_ofNat]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hg : AEStronglyMeasurable g μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hh' : AEStronglyMeasurable h μ := (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have he : (fun x ↦ g x * h x) = fun x ↦ ‖f x‖ := by
    funext x
    dsimp [g, h]
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
      show (1 / 11 + 10 / 11 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h₁ : (33 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 / 11) = 3 / 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, hp, ENNReal.toReal_ofReal (by norm_num)]
    norm_num [ENNReal.toReal_div]
  have h₂ : (11 / 3 : ℝ≥0∞) * ENNReal.ofReal (10 / 11) = 10 / 3 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul, hq, ENNReal.toReal_ofReal (by norm_num)]
    norm_num [ENNReal.toReal_div]
  have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (f := g) (g := h)
    (p := 33 / 2) (q := 11 / 3) (r := 3)
    (fun a b : ℝ ↦ a * b) 1 continuous_mul hg hh'
    (ae_of_all _ fun x ↦ by simp only [norm_mul, NNReal.coe_one, one_mul]; exact le_rfl)
  rw [he, ENNReal.coe_one, one_mul, eLpNorm_norm f hf] at hb
  dsimp [g, h] at hb
  rw [eLpNorm_norm_rpow _ hf (by norm_num), eLpNorm_norm_rpow _ hf (by norm_num), h₁, h₂] at hb
  exact hb

end DoubleExp.Smallness
