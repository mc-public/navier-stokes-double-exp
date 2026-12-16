module

public import DoubleExp.Heat.Weights
public import DoubleExp.Energy.Interpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Contraction for averages of translations and signed errors

At every radius, including zero, probability averaging is an Lᵖ contraction.
We also allow a signed weight dominated by a multiple of a probability density.
This version will control the error from differentiating a spatial cutoff.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Set MeasureTheory Real
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w k : Space → ℝ} {C : ℝ} {f : Space → E}

def atScale (z : SpaceTime) (y : Space) := z.1 + z.2 • y
def blend (k : Space → ℝ) (f : Space → E) (z : SpaceTime) := ∫ y, k y • f (atScale z y)
def average (k : Space → ℝ) (f : Space → E) (r : ℝ) (x : Space) := blend k f (x, r)

theorem scale_continuous (z : SpaceTime) : Continuous (atScale z) := by unfold atScale; fun_prop

theorem average_measurable (hk : Continuous k) (hf : Continuous f) (r : ℝ) :
    AEStronglyMeasurable (average k f r) volume := by
  have hc : Continuous (fun z : Space × Space ↦ k z.2 • f (z.1 + r • z.2)) := by fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

theorem initial [CompleteSpace E] (hw : Probability w) (f : Space → E) (x : Space) :
    blend w f (x, 0) = f x := by
  simp only [blend, atScale, zero_smul, add_zero, integral_smul_const, hw.mass, one_smul]

theorem as_probability (hw : Probability w) (f : Space → E) (z : SpaceTime) :
    blend w f z = ∫ y, f (atScale z y) ∂law w := by
  rw [law, integral_withDensity_eq_integral_toReal_smul hw.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw.nonneg _), blend]

theorem signed_first (hw : Probability w) (hc : 0 ≤ C) (h : ∀ y, |k y| ≤ C * w y)
    (hf : Continuous f) (z : SpaceTime) :
    ‖blend k f z‖ₑ ≤ ENNReal.ofReal C * eLpNorm (f ∘ atScale z) 1 (law w) := by
  have hm := (hf.comp (scale_continuous z)).stronglyMeasurable
  have he : Measurable (fun x ↦ ‖(f ∘ atScale z) x‖ₑ) :=
    (continuous_eNorm.comp (hf.comp (scale_continuous z))).measurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, law,
    lintegral_withDensity_eq_lintegral_mul _ hw.continuous.measurable.ennreal_ofReal he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  simp only [Pi.mul_apply, Function.comp_apply, ← mul_assoc, ← ofReal_norm, norm_smul]
  rw [Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h y)) _

theorem moment (hw : Probability w) (hc : 0 ≤ C) (h : ∀ y, |k y| ≤ C * w y)
    (hf : Continuous f) (z : SpaceTime) {n : ℕ} (hn : n ≠ 0) :
    ‖blend k f z‖ₑ ^ n ≤ ENNReal.ofReal C ^ n * ∫⁻ y, ‖f (atScale z y)‖ₑ ^ n ∂law w := by
  have : IsProbabilityMeasure (law w) := hw.law_prob
  have hp : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he := (signed_first hw hc h hf z).trans
    (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hp) _)
  refine (ENNReal.pow_le_pow_left he).trans_eq ?_
  rw [mul_pow, ← Energy.norm_power (hf.comp (scale_continuous z)).aestronglyMeasurable hn]
  rfl

theorem probability_moment (hw : Probability w) (hf : Continuous f) (z : SpaceTime)
    {n : ℕ} (hn : n ≠ 0) :
    ‖blend w f z‖ₑ ^ n ≤ ∫⁻ y, ‖f (atScale z y)‖ₑ ^ n ∂law w := by
  simpa only [ENNReal.ofReal_one, one_pow, one_mul] using moment (k := w) hw zero_le_one
    (fun y ↦ by rw [abs_of_nonneg (hw.nonneg y), one_mul]) hf z hn

omit [NormedSpace ℝ E] in
theorem translated_moment (hw : Probability w) (hf : Continuous f) (r : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∫⁻ x, ∫⁻ y, ‖f (atScale (x, r) y)‖ₑ ^ n ∂law w) = eLpNorm f n volume ^ n := by
  have : IsProbabilityMeasure (law w) := hw.law_prob
  have hm : Continuous (fun z : Space × Space ↦ f (z.1 + r • z.2)) := by fun_prop
  have he (y : Space) : (∫⁻ x, ‖f (atScale (x, r) y)‖ₑ ^ n) = ∫⁻ x, ‖f x‖ₑ ^ n :=
    (measurePreserving_add_right volume (r • y)).lintegral_comp_emb
      (MeasurableEquiv.addRight (r • y)).measurableEmbedding (fun x ↦ ‖f x‖ₑ ^ n)
  rw [lintegral_lintegral_swap ((continuous_eNorm.comp hm).measurable.pow_const n).aemeasurable]
  simp only [he, lintegral_const, measure_univ, mul_one]
  exact Energy.norm_power hf.aestronglyMeasurable hn

theorem average_bound (hw : Probability w) (hk : Continuous k) (hc : 0 ≤ C)
    (h : ∀ y, |k y| ≤ C * w y) (hf : Continuous f) (r : ℝ) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (average k f r) n volume ≤ ENNReal.ofReal C * eLpNorm f n volume := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < n by positivity), ENNReal.rpow_natCast,
    ENNReal.rpow_natCast, ← Energy.norm_power (average_measurable hk hf r) hn, mul_pow]
  refine (lintegral_mono fun x ↦ moment hw hc h hf (x, r) hn).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    translated_moment hw hf r hn]

theorem contraction (hw : Probability w) (hf : Continuous f) (r : ℝ) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm (average w f r) n volume ≤ eLpNorm f n volume := by
  simpa only [ENNReal.ofReal_one, one_mul] using average_bound hw hw.continuous zero_le_one
    (fun y ↦ by rw [abs_of_nonneg (hw.nonneg y), one_mul]) hf r hn

theorem two (hw : Probability w) (hf : Continuous f) (r : ℝ) :
    eLpNorm (average w f r) 2 volume ≤ eLpNorm f 2 volume := by
  simpa only [Nat.cast_ofNat] using contraction hw hf r (by decide : 2 ≠ 0)

theorem three (hw : Probability w) (hf : Continuous f) (r : ℝ) :
    eLpNorm (average w f r) 3 volume ≤ eLpNorm f 3 volume := by
  simpa only [Nat.cast_ofNat] using contraction hw hf r (by decide : 3 ≠ 0)

end DoubleExp.Heat
