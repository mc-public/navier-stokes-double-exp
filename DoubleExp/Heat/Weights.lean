module

public import DoubleExp.Weights.Exhaustion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Gaussian probability weights in the variable of translation

Cutting off the translation variable instead of the initial field preserves the
divergence equation. Normalizing each truncated Gaussian preserves its mass exactly.
The lower bound uses a fixed ball and is independent of the truncation index.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Real Set MeasureTheory Metric Conj.Cut
open scoped ENNReal

structure Probability (w : Space → ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ y, 0 ≤ w y
  integrable : Integrable w volume
  mass : (∫ y, w y) = 1

def law (w : Space → ℝ) := volume.withDensity (fun y ↦ ENNReal.ofReal (w y))

theorem Probability.law_prob {w : Space → ℝ} (h : Probability w) :
    IsProbabilityMeasure (law w) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg),
    h.mass, ENNReal.ofReal_one]

def bell (y : Space) := exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)
def raw (n : ℕ) (y : Space) := cutoff n y * bell y
def mass (n : ℕ) := ∫ y, raw n y
def fullMass := ∫ y, bell y
def coreMass := ∫ y in ball (0 : Space) 1, bell y
def weight (n : ℕ) (y : Space) := (mass n)⁻¹ * raw n y
def gaussian (y : Space) := fullMass⁻¹ * bell y
def ceiling := 1 + coreMass⁻¹

theorem bell_pos (y : Space) : 0 < bell y := exp_pos _

theorem bell_le (y : Space) : bell y ≤ 1 := by
  rw [bell, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem bell_smooth : ContDiff ℝ (⊤ : ℕ∞) bell := by
  have he : bell = fun y : Space ↦ exp (-(1 / 4 : ℝ) * inner ℝ y y) := by
    funext y
    rw [real_inner_self_eq_norm_sq]; rfl
  rw [he]
  exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).exp

theorem fullMass_eq : fullMass = (π / (1 / 4)) ^ (3 / 2 : ℝ) := by
  unfold fullMass bell
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  norm_num [Space]

theorem fullMass_pos : 0 < fullMass := by rw [fullMass_eq]; positivity

theorem bell_integrable : Integrable bell volume := by
  by_contra hn
  exact fullMass_pos.ne' (integral_undef hn)

theorem coreMass_pos : 0 < coreMass := by
  rw [coreMass, integral_pos_iff_support_of_nonneg (fun x ↦ (bell_pos x).le)
    bell_integrable.integrableOn]
  have he : Function.support bell = univ := eq_univ_of_forall fun x ↦ (bell_pos x).ne'
  rw [he, Measure.restrict_apply_univ]
  exact measure_ball_pos _ _ zero_lt_one

theorem core_le_full : coreMass ≤ fullMass :=
  setIntegral_le_integral bell_integrable (ae_of_all _ fun y ↦ (bell_pos y).le)

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  bump.hasCompactSupport.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr
    (factor_pos n).ne').unit)

theorem raw_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (raw n) := (cutoff_smooth n).mul bell_smooth
theorem raw_compact (n : ℕ) : HasCompactSupport (raw n) := (cutoff_compact n).mul_right
theorem raw_integrable (n : ℕ) : Integrable (raw n) volume :=
  (raw_smooth n).continuous.integrable_of_hasCompactSupport (raw_compact n)

theorem raw_nonneg (n : ℕ) (y : Space) : 0 ≤ raw n y :=
  mul_nonneg (bounds n (y, 0)).1 (bell_pos y).le

theorem raw_le (n : ℕ) (y : Space) : raw n y ≤ bell y :=
  mul_le_of_le_one_left (bell_pos y).le (bounds n (y, 0)).2

theorem raw_core (n : ℕ) {y : Space} (hy : y ∈ ball (0 : Space) 1) : raw n y = bell y := by
  have hx : factor n • y ∈ ball (0 : Space) bump.rIn := by
    rw [mem_ball_zero_iff, norm_smul_of_nonneg (factor_pos n).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_le n)).trans_lt (mem_ball_zero_iff.mp hy)
  have h : cutoff n y = 1 := (bump.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  rw [raw, h, one_mul]

theorem mass_lower (n : ℕ) : coreMass ≤ mass n := by
  have he : EqOn bell (raw n) (ball 0 1) := fun _ hy ↦ (raw_core n hy).symm
  rw [coreMass, setIntegral_congr_fun measurableSet_ball he]
  exact setIntegral_le_integral (raw_integrable n) (ae_of_all _ (raw_nonneg n))

theorem mass_pos (n : ℕ) : 0 < mass n := coreMass_pos.trans_le (mass_lower n)

theorem weight_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (weight n) := contDiff_const.mul (raw_smooth n)
theorem weight_compact (n : ℕ) : HasCompactSupport (weight n) := (raw_compact n).mul_left

theorem weight_prob (n : ℕ) : Probability (weight n) := by
  refine ⟨(weight_smooth n).continuous, fun y ↦ mul_nonneg (inv_pos.mpr (mass_pos n)).le
    (raw_nonneg n y), (raw_integrable n).const_mul _, ?_⟩
  unfold weight
  rw [integral_const_mul, ← mass, inv_mul_cancel₀ (mass_pos n).ne']

theorem gaussian_prob : Probability gaussian := by
  refine ⟨continuous_const.mul bell_smooth.continuous, fun y ↦
    (mul_pos (inv_pos.mpr fullMass_pos) (bell_pos y)).le, bell_integrable.const_mul _, ?_⟩
  unfold gaussian
  rw [integral_const_mul, ← fullMass, inv_mul_cancel₀ fullMass_pos.ne']

theorem ceiling_ge : 1 ≤ ceiling := le_add_of_nonneg_right (inv_pos.mpr coreMass_pos).le

theorem weight_le (n : ℕ) (y : Space) : weight n y ≤ ceiling :=
  (mul_le_of_le_one_right (inv_pos.mpr (mass_pos n)).le ((raw_le n y).trans (bell_le y))).trans
    ((inv_anti₀ coreMass_pos (mass_lower n)).trans (le_add_of_nonneg_left zero_le_one))

theorem gaussian_le (y : Space) : gaussian y ≤ ceiling :=
  (mul_le_of_le_one_right (inv_pos.mpr fullMass_pos).le (bell_le y)).trans
    ((inv_anti₀ coreMass_pos core_le_full).trans (le_add_of_nonneg_left zero_le_one))

end DoubleExp.Heat
