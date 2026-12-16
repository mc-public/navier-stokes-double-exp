module

public import DoubleExp.Restart.Scaling
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating the transverse multiplier

Writing the weight as a smooth function of a strictly positive quadratic avoids
differentiating a norm at the origin. The longitudinal derivative is identically zero.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Real

def multiplier (ρ : ℝ) (z : SpaceTime) : ℝ := amplitude ρ z.1

theorem multiplier_pos {ρ : ℝ} (hρ : 0 < ρ) (z : SpaceTime) : 0 < multiplier ρ z := by
  unfold multiplier amplitude transverseWeight
  positivity

theorem multiplier_sq {ρ : ℝ} (hρ : 0 < ρ) (z : SpaceTime) :
    multiplier ρ z ^ 2 = ρ ^ 3 * transverseWeight (ρ • tail z.1) := by
  unfold multiplier amplitude transverseWeight
  rw [mul_pow, sq_sqrt (pow_pos hρ 3).le, sq_sqrt (exp_pos _).le]

namespace Weight

def proj (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

def quad (ρ : ℝ) (y : Space) : ℝ := 1 + ρ ^ 2 * (y 1 * y 1 + y 2 * y 2)

def coeff (ρ : ℝ) (i : Fin 3) : ℝ := if i = 0 then 0 else ρ ^ 2

def direction (ρ : ℝ) (i : Fin 3) (y : Space) : ℝ := coeff ρ i * y i / √(quad ρ y)

theorem quad_ge_one (ρ : ℝ) (y : Space) : 1 ≤ quad ρ y := by
  unfold quad
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

theorem quad_pos (ρ : ℝ) (y : Space) : 0 < quad ρ y := zero_lt_one.trans_le (quad_ge_one ρ y)

theorem sqrt_ge_one (ρ : ℝ) (y : Space) : 1 ≤ √(quad ρ y) :=
  le_sqrt_of_sq_le (by simpa using quad_ge_one ρ y)

theorem quad_smooth (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (quad ρ) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ 1 + ρ ^ 2 *
    (proj 1 y * proj 1 y + proj 2 y * proj 2 y))
  fun_prop

def radial (ρ x : ℝ) : ℝ := √(ρ ^ 3) * exp (-√x / 2)

def slope (ρ x : ℝ) : ℝ := -radial ρ x / (4 * √x)

def curvature (ρ x : ℝ) : ℝ := radial ρ x * (1 + 2 / √x) / (16 * (√x) ^ 2)

theorem amplitude_eq (ρ : ℝ) : amplitude ρ = radial ρ ∘ quad ρ := by
  funext y
  have h : 1 + ‖ρ • tail y‖ ^ 2 = quad ρ y := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    simp [tail, quad, Fin.sum_univ_succ, pow_two]
  simp only [amplitude, transverseWeight, Function.comp_apply, radial, h, exp_half]

theorem amplitude_smooth (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (amplitude ρ) := by
  rw [amplitude_eq]
  exact contDiff_const.mul (((quad_smooth ρ).sqrt (fun y ↦ (quad_pos ρ y).ne')).neg.div_const 2).exp

theorem radial_deriv (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (radial ρ) (slope ρ x) x := by
  have h := (((hasDerivAt_sqrt hx.ne').neg.div_const 2).exp).const_mul (√(ρ ^ 3))
  convert h using 1
  · rfl
  unfold slope radial
  simp only [Pi.neg_apply]
  ring

theorem slope_deriv (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (slope ρ) (curvature ρ x) x := by
  have hs := sqrt_pos.mpr hx
  have h := (radial_deriv ρ hx).neg.div ((hasDerivAt_sqrt hx.ne').const_mul 4)
    (by positivity)
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  unfold curvature slope
  field_simp
  ring

def dQuad (ρ : ℝ) (y : Space) : Space →L[ℝ] ℝ :=
  ρ ^ 2 • ((y 1 • proj 1 + y 1 • proj 1) + (y 2 • proj 2 + y 2 • proj 2))

theorem quad_deriv (ρ : ℝ) (y : Space) : HasFDerivAt (quad ρ) (dQuad ρ y) y := by
  have h₁ : HasFDerivAt (proj 1) (proj 1) y := (proj 1).hasFDerivAt
  have h₂ : HasFDerivAt (proj 2) (proj 2) y := (proj 2).hasFDerivAt
  exact (((h₁.fun_mul h₁).fun_add (h₂.fun_mul h₂)).const_mul (ρ ^ 2)).const_add 1

theorem dQuad_apply (ρ : ℝ) (y : Space) (i : Fin 3) :
    dQuad ρ y (EuclideanSpace.single i 1) = 2 * coeff ρ i * y i := by
  fin_cases i <;> simp [dQuad, coeff, proj, EuclideanSpace.proj, EuclideanSpace.single] <;> ring

theorem first (ρ : ℝ) (i : Fin 3) : dx i (multiplier ρ) = fun z ↦
    slope ρ (quad ρ z.1) * (2 * coeff ρ i * z.1 i) := by
  funext z
  have h := (radial_deriv ρ (quad_pos ρ z.1)).comp_hasFDerivAt z.1 (quad_deriv ρ z.1)
  change fderiv ℝ (amplitude ρ) z.1 (EuclideanSpace.single i 1) = _
  rw [amplitude_eq, h.fderiv, smul_apply, smul_eq_mul, dQuad_apply]

theorem second (ρ : ℝ) (i : Fin 3) (z : SpaceTime) :
    dx i (dx i (multiplier ρ)) z =
      curvature ρ (quad ρ z.1) * (2 * coeff ρ i * z.1 i) ^ 2 +
        slope ρ (quad ρ z.1) * (2 * coeff ρ i) := by
  rw [first]
  have h := (slope_deriv ρ (quad_pos ρ z.1)).comp_hasFDerivAt z.1 (quad_deriv ρ z.1)
  have hp : HasFDerivAt (proj i) (proj i) z.1 := (proj i).hasFDerivAt
  have hm := h.fun_mul (hp.const_mul (2 * coeff ρ i))
  have e := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hm.fderiv
  have hei : proj i (EuclideanSpace.single i 1) = 1 := by
    simp [proj, EuclideanSpace.proj, EuclideanSpace.single]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, dQuad_apply, hei] at e
  refine e.trans ?_
  change slope ρ (quad ρ z.1) * (2 * coeff ρ i * 1) +
    2 * coeff ρ i * z.1 i * (curvature ρ (quad ρ z.1) * (2 * coeff ρ i * z.1 i)) = _
  ring

theorem first_log (ρ : ℝ) (i : Fin 3) (z : SpaceTime) :
    dx i (multiplier ρ) z = multiplier ρ z * (-direction ρ i z.1 / 2) := by
  rw [first, multiplier, amplitude_eq]
  simp only [Function.comp_apply, direction, slope]
  ring

theorem second_log (ρ : ℝ) (i : Fin 3) (z : SpaceTime) :
    dx i (dx i (multiplier ρ)) z = multiplier ρ z *
      ((1 + 2 / √(quad ρ z.1)) * direction ρ i z.1 ^ 2 / 4 -
        coeff ρ i / (2 * √(quad ρ z.1))) := by
  rw [second, multiplier, amplitude_eq]
  simp only [Function.comp_apply, curvature, direction, slope]
  ring

theorem direction_bound {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (y : Space) :
    ∑ i : Fin 3, direction ρ i y ^ 2 ≤ 1 := by
  have hr : ρ ^ 2 ≤ 1 := by nlinarith
  have hsum : 0 ≤ ρ ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by positivity
  have h := mul_le_of_le_one_left hsum hr
  simp [Fin.sum_univ_succ, direction, coeff, div_pow, sq_sqrt (quad_pos ρ y).le]
  rw [← add_div, div_le_iff₀ (quad_pos ρ y)]
  unfold quad
  linarith only [h]

theorem direction_component {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (i : Fin 3) (y : Space) :
    direction ρ i y ^ 2 ≤ 1 := by
  refine le_trans ?_ (direction_bound hρ h1 y)
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (direction ρ j y)) (Finset.mem_univ i)

theorem second_component {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (i : Fin 3) (z : SpaceTime) :
    |dx i (dx i (multiplier ρ)) z| ≤ multiplier ρ z := by
  have hs := sqrt_ge_one ρ z.1
  have hs0 := zero_lt_one.trans_le hs
  have hd := direction_component hρ h1 i z.1
  have hq : 0 ≤ coeff ρ i ∧ coeff ρ i ≤ 1 := by
    unfold coeff
    split <;> constructor <;> nlinarith
  have hnum : 1 + 2 / √(quad ρ z.1) ≤ 3 := by
    have h : 2 / √(quad ρ z.1) ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
    linarith
  have hc : coeff ρ i / (2 * √(quad ρ z.1)) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpos := mul_nonneg (by positivity : 0 ≤ 1 + 2 / √(quad ρ z.1))
    (sq_nonneg (direction ρ i z.1))
  have hupper := mul_le_mul hnum hd (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have hnonneg := div_nonneg hq.1 (by positivity : 0 ≤ 2 * √(quad ρ z.1))
  rw [second_log, abs_mul, abs_of_pos (multiplier_pos hρ z)]
  apply mul_le_of_le_one_right (multiplier_pos hρ z).le
  rw [abs_le]
  constructor <;> linarith only [hpos, hupper, hnonneg, hc]

end Weight

theorem multiplier_smooth (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (multiplier ρ) :=
  (Weight.amplitude_smooth ρ).comp contDiff_fst

theorem multiplier_longitudinal (ρ : ℝ) : dx 0 (multiplier ρ) = 0 := by
  funext z
  simp [Weight.first_log, Weight.direction, Weight.coeff]

/-- Euclidean rather than componentwise bound on the first derivative. -/
theorem multiplier_grad {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (z : SpaceTime) :
    gradSq (multiplier ρ) z ≤ (multiplier ρ z / 2) ^ 2 := by
  calc
    _ = ∑ i : Fin 3, (multiplier ρ z / 2) ^ 2 * Weight.direction ρ i z.1 ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Weight.first_log, Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (Weight.direction_bound hρ h1 z.1)

theorem multiplier_lap {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (z : SpaceTime) :
    |lap (multiplier ρ) z| ≤ 2 * multiplier ρ z := by
  have hzero : dx 0 (dx 0 (multiplier ρ)) z = 0 := by
    rw [multiplier_longitudinal]
    simp [dx]
  simp only [lap, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    hzero, zero_add, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (Weight.second_component hρ h1 1 z)
    (Weight.second_component hρ h1 2 z))

end DoubleExp.Restart
