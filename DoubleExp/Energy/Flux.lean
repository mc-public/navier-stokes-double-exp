module

public import DoubleExp.Energy.Cutoff
public import DoubleExp.Analysis.Energy
public import DoubleExp.Stopping.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of the signed energy flux by the uncentered density

The pressure product is bounded before integrating. The zeroth-order density
cost uses the first derivative of the test only. The kinetic cost has a separate
second derivative, so the large initial ball never enters the energy budget.
-/

public section
noncomputable section
namespace DoubleExp.Energy

open Set MeasureTheory Metric Real Conj Spatial
open scoped ENNReal

variable {J : Set ℝ} {u : Velocity} {K r t : ℝ}

theorem advect_bound (u : Velocity) (φ : ScalarField) (z : SpaceTime) :
    |advect u φ z| ≤ ‖u z‖ * √(gradSq φ z) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [component, abs_mul, gradSq, Real.norm_eq_abs, EuclideanSpace.norm_eq]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem pressure_product {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * |y| ≤ x ^ 3 + |y| ^ (3 / 2 : ℝ) := by
  rcases le_total |y| (x ^ 2) with h | h
  · have hm := mul_le_mul_of_nonneg_left h hx
    linarith only [hm, rpow_nonneg (abs_nonneg y) (3 / 2)]
  · have he : x ≤ √|y| := (le_sqrt hx (abs_nonneg _)).mpr h
    have hs : √|y| * |y| = |y| ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add_one' (abs_nonneg _) (by norm_num),
        show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
      (hs.le.trans (le_add_of_nonneg_left (pow_nonneg hx _)))

theorem density_nonneg (u : Velocity) (p : Pressure) (z : SpaceTime) : 0 ≤ density u p z := by
  unfold density
  positivity

theorem head_cost (u : Velocity) (p : Pressure) (z : SpaceTime) :
    ‖u z‖ * |head u p z| ≤ 3 * density u p z := by
  change ‖u z‖ * |‖u z‖ ^ 2 + 2 * p z| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (norm_nonneg _)).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos zero_lt_two, density]
  linarith only [pressure_product (norm_nonneg (u z)) (p z),
    rpow_nonneg (abs_nonneg (p z)) (3 / 2)]

theorem flux_point (hK : Bounds K) (hr : 0 < r) (u : Velocity) (p : Pressure) (z : SpaceTime) :
    |flux (test r) u p z| ≤ K / r ^ 2 * ‖u z‖ ^ 2 + (3 * (K / r)) * density u p z := by
  have hk := hK.pos
  have ha := (advect_bound u (test r) z).trans
    (mul_le_mul_of_nonneg_left (hK.grad hr z) (norm_nonneg _))
  simp only [flux, Pi.add_apply, Pi.mul_apply, speed]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖u z‖)]
  refine add_le_add (mul_le_mul_of_nonneg_right (hK.laplacian hr z) (sq_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (head_cost u p z) (div_pos hk hr).le]

theorem flux_integral (hK : Bounds K) (hr : 0 < r) (hu : Smooth J u) (ht : t ∈ J)
    (p : Pressure) :
    ‖total (flux (test r) u p) t‖ₑ ≤ ENNReal.ofReal (K / r ^ 2) * kinetic u (ball 0 r) t +
      ENNReal.ofReal (3 * (K / r)) * ∫⁻ y, Stopping.amount u p (y, t) := by
  have hk := hK.pos
  have hm : Measurable (fun y : Space ↦ ENNReal.ofReal (K / r ^ 2) *
      ENNReal.ofReal (‖u (y, t)‖ ^ 2)) := by
    have hc : Continuous (fun y ↦ ‖u (y, t)‖ ^ 2) := (slice_continuous hu ht).norm.pow 2
    exact measurable_const.mul hc.measurable.ennreal_ofReal
  rw [kinetic, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left (hm.indicator measurableSet_ball)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : Space) r
  · rw [indicator_of_mem hy, ← ofReal_norm, Real.norm_eq_abs, Stopping.amount,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ K / r ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (K / r)),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (density_nonneg _ _ _))]
    exact ENNReal.ofReal_le_ofReal (flux_point hK hr u p (y, t))
  · simp only [flux_outer hr hy, eNorm_zero, zero_le]

end DoubleExp.Energy
