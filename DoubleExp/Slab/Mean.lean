module

public import DoubleExp.Slab.Average
public import DoubleExp.Restart.Section
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric interpolation and integration over centers in Proposition 4.3

The exact two rates of the manuscript are verified before majorizing both by one
integrable function, t^(1/4) exp(−|z|). The latter has a bound independent of B.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open MeasureTheory Set Real
open scoped ENNReal

variable {a B z t C u : ℝ}

theorem mean_bound (hC : 0 < C) (ht : t ∈ short) (hu : 0 ≤ u)
    (hu₁ : u ≤ 256 * t) (hu₂ : u ≤ major C B z t) :
    u ≤ 16 * √C * (√t * exp (tailRate z / 2) + √(√t) * exp (traceRate B z / 2)) := by
  have h₀ := ht.1
  have hp := sqrt_pos.mpr h₀
  have hi := mul_le_mul hu₁ hu₂ hu (by positivity)
  have he : t * (√t)⁻¹ = √t := by rw [← div_eq_mul_inv, div_sqrt]
  have hh : u ^ 2 ≤ 256 * C * (t * exp (tailRate z) + √t * exp (traceRate B z)) := by
    rw [sq]
    refine hi.trans_eq ?_
    rw [major]
    linear_combination 256 * C * exp (traceRate B z) * he
  refine (sq_le_sq₀ hu (by positivity)).mp (hh.trans ?_)
  rw [mul_pow, mul_pow, sq_sqrt hC.le, add_sq, mul_pow, mul_pow, sq_sqrt h₀.le,
    sq_sqrt hp.le, exp_half, exp_half, sq_sqrt (exp_pos _).le, sq_sqrt (exp_pos _).le]
  have hx := mul_nonneg hC.le (mul_nonneg (mul_nonneg (sqrt_nonneg t)
    (sqrt_nonneg (exp (tailRate z)))) (mul_nonneg (sqrt_nonneg (√t))
    (sqrt_nonneg (exp (traceRate B z)))))
  linarith only [hx]

theorem tail_margin (z : ℝ) : 4 * κ * z ^ 2 + tailRate z / 2 ≤ -(z ^ 2) := by
  have hr : 4 * κ + 1 ≤ R ^ 2 / 1600 := by norm_num [R, κ]
  rw [tailRate]
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

theorem trace_margin (h : Params a B) (hz : z ∈ centers a B) :
    4 * κ * z ^ 2 + traceRate B z / 2 ≤ -(B * z) / 4 := by
  have hm : (4 * κ + R ^ 2 / 2) * (5 * η / 4) ≤ 1 / 10 := by norm_num [R, κ, η]
  have hz' : 0 ≤ z := by linarith [h.center_ge hz]
  have hc : 0 ≤ 4 * κ + R ^ 2 / 2 := by have := κ_pos; positivity
  have hl : z ≤ 5 * η / 4 * B := by
    rw [show 5 * η / 4 * B = 5 * right B / 4 by unfold right; ring]
    exact hz.2.le
  have he := mul_le_mul_of_nonneg_left hl hc
  have hf := mul_le_mul_of_nonneg_right hm h.B_pos.le
  have hg : (4 * κ + R ^ 2 / 2) * z ≤ B / 10 := by linarith only [he, hf]
  rw [traceRate]
  linarith only [mul_le_mul_of_nonneg_right hg hz', mul_nonneg h.B_pos.le hz']

theorem interpolated (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hC : 0 < C) (hu : 0 ≤ u) (hu₁ : u ≤ 256 * t) (hu₂ : u ≤ major C B z t) :
    exp (4 * κ * z ^ 2) * u ≤ 16 * √C *
      (√t * exp (-(z ^ 2)) + √(√t) * exp (-(B * z) / 4)) := by
  have he := mul_le_mul_of_nonneg_left (mean_bound hC ht hu hu₁ hu₂) (exp_pos (4 * κ * z ^ 2)).le
  refine he.trans ?_
  rw [mul_left_comm, mul_add, mul_left_comm (exp _) (√t), mul_left_comm (exp _) (√(√t)),
    ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (tail_margin z)) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (trace_margin h hz)) (sqrt_nonneg _)))
    (by positivity)

theorem common_rate (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short) :
    √t * exp (-(z ^ 2)) + √(√t) * exp (-(B * z) / 4) ≤ 2 * (√(√t) * exp (-|z|)) := by
  have hl := h.center_ge hz
  have hx : 0 ≤ z := by linarith
  have hρ : √t ≤ √(√t) := by
    rw [le_sqrt (sqrt_nonneg _) (sqrt_nonneg _)]
    nlinarith [sqrt_small ht, sqrt_nonneg t]
  rw [abs_of_nonneg hx, two_mul]
  exact add_le_add (mul_le_mul hρ (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right h.B_ge hx])) (sqrt_nonneg _))

variable {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)}

def centerMass {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : SpaceTime → E) (a B t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in centers a B, ENNReal.ofReal (exp (4 * κ * z ^ 2)) * average v z t

theorem weighted_average (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hc : 0 < C) (ha : AverageEstimate C) :
    ENNReal.ofReal (exp (4 * κ * z ^ 2)) * average v z t ≤
      ENNReal.ofReal (32 * √C * √(√t)) * ENNReal.ofReal (exp (-|z|)) := by
  obtain ⟨h₁, h₂⟩ := average_real h hz ht hv hc ha
  have hi := interpolated h hz ht hc ENNReal.toReal_nonneg h₁ h₂
  have hn : average v z t ≠ ⊤ := (average_trivial h hz ht hv).trans_lt ENNReal.ofReal_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal hn, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (hi.trans (mul_le_mul_of_nonneg_left (common_rate h hz ht) (by positivity))).trans_eq
    (by ring)

theorem center_upper (h : Params a B) (ht : t ∈ short) (hv : SlabInput a B v)
    (hc : 0 < C) (ha : AverageEstimate C) :
    centerMass v a B t ≤ ENNReal.ofReal (64 * √C * √(√t)) := by
  unfold centerMass
  refine (setLIntegral_mono' (show MeasurableSet (centers a B) from measurableSet_Ioo)
    (fun _ hz ↦ weighted_average h hz ht hv hc ha)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq
    Restart.line_mass) _).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end DoubleExp.Slab
