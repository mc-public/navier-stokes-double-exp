module

public import DoubleExp.Growth.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The strict gap below the critical coefficient

At A(t) = c Λ(t)^(1/Q₀) the inner exponent is exactly c^Q₀ Λ(t).
The elementary bound A³ log A ≤ A^Q₀ lets us absorb a linear polynomial in Λ
into the strictly positive margin (1-c^Q₀) Λ, without any implicit constants.
-/

public section
noncomputable section
namespace DoubleExp.Growth

open Set Real Filter
open scoped Topology

variable {T t c : ℝ}

theorem level_power (ht : 0 < T) (hs : t < T) (c : ℝ) :
    level T c t ^ Q₀ = c ^ Q₀ * logScale T t := by
  have hp := zero_lt_one.trans (one_lt_logScale ht hs)
  rw [level, mul_pow, exponent, one_div, rpow_inv_natCast_pow hp.le Q₀_pos.ne']

theorem strict_margin (hc : 0 < c) (hu : c < 1) : 0 < 1 - c ^ Q₀ :=
  sub_pos.mpr (pow_lt_one₀ hc.le hu Q₀_pos.ne')

theorem absorb_linear (hc : 0 < c) (hu : c < 1) : ∀ᶠ l : ℝ in atTop,
    (P₀ : ℝ) * l * exp (c ^ Q₀ * l) ≤ exp l / 4 := by
  have hp := Count.P_pos
  have ho := isLittleO_pow_exp_pos_mul_atTop 1 (strict_margin hc hu)
  have he := ho.bound (by positivity : (0 : ℝ) < 1 / (4 * (P₀ : ℝ)))
  filter_upwards [he, eventually_ge_atTop 0] with l h hl
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos (exp_pos _)] at h
  have hs : 4 * (P₀ : ℝ) * l ≤ exp ((1 - c ^ Q₀) * l) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    rwa [mul_comm l] at h
  have hm := mul_le_mul_of_nonneg_right hs (exp_pos (c ^ Q₀ * l)).le
  rw [← exp_add, show (1 - c ^ Q₀) * l + c ^ Q₀ * l = l by ring] at hm
  linarith only [hm]

theorem exponent_bound (ht : 0 < T) (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ t in 𝓝[<] T, (P₀ : ℝ) * level T c t ^ 3 * log (level T c t) *
      exp (level T c t ^ Q₀) ≤ H T t / 4 := by
  have he := (logScale_limit ht).eventually (absorb_linear hc hu)
  filter_upwards [he, (level_limit ht hc).eventually_ge_atTop 2, self_mem_nhdsWithin]
    with t h ha ht'
  have hl := zero_lt_one.trans (one_lt_logScale ht ht')
  have hm := (Count.exponent_large ha).2
  have h₁ : level T c t ^ 3 * log (level T c t) ≤ logScale T t := by
    refine hm.trans ?_
    rw [level_power ht ht']
    exact mul_le_of_le_one_left hl.le (pow_le_one₀ hc.le hu.le)
  rw [mul_assoc (P₀ : ℝ), level_power ht ht', ← H_exp ht ht']
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ Count.P_pos.le)
    (exp_pos _).le) h

theorem precise_margin (ht : 0 < T) (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ t in 𝓝[<] T, preciseBound (level T c t) ≤ 2 * √2 * exp (H T t / 4) := by
  filter_upwards [exponent_bound ht hc hu] with t h
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

theorem exp_square (ht : 0 < T) (hs : t < T) :
    exp (H T t / 4) ^ 2 = √(argument T t) := by
  apply (sq_eq_sq₀ (sq_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_sqrt (argument_pos ht hs).le, pow_two, pow_two, ← exp_add, ← exp_add,
    show H T t / 4 + H T t / 4 + (H T t / 4 + H T t / 4) = H T t by ring,
    H, exp_log (argument_pos ht hs)]

theorem exp_square_le (ht : 0 < T) (hs : t < T) :
    exp (H T t / 4) ^ 2 ≤ √(exp (exp 1)) + √T * (T - t) ^ (-(1 / 2) : ℝ) := by
  have hd := sub_pos.mpr hs
  have hr := div_pos ht hd
  rw [exp_square ht hs, rpow_neg hd.le, ← sqrt_eq_rpow, ← div_eq_mul_inv,
    ← sqrt_div ht.le, argument]
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity), add_sq, sq_sqrt (exp_pos _).le, sq_sqrt hr.le]
  linarith only [mul_nonneg (sqrt_nonneg (exp (exp 1))) (sqrt_nonneg (T / (T - t)))]

end DoubleExp.Growth
