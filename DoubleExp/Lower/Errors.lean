module

public import DoubleExp.Lower.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit absorption of the two radial Gaussian errors

The large parameter comparison uses d ≥ A^150 and q ≥ d. Neither a numerical evaluation
of a real logarithm nor a non-uniform asymptotic estimate is used.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open Real

def rate := K ^ 2 * log (exp 1 / σ)
def amplification (A G : ℝ) := G * exp (rate * q A)
def firstError (A C G : ℝ) :=
  ρ A ^ 3 * (G * amplitude A C ^ 2 * exp (-(radius A ^ 2) / 800))
def secondError (A C G : ℝ) := amplification A G * tailCost A C
def cost (C G : ℝ) := G * (2 * C) ^ 2 * (1 + K ^ 3 * unitVolume)

variable {A C G : ℝ}

theorem rate_eq : rate = K ^ 2 * (1 + 32 * log 2) := by
  rw [rate, log_div (exp_pos _).ne' σ_pos.ne', log_exp, σ, one_div, log_inv, log_pow]
  norm_num

theorem rate_pos : 0 < rate := by
  have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hk := K_pos
  rw [rate_eq]
  positivity

theorem margins : 100 < K ^ 2 / 800 ∧ rate + 10 < 1 / (16 * σ) := by
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [rate_eq]
  norm_num [K, σ]
  linarith

theorem cost_nonneg (hG : 0 < G) (C : ℝ) : 0 ≤ cost C G := by
  have hk := K_pos
  have hv := volume_nonneg
  unfold cost
  positivity

theorem amplitude_sq (A C : ℝ) : amplitude A C ^ 2 = (2 * C) ^ 2 * A ^ 30 := by
  rw [amplitude, mul_pow, ← pow_mul]

theorem first_decay (hA : 2 ≤ A) :
    exp (-(radius A ^ 2) / 800) ≤ exp (-10 * q A) := by
  rw [exp_le_exp, radius_sq hA]
  linarith only [mul_le_mul_of_nonneg_right margins.1.le (q_pos hA).le, q_pos hA]

theorem second_decay (hA : 2 ≤ A) :
    exp (rate * q A) * tailFactor A ≤ exp (-10 * q A) := by
  rw [tailFactor, ← exp_add, exp_le_exp,
    show q A / (16 * σ) = 1 / (16 * σ) * q A by ring]
  linarith only [mul_le_mul_of_nonneg_right margins.2.le (q_pos hA).le]

theorem errors_bound (hA : 2 ≤ A) (hG : 0 < G) (C : ℝ) :
    firstError A C G + secondError A C G ≤
      cost C G * A ^ 30 * distanceScale A ^ 3 * exp (-10 * q A) := by
  have ha : 0 < A := by linarith
  have hp := ρ_pos hA
  have hd := d_pos hA
  have hk := K_pos
  have hv := volume_nonneg
  have hr : ρ A ^ 3 ≤ distanceScale A ^ 3 := pow_le_pow_left₀ hp.le
    ((ρ_le hA).trans (by linarith [Restart.distance_large hA])) 3
  have h₁ := mul_le_mul hr (first_decay hA) (exp_pos _).le (by positivity)
  have he := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hG.le (sq_nonneg (amplitude A C)))
  have hm := mul_le_mul_of_nonneg_left (second_decay hA)
    (by positivity : 0 ≤ G * amplitude A C ^ 2 * ((K * distanceScale A) ^ 3 * unitVolume))
  unfold firstError secondError amplification tailCost cost
  rw [amplitude_sq] at he hm ⊢
  linarith only [he, hm]

theorem distance_exp (hA : 2 ≤ A) : distanceScale A ≤ exp (q A) :=
  (d_le_q hA).trans (by linarith [add_one_le_exp (q A)])

theorem prefactor_bound (hA : 2 ≤ A) (hc : 2 * cost C G ≤ A) :
    2 * cost C G * A ^ 150 * distanceScale A ^ 3 ≤ exp (9 * q A) := by
  have ha : 0 < A := by linarith
  have hd := distance_exp hA
  have he := hc.trans ((q_ge hA).trans (by linarith [add_one_le_exp (q A)] : q A ≤ exp (q A)))
  have ht := (pow_le_distance hA (by decide : 150 ≤ 150)).trans hd
  have hq := q_pos hA
  have hu := mul_le_mul he ht (by positivity) (exp_pos _).le
  have h₃ := pow_le_pow_left₀ (d_pos hA).le hd 3
  refine (mul_le_mul hu h₃ (pow_pos (d_pos hA) _).le (by positivity)).trans ?_
  rw [show exp (q A) ^ 3 = exp (q A) * exp (q A) * exp (q A) by ring,
    ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith

theorem seedCost_pos (hA : 2 ≤ A) : 0 < seedCost A := by
  have : 0 < A := by linarith
  unfold seedCost
  positivity

theorem absorb_errors (hA : 2 ≤ A) (hG : 0 < G) (hc : 2 * cost C G ≤ A) :
    firstError A C G + secondError A C G ≤ seedCost A / 2 := by
  have ha : 0 < A := by linarith
  refine (errors_bound hA hG C).trans ?_
  have he := mul_le_mul_of_nonneg_right (prefactor_bound hA hc) (exp_pos (-10 * q A)).le
  rw [← exp_add, show 9 * q A + -10 * q A = -q A by ring] at he
  rw [neg_mul] at he
  rw [seedCost]
  field_simp
  linarith only [he]

end DoubleExp.Lower
