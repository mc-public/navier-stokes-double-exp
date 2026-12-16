module

public import DoubleExp.Restart.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial reserves and the uniform smallness needed to restart

Use a single dyadic ceiling. Huge exponents are compared as natural numbers rather than
by expanding the powers, and the large-A threshold does not depend on the node index.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Real

def dyadic (A : ℝ) : ℕ := ⌈log A / log 2⌉₊

theorem dyadic_bounds {A : ℝ} (hA : 2 ≤ A) :
    A ≤ (2 : ℝ) ^ dyadic A ∧ (2 : ℝ) ^ dyadic A ≤ A ^ 2 := by
  have ha : 0 < A := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog : log 2 ≤ log A := (log_le_log_iff (by norm_num) ha).mpr hA
  have hx : 0 ≤ log A / log 2 := div_nonneg (hl.le.trans hlog) hl.le
  have hub := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le hl.le
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at hub
  unfold dyadic
  constructor
  · apply (log_le_log_iff ha (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow, Nat.cast_ofNat]
    linarith only [hub, hlog]

private theorem dyadic_block {A : ℝ} (hA : 2 ≤ A) {m k : ℕ} (hm : m ≤ dyadic A * k) :
    (2 : ℝ) ^ m ≤ A ^ (2 * k) := by
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm).trans ?_
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (dyadic_bounds hA).2 k

theorem lower_reserve {A : ℝ} (hA : 2 ≤ A) {j : ℕ} (hj : j ≤ maxSteps A) :
    lower j ≤ A ^ D₀ := by
  have ha : 1 ≤ A := by linarith
  have h₁ : (10 : ℝ) ≤ A ^ 4 :=
    le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_left₀ (by norm_num) hA 4)
  have hn : 6 * j ≤ dyadic A * (36 * 2 ^ 43) := by
    change j ≤ 6 * 2 ^ 43 * dyadic A at hj
    omega
  refine (mul_le_mul h₁ (dyadic_block hA hn) (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ ha (show 4 + 2 * (36 * 2 ^ 43) ≤ D₀ by decide)

theorem upper_denom_reserve {A : ℝ} (hA : 2 ≤ A) {j : ℕ} (hj : j ≤ maxSteps A) :
    (2 : ℝ) ^ (1 + 39 * j) ≤ A ^ D₀ := by
  have ha : 1 ≤ A := by linarith
  have hn : 39 * j ≤ dyadic A * (234 * 2 ^ 43) := by
    change j ≤ 6 * 2 ^ 43 * dyadic A at hj
    omega
  rw [pow_add, pow_one]
  have h₁ : (2 : ℝ) ≤ A ^ 1 := by simpa using hA
  refine (mul_le_mul h₁ (dyadic_block hA hn) (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ ha (show 1 + 2 * (234 * 2 ^ 43) ≤ D₀ by decide)

theorem upper_reserve {A : ℝ} (hA : 2 ≤ A) {j : ℕ} (hj : j ≤ maxSteps A) :
    A ^ 25 * distanceScale A ≤ upper (slabWidth A) j := by
  have ha : 0 < A := by linarith
  unfold upper slabWidth distanceScale
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (upper_denom_reserve hA hj) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, show 25 + (D₀ + 150) + D₀ = F₀ by decide]

/-- The numerical condition used when applying the finite-slab theorem after rescaling. -/
theorem slab_room {A : ℝ} (hA : 2 ≤ A) {j : ℕ} (hj : j ≤ maxSteps A) :
    400 * lower j ≤ η * upper (slabWidth A) j := by
  have ha : 0 < A := by linarith
  have hbig : (400 : ℝ) ≤ η * A ^ 175 := by
    have hpow := pow_le_pow_left₀ (by norm_num) hA 175
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow eta_pos.le)
    norm_num [η]
  refine le_trans (mul_le_mul hbig (lower_reserve hA hj) (lower_pos j).le
    (mul_nonneg eta_pos.le (pow_pos ha _).le)) ?_
  rw [mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ eta_pos.le
  refine le_trans ?_ (upper_reserve hA hj)
  unfold distanceScale
  rw [← pow_add, show 175 + D₀ = 25 + (D₀ + 150) by decide]

/-- Explicit, index-independent threshold for the strict averaging inequality.
Only `P.S - t ≤ 1` is needed in addition to the positive time gap. -/
theorem cost_small {P : Stop} {A C t : ℝ} {j : ℕ} (hA : 2 ≤ A)
    (hC : 8 * C / δ ≤ η * A) (hj : j ≤ maxSteps A) (ht : t < P.S) (hr : P.S - t ≤ 1) :
    stepCost P A C j t < δ * (P.S - t) / 8 := by
  have ha : 1 ≤ A := by linarith
  have hU : A ≤ upper (slabWidth A) j := by
    have h₁ : A ≤ A ^ 25 := le_self_pow₀ ha (by decide)
    have h₂ : 1 ≤ distanceScale A := one_le_pow₀ ha
    exact (h₁.trans (le_mul_of_one_le_right (by positivity) h₂)).trans (upper_reserve hA hj)
  have hl : 1 ≤ lower j := by
    have hpow : (1 : ℝ) ≤ 2 ^ (6 * j) := one_le_pow₀ (by norm_num)
    unfold lower
    linarith
  let r := P.S - t
  let X := η * lower j * upper (slabWidth A) j / r
  have hr0 : 0 < r := sub_pos.mpr ht
  have hx : η * A ≤ X := by
    apply (le_div_iff₀ hr0).mpr
    refine (mul_le_of_le_one_right (mul_nonneg eta_pos.le (by linarith : 0 ≤ A)) hr).trans ?_
    exact mul_le_mul (le_mul_of_one_le_right eta_pos.le hl) hU (by linarith)
      (mul_nonneg eta_pos.le (lower_pos j).le)
  have hex : 8 * C / δ < exp X :=
    lt_of_le_of_lt (hC.trans hx) (lt_of_lt_of_le (lt_add_one X) (add_one_le_exp X))
  have hc := (div_lt_iff₀ delta_pos).mp hex
  unfold stepCost
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos X)).mpr
  change C * r < δ * r / 8 * exp X
  linarith only [mul_lt_mul_of_pos_right hc hr0]

end DoubleExp.Restart
