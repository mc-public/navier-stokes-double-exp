module

public import DoubleExp.Count.Slabs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Count precisely the scales from 2/M through √(T/2)

The floor is taken only after checking that the logarithmic ratio is nonnegative.
The admissibility test uses weak inequalities, so equality at the last scale is allowed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Count

open Real MeasureTheory Set
open scoped ENNReal

def ratio (M T : ℝ) := M * √T / (2 * √2)
def units (A M T : ℝ) := log (ratio M T) / ((P₀ : ℝ) * log A)
def number (A M T : ℝ) := ⌊units A M T⌋₊ + 1

def AtScales (A M T c : ℝ) (f : Space → Space) : Prop :=
  ∀ r : ℝ, 0 < r → 2 ≤ r * M → 2 * r ^ 2 ≤ T →
    ENNReal.ofReal (mass A) ≤ ∫⁻ y in layer c A r, cube f y

variable {A M T c : ℝ} {f : Space → Space} {j : ℕ}

theorem P_pos : 0 < (P₀ : ℝ) := Nat.cast_pos.mpr (by decide)

theorem gap_pos (ha : 2 ≤ A) : 0 < (P₀ : ℝ) * log A :=
  mul_pos P_pos (log_pos (by linarith))

theorem ratio_one (h : 2 * √2 ≤ M * √T) : 1 ≤ ratio M T :=
  (one_le_div (by positivity : 0 < 2 * √2)).mpr h

theorem units_nonneg (ha : 2 ≤ A) (h : 2 * √2 ≤ M * √T) : 0 ≤ units A M T :=
  div_nonneg (log_nonneg (ratio_one h)) (gap_pos ha).le

theorem ratio_power (ha : 2 ≤ A) (h : 2 * √2 ≤ M * √T) (hj : j < number A M T) :
    (A ^ P₀) ^ j ≤ ratio M T := by
  have hp : 0 < A := by linarith
  have hq : 0 < ratio M T := zero_lt_one.trans_le (ratio_one h)
  have hn : (j : ℝ) ≤ units A M T :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le (units_nonneg ha h))
  rw [← log_le_log_iff (by positivity) hq, log_pow, log_pow]
  exact (le_div_iff₀ (gap_pos ha)).mp hn

theorem scale_valid (ha : 2 ≤ A) (ht : 0 < T) (hm : 0 < M) (h : 2 * √2 ≤ M * √T)
    (hj : j < number A M T) :
    let r := step A (2 / M) j
    0 < r ∧ 2 ≤ r * M ∧ 2 * r ^ 2 ≤ T := by
  have hp : 0 < A := by linarith
  have hl : 1 ≤ (A ^ P₀) ^ j := one_le_pow₀ (one_le_pow₀ (by linarith))
  have hr : 0 < step A (2 / M) j := by unfold step; positivity
  have he : step A (2 / M) j ≤ √(T / 2) := by
    refine (mul_le_mul_of_nonneg_left (ratio_power ha h hj)
      (by positivity : 0 ≤ 2 / M)).trans_eq ?_
    rw [ratio, sqrt_div ht.le]
    field_simp
  refine ⟨hr, ?_, ?_⟩
  · rw [step, mul_right_comm, div_mul_cancel₀ _ hm.ne']
    exact le_mul_of_one_le_right zero_le_two hl
  · have hh := pow_le_pow_left₀ hr.le he 2
    rw [sq_sqrt (by positivity)] at hh
    linarith only [hh]

theorem exact_count (ha : 2 ≤ A) (ht : 0 < T) (hm : 0 < M) (h : 2 * √2 ≤ M * √T)
    (hf : AEStronglyMeasurable f volume) (hb : eLpNorm f 3 volume ≤ ENNReal.ofReal A)
    (hs : AtScales A M T c f) : (number A M T : ℝ) * mass A ≤ A ^ 3 := by
  apply count_bound (c := c) ha (by positivity : 0 ≤ 2 / M) hf hb
  intro i hi
  obtain ⟨h₁, h₂, h₃⟩ := scale_valid ha ht hm h hi
  exact hs _ h₁ h₂ h₃

theorem units_bound (h : (number A M T : ℝ) * mass A ≤ A ^ 3) :
    units A M T ≤ A ^ 3 * exp (A ^ Q₀) := by
  have he : units A M T ≤ (number A M T : ℝ) := by
    simpa [number] using (Nat.lt_floor_add_one (units A M T)).le
  rw [mass, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
  exact he.trans h

theorem precise_min (ha : 2 ≤ A) : 2 * √2 ≤ preciseBound A := by
  have hp := P_pos
  have hlog := log_pos (by linarith : 1 < A)
  have hA : 0 < A := by linarith
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))

theorem pointwise (ha : 2 ≤ A) (ht : 0 < T) (hf : AEStronglyMeasurable f volume)
    (hb : eLpNorm f 3 volume ≤ ENNReal.ofReal A) (hs : AtScales A M T c f) :
    M * √T ≤ preciseBound A := by
  by_cases h : M * √T ≤ 2 * √2
  · exact h.trans (precise_min ha)
  have hl := lt_of_not_ge h
  have hm : 0 < M := pos_of_mul_pos_left ((by positivity : 0 < 2 * √2).trans hl) (sqrt_nonneg _)
  have hn := units_bound (exact_count ha ht hm hl.le hf hb hs)
  have hr := (div_le_iff₀ (gap_pos ha)).mp hn
  have he : ratio M T ≤ exp ((P₀ : ℝ) * A ^ 3 * log A * exp (A ^ Q₀)) := by
    apply (log_le_iff_le_exp (zero_lt_one.trans_le (ratio_one hl.le))).mp
    exact hr.trans_eq (by ring)
  rw [ratio, div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (mul_comm _ _)

end DoubleExp.Count
