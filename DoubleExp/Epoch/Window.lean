module

public import DoubleExp.Epoch.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One good time interval for all spatial centers

We pack disjoint open windows within [-1/4,-1/8]. A common endpoint is then
chosen using only the integral of a scalar function, before any center is fixed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.GoodTime

open Set MeasureTheory
open scoped ENNReal

def slots (r : ℝ) := ⌊1 / (16 * r ^ 2)⌋₊ + 1
def finish (r : ℝ) (i : ℕ) := -1 / 4 + ((i : ℝ) + 1) * r ^ 2
def window (r : ℝ) (i : ℕ) := Ioo (finish r i - r ^ 2) (finish r i)

variable {r M : ℝ} {i j : ℕ}

theorem slots_bounds (hr : 0 < r) (hs : r ≤ 1 / 4) :
    1 / 16 < (slots r : ℝ) * r ^ 2 ∧ (slots r : ℝ) * r ^ 2 ≤ 1 / 8 := by
  have hp : 0 < 16 * r ^ 2 := by positivity
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (1 / (16 * r ^ 2)))
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ 1 / (16 * r ^ 2)))
  have hsq := pow_le_pow_left₀ hr.le hs 2
  simp only [slots, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [hl, hu, hsq]

theorem window_edges (hr : 0 < r) (hs : r ≤ 1 / 4) (hi : i < slots r) :
    -1 / 4 ≤ finish r i - r ^ 2 ∧ finish r i ≤ -1 / 8 := by
  have ht : (i : ℝ) + 1 ≤ slots r := by exact_mod_cast Nat.succ_le_of_lt hi
  unfold finish
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg r)]
  · linarith only [(slots_bounds hr hs).2, mul_le_mul_of_nonneg_right ht (sq_nonneg r)]

theorem disjoint_of_lt (r : ℝ) (hi : i < j) : Disjoint (window r i) (window r j) := by
  have ht : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : finish r i ≤ finish r j - r ^ 2 := by
    unfold finish
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg r)]
  exact (hx.2.trans_le he).not_ge hy.1.le

theorem disjoint_windows (r : ℝ) : PairwiseDisjoint (↑(Finset.range (slots r))) (window r) := by
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with hi | hi
  · exact disjoint_of_lt r hi
  · exact (disjoint_of_lt r hi).symm

theorem windows_fit (hr : 0 < r) (hs : r ≤ 1 / 4) :
    (⋃ i ∈ Finset.range (slots r), window r i) ⊆ Icc (-2 : ℝ) 0 := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hi, h⟩ := mem_iUnion.mp hi
  obtain ⟨hl, hu⟩ := window_edges hr hs (Finset.mem_range.mp hi)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem select_window (hr : 0 < r) (hs : r ≤ 1 / 4) (hm : 0 < M) {F : ℝ → ℝ≥0∞}
    (he : (∫⁻ t in Icc (-2 : ℝ) 0, F t) ≤ ENNReal.ofReal M) :
    ∃ b : ℝ, -1 / 4 ≤ b - r ^ 2 ∧ b ≤ -1 / 8 ∧
      (∫⁻ t in Ioo (b - r ^ 2) b, F t) ≤ ENNReal.ofReal (16 * M * r ^ 2) := by
  by_contra hn
  have ht (i : ℕ) (hi : i ∈ Finset.range (slots r)) :
      ENNReal.ofReal (16 * M * r ^ 2) ≤ ∫⁻ t in window r i, F t := by
    obtain ⟨hl, hu⟩ := window_edges hr hs (Finset.mem_range.mp hi)
    exact (lt_of_not_ge fun h ↦ hn ⟨finish r i, hl, hu, h⟩).le
  have ha := (lintegral_mono_set (f := F) (windows_fit hr hs)).trans he
  rw [lintegral_biUnion_finset (disjoint_windows r) (fun _ _ ↦ measurableSet_Ioo)] at ha
  have hb := (Finset.sum_le_sum ht).trans ha
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff hm.le] at hb
  linarith only [hb, mul_lt_mul_of_pos_right (slots_bounds hr hs).1 hm]

end DoubleExp.GoodTime
