module

public import DoubleExp.Mass.Powers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The finite one-sided stopping rule of Lemma 3.1

The second coordinate of a point in the finite set is reverse time. No monotonicity
is imposed on these times. Only the first spatial coordinate increases at each step.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Stopping

open Real Set

def limit (A C : ℝ) := ⌈C * A ^ 3⌉₊
def separated (z w : SpaceTime) : Prop := 4 ≤ |z.1 0 - w.1 0|

structure Family (u : Velocity) (F : Finset SpaceTime) : Prop where
  valid : ∀ z ∈ F, z.2 ∈ Icc (0 : ℝ) 1 ∧ Bad u z.2 z.1
  apart : (F : Set SpaceTime).Pairwise separated

def Packing (u : Velocity) (N : ℕ) := ∀ F : Finset SpaceTime, Family u F → F.card ≤ N

structure Stage (A : ℝ) (u : Velocity) (k : ℕ) (F : Finset SpaceTime) (z : SpaceTime)
    : Prop extends Family u F where
  size : F.card = k + 1
  last : z ∈ F
  latest : ∀ w ∈ F, w.1 0 ≤ z.1 0
  clock : z.2 ≤ k * h₀ A
  budget : z.1 0 ∈ Icc 0 (k * (4 + slabWidth A))

variable {A C : ℝ} {u : Velocity} {p : Pressure} {k : ℕ}
  {F : Finset SpaceTime} {z w : SpaceTime}

theorem initial_bad (data : OneScale A u p) : Bad u 0 0 := by
  rw [Bad, neg_zero, scaledSize]
  have hh : 1 < ‖u (0, 0)‖ := one_lt_two.trans_le data.2.2
  simp only [one_pow, one_mul]
  linarith only [hh, gradNorm_nonneg u (0, 0), norm_nonneg (curl u (0, 0)),
    gradNorm_nonneg (curl u) (0, 0)]

theorem first (data : OneScale A u p) : Stage A u 0 {(0, 0)} (0, 0) := by
  refine ⟨⟨?_, ?_⟩, by simp, by simp, ?_, by simp, by simp⟩
  · intro z hz
    rw [Finset.mem_singleton] at hz
    subst z
    exact ⟨⟨le_rfl, zero_le_one⟩, initial_bad data⟩
  · simp
  · simp

theorem room (ha : 4 ≤ A) (hc : 0 < C) (hu : C ≤ A) (hk : k ≤ limit A C) :
    ((k : ℝ) + 1) * h₀ A ≤ 1 := by
  have hh := Mass.count_bound ha hc hu
  have hle : (k : ℝ) ≤ (⌈C * A ^ 3⌉₊ : ℝ) := Nat.cast_le.mpr hk
  have hp : 0 < A := by linarith
  rw [h₀, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith only [hle, hh, Nat.cast_nonneg (α := ℝ) k]

theorem Stage.advance (h : Stage A u k F z)
    (ht : w.2 ∈ Icc 0 (((k : ℝ) + 1) * h₀ A)) (hs : ((k : ℝ) + 1) * h₀ A ≤ 1)
    (hx : w.1 0 - z.1 0 ∈ Icc 4 (4 + slabWidth A)) (hb : Bad u w.2 w.1) :
    ∃ G : Finset SpaceTime, Stage A u (k + 1) G w := by
  classical
  have hw : w ∉ F := fun hw ↦ by linarith [h.latest w hw, hx.1]
  refine ⟨insert w F, ⟨?_, ?_⟩, ?_, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hmem
    · exact ⟨⟨ht.1, ht.2.trans hs⟩, hb⟩
    · exact h.valid _ hmem
  · rw [Finset.coe_insert, pairwise_insert_of_notMem (show w ∉ (F : Set SpaceTime) from hw)]
    refine ⟨h.apart, fun y hy ↦ ?_⟩
    have he : 4 ≤ w.1 0 - y.1 0 := by linarith [h.latest y hy, hx.1]
    rw [separated, separated, abs_sub_comm (y.1 0)]
    exact ⟨he.trans (le_abs_self _), he.trans (le_abs_self _)⟩
  · rw [Finset.card_insert_of_notMem hw, h.size]
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hmem
    · exact le_rfl
    · exact (h.latest y hmem).trans (by linarith [hx.1])
  · simpa only [Nat.cast_add, Nat.cast_one] using ht.2
  · rw [Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [h.budget.1, h.budget.2, hx.1, hx.2]

theorem choose_stop (ha : 4 ≤ A) (hc : 0 < C) (hu : C ≤ A) (data : OneScale A u p)
    (pack : Packing u (limit A C)) : ∃ P : Stop, P.Valid A u ∧ P.Placed A C := by
  by_contra hn
  have hp : 0 < A := by linarith
  have hL : 0 ≤ 4 + slabWidth A := by unfold slabWidth; positivity
  have chain (j : ℕ) (hj : j ≤ limit A C) : ∃ F z, Stage A u j F z := by
    induction j with
    | zero => exact ⟨_, _, first data⟩
    | succ k ih =>
      have hk := (Nat.le_succ k).trans hj
      obtain ⟨F, z, h⟩ := ih hk
      let P : Stop := ⟨z.2, z.1, ((k : ℝ) + 1) * h₀ A⟩
      have ht := room ha hc hu hk
      have he : P.Placed A C := ⟨h.budget.1, h.budget.2.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hL)⟩
      have hbad := h.valid z h.last
      have hnot : ¬ P.Clear A u := by
        intro hclear
        have hm : z.2 ≤ ((k : ℝ) + 1) * h₀ A - h₀ A := by linarith only [h.clock]
        exact hn ⟨P, ⟨hbad.1.1, hm, ht, hbad.2, hclear⟩, he⟩
      unfold Stop.Clear at hnot
      push Not at hnot
      obtain ⟨s, hs, x, hx, hb⟩ := hnot
      obtain ⟨G, hg⟩ := h.advance (w := (x, s)) hs ht hx hb
      exact ⟨G, _, hg⟩
  obtain ⟨F, z, hz⟩ := chain (limit A C) le_rfl
  have hsize := pack F hz.toFamily
  rw [hz.size] at hsize
  exact Nat.not_succ_le_self _ hsize

end DoubleExp.Stopping
