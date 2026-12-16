module

public import DoubleExp.Restart.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reaching the target time and charging the entire intervening interval

The proof uses induction on a bound for the number of nodes. Once the target has been
reached, the witness is retained, so there is never a request for a step past the target.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Real MeasureTheory Set
open scoped ENNReal

def contraction : ℝ := 1 - δ / 8

theorem contraction_pos : 0 < contraction := by norm_num [contraction, δ]

/-- A block of 2^43 steps at least halves the remaining time. -/
theorem contraction_block : contraction ^ (2 ^ 43 : ℕ) ≤ 1 / 2 := by
  have h : contraction ≤ exp (-(δ / 8)) := by
    unfold contraction
    linarith only [add_one_le_exp (-(δ / 8))]
  refine (pow_le_pow_left₀ contraction_pos.le h _).trans ?_
  rw [← exp_nat_mul, show ((↑(2 ^ 43 : ℕ) : ℝ) * -(δ / 8)) = -1 by norm_num [δ],
    exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])

theorem contraction_budget {A : ℝ} (hA : 2 ≤ A) :
    contraction ^ maxSteps A ≤ h₀ A / 2 := by
  have ha : 0 < A := by linarith
  have hcount : maxSteps A = 2 ^ 43 * (dyadic A * 6) := by
    change 6 * 2 ^ 43 * dyadic A = _
    ring
  rw [hcount, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg contraction_pos.le _) contraction_block _).trans ?_
  rw [div_pow, one_pow, pow_mul, h₀, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    A ^ 5 * 2 ≤ A ^ 5 * A := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = A ^ 6 := (pow_succ A 5).symm
    _ ≤ _ := pow_le_pow_left₀ ha.le (dyadic_bounds hA).1 6

theorem time_margin {P : Stop} {A : ℝ} {u : Velocity} (hA : 2 ≤ A) (hP : P.Valid A u) :
    0 < targetTime P A ∧ targetTime P A < P.S ∧
      contraction ^ maxSteps A * P.S ≤ P.S - targetTime P A := by
  have ha : 0 < A := by linarith
  have hh : 0 < h₀ A := by unfold h₀; positivity
  obtain ⟨hs, hgap, hS, _⟩ := hP
  have hc := mul_le_of_le_one_right (pow_nonneg contraction_pos.le (maxSteps A)) hS
  unfold targetTime
  exact ⟨by linarith, by linarith, hc.trans ((contraction_budget hA).trans (by linarith))⟩

/-- These are exactly the nodes where (5.11) is required. -/
def Active (P : Stop) (u : Velocity) (A : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  j < maxSteps A ∧ 0 ≤ t ∧ t < targetTime P A ∧ nodeMass P u A j t ≤ 1

theorem Active.gap {P : Stop} {A t : ℝ} {u : Velocity} {j : ℕ}
    (h : Active P u A j t) (hP : P.Valid A u) :
    h₀ A / 2 ≤ P.S - t ∧ P.S - t ≤ 1 := by
  obtain ⟨_, ht, ht', _⟩ := h
  unfold targetTime at ht'
  exact ⟨by linarith [hP.2.1], by linarith [hP.2.2.1]⟩

theorem extend_charge (f : ℝ → ℝ≥0∞) {P : Stop} {t s : ℝ} (hs : Icc t s ⊆ window P t) :
    (∫⁻ x in Icc 0 s, f x) ≤ (∫⁻ x in Icc 0 t, f x) + ∫⁻ x in window P t, f x := by
  refine le_trans (lintegral_mono_set ?_) (lintegral_union_le f (Icc 0 t) (window P t))
  intro x hx
  rcases le_total x t with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr (hs ⟨h, hx.2⟩)

/-- Continuous-time covering. The integrand may be any nonnegative charge whose integral
on a full output window is bounded by B; the application uses target-ball enstrophy. -/
theorem cover {P : Stop} {A C : ℝ} {u : Velocity} (hA : 2 ≤ A) (hP : P.Valid A u)
    (hC : 8 * C / δ ≤ η * A) (hzero : terminalMass P u A ≤ 1)
    (f : ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (steps : ∀ j t, Active P u A j t → StepEstimate P u A C j t ∧
      (∫⁻ s in window P t, f s) ≤ B) :
    (∫⁻ s in Icc 0 (targetTime P A), f s) ≤ (maxSteps A : ℝ≥0∞) * B := by
  obtain ⟨hT, hTS, hbudget⟩ := time_margin hA hP
  have aux (n : ℕ) (hn : n ≤ maxSteps A) :
      ∃ t : ℝ, 0 ≤ t ∧ t < P.S ∧ (∫⁻ s in Icc 0 t, f s) ≤ (n : ℝ≥0∞) * B ∧
        (targetTime P A ≤ t ∨ (P.S - t ≤ contraction ^ n * P.S ∧ nodeMass P u A n t ≤ 1)) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, hT.trans hTS, ?_, Or.inr ⟨by simp, ?_⟩⟩
      · rw [setLIntegral_measure_zero _ _ (by simp)]
        exact zero_le
      · rwa [nodeMass_zero]
    | succ n ih =>
      obtain ⟨t, ht, htS, hold, hnode⟩ := ih (Nat.le_of_succ_le hn)
      rw [Nat.cast_succ, add_mul, one_mul]
      by_cases hdone : targetTime P A ≤ t
      · exact ⟨t, ht, htS, hold.trans (le_add_right le_rfl), Or.inl hdone⟩
      obtain ⟨hgap, hmass⟩ := hnode.resolve_left hdone
      have hact : Active P u A n t := ⟨hn, ht, lt_of_not_ge hdone, hmass⟩
      obtain ⟨hest, hcharge⟩ := steps n t hact
      have hsmall := cost_small hA hC (Nat.le_of_succ_le hn) htS (hact.gap hP).2
      obtain ⟨s, hs, hts, hsS, hsub, hnext⟩ :=
        choose_next (by linarith : 0 < A) htS hest hsmall
      refine ⟨s, ht.trans hts.le, hsS, (extend_charge f hsub).trans (add_le_add hold hcharge),
        Or.inr ⟨?_, hnext⟩⟩
      rw [pow_succ', mul_assoc]
      exact (time_bounds hs).2.trans (mul_le_mul_of_nonneg_left hgap contraction_pos.le)
  obtain ⟨t, _, _, hcost, hnode⟩ := aux (maxSteps A) le_rfl
  have hend : targetTime P A ≤ t := by
    rcases hnode with h | ⟨h, _⟩
    · exact h
    · linarith only [h, hbudget]
  exact (lintegral_mono_set (Icc_subset_Icc le_rfl hend)).trans hcost

end DoubleExp.Restart
