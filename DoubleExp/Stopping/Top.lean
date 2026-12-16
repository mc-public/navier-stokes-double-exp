module

public import DoubleExp.Stopping.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The unit cylinder is an admissible top-face test for Lemma 2.1

This is a deduction from the exact local smallness statement, not yet a construction
of that estimate. In particular a bad point may be bad due to a derivative alone.
-/

public section
noncomputable section
namespace DoubleExp.Stopping

open MeasureTheory Real Set Metric
open scoped ENNReal

variable {A s : ℝ} {u : Velocity} {p : Pressure}

theorem unit_top (data : OneScale A u p) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space) :
    SmoothToTop u p x (-s) 1 := by
  have hi : topCylinder x (-s) 1 ⊆ full := by
    intro y hy
    exact ⟨mem_univ _, by linarith [hy.2.1, hs.2], by linarith [hy.2.2, hs.1]⟩
  obtain ⟨hu, hp, _⟩ := data.1 (-2) 0 (by norm_num) Subset.rfl
  exact ⟨hu.1.mono hi, hp.1.mono hi⟩

theorem unit_local (data : OneScale A u p) (hs : s ∈ Icc (0 : ℝ) 1) (x : Space) :
    LocalSolution u p x (-s) 1 := by
  let J := Ioo (-s - 1 ^ 2) (-s)
  have hj : J ⊆ Icc (-2) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have he := unit_subset (z := (x, s)) hs
  obtain ⟨hu, hp, hns⟩ := data.1 (-2) 0 (by norm_num) Subset.rfl
  refine ⟨hu.1.mono he, hp.1.mono he, fun y hy ↦ ?_⟩
  obtain ⟨hd, hm⟩ := hns y (he hy)
  refine ⟨hd, fun i ↦ ?_⟩
  have hi : UniqueDiffOn ℝ (Icc (-2 : ℝ) 0) := uniqueDiffOn_Icc (by norm_num)
  have ht := has_dt hi (smooth_component i hu.1) (he hy)
  have hdt : dt J (fun w ↦ u w i) y = dt (Icc (-2) 0) (fun w ↦ u w i) y :=
    (ht.mono hj).derivWithin (isOpen_Ioo.uniqueDiffOn y.2 hy.2)
  rw [hdt]
  exact hm i

theorem unit_lower (small : LocalSmallness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : ℝ} {u : Velocity} {p : Pressure}, OneScale A u p →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Space, Bad u s x →
        ENNReal.ofReal δ < localSize u p x (-s) 1 := by
  obtain ⟨ε, C, he, hc, h⟩ := small
  refine ⟨min ε (1 / C), by positivity, ?_⟩
  intro A u p data s hs x hx
  by_contra! hn
  have hsmall := hn.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht := (h u p x (-s) 1 zero_lt_one (unit_local data hs x) hsmall).2
    (unit_top data hs x) x (mem_ball_self (by norm_num))
  have hm := ht.trans (mul_le_mul_right
    (hn.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (ENNReal.ofReal C))
  rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne',
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hm
  exact not_le_of_gt hx hm

end DoubleExp.Stopping
