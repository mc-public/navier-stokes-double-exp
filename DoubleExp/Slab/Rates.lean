module

public import DoubleExp.Slab.Absorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the growing phase with the three given weights

On each cutoff layer the comparison uses the earlier Gaussian moment. At zero it uses
the original initial datum. On the target time window it yields the required decay.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Real Set Conj.Cut

def target (a B : ℝ) := slab (32 * a) (right B / 2)
def early := Icc 0 (δ / 4)
def charge (a B K : ℝ) := exp 1000 * cost K 10 * exp (a * right B)
def moment (x : ℝ) := exp (2 * κ * x ^ 2)
def startCost := 1 / (4 * δ) + (1 + 2 * κ) ^ 2 / 4
def endCost (K : ℝ) := exp 1000 * (4 * K ^ 2 + 2 * κ)

variable {a B K S s x : ℝ} {p : SpaceTime}

theorem charge_nonneg (a B K : ℝ) : 0 ≤ charge a B K :=
  mul_nonneg (mul_nonneg (exp_pos _).le (cost_nonneg _ _)) (exp_pos _).le

theorem startCost_pos : 0 < startCost := by have := δ_pos; unfold startCost; positivity

theorem endCost_pos (K : ℝ) : 0 < endCost K := by have := κ_pos; unfold endCost; positivity

theorem target_sub (h : Params a B) : target a B ⊆ middle a B := by
  intro y hy
  exact ⟨by linarith [h.left, hy.1], hy.2⟩

theorem early_sub (hS : S ∈ latter) : early ⊆ span S :=
  Icc_subset_Icc le_rfl (by linarith [δ_pos, hS.1])

theorem multiplier_le (hS : S ∈ latter) (hs : s ∈ span S) : multiplier s ≤ exp 1000 := by
  apply exp_le_exp.mpr
  linarith [(span_sub hS hs).2]

theorem linear_upper (h : Params a B) (hS : S ∈ latter) (hs : s ∈ span S) :
    linearPart B S s ≤ right B / 2 := by
  have hd := δ_pos
  have h₁ := mul_le_mul_of_nonneg_left (show S - s ≤ δ by linarith [hs.1, hS.2]) h.beta_pos.le
  exact h₁.trans_eq (by rw [β]; field_simp)

theorem linear_lower (h : Params a B) (hS : S ∈ latter) (hs : s ∈ early) :
    right B / 8 ≤ linearPart B S s := by
  have hd := δ_pos
  have h₁ := mul_le_mul_of_nonneg_left (show δ / 4 ≤ S - s by linarith [hs.2, hS.1]) h.beta_pos.le
  exact le_trans (le_of_eq (by rw [β]; field_simp; ring)) h₁

theorem outer_phase (h : Params a B) (hS : S ∈ latter)
    (hp : p ∈ core a B ×ˢ span S) (hx : p.1 ∉ middle a B) :
    grow B S p ≤ a * right B + 2 * κ * p.1 0 ^ 2 := by
  have hu := mul_le_mul_of_nonneg_right (linear_upper h hS hp.2) (h.a_pos.trans hp.1.1).le
  have hb := h.b_pos
  rw [grow]
  by_cases hl : p.1 0 ≤ 2 * a
  · linarith only [hu, mul_le_mul_of_nonneg_left hl hb.le,
      mul_nonneg κ_pos.le (sq_nonneg (p.1 0))]
  · have hr : right B / 2 ≤ p.1 0 := le_of_not_gt fun he ↦ hx ⟨lt_of_not_ge hl, he⟩
    have hm := mul_le_mul_of_nonneg_right hr (h.a_pos.trans hp.1.1).le
    have hk := mul_le_mul_of_nonneg_right (by norm_num [κ] : 1 ≤ κ) (sq_nonneg (p.1 0))
    linarith only [hu, hm, hk, mul_pos h.a_pos hb]

theorem target_phase (h : Params a B) (hS : S ∈ latter) (hp : p ∈ target a B ×ˢ early) :
    2 * (a * right B) + right B * p.1 0 / 16 ≤ grow B S p := by
  have hx := (middle_sub h (target_sub h hp.1)).1
  have hl := mul_le_mul_of_nonneg_right (linear_lower h hS hp.2) (h.a_pos.trans hx).le
  rw [grow]
  linarith only [hl, mul_le_mul_of_nonneg_left hp.1.1.le h.b_pos.le,
    mul_nonneg κ_pos.le (sq_nonneg (p.1 0))]

theorem initial_phase (h : Params a B) (hS : S ∈ latter) {y : Space} (hy : y ∈ core a B) :
    grow B S (y, 0) ≤ B * y 0 / 2 := by
  have hx := (h.a_pos.trans hy.1).le
  have ht : (0 : ℝ) ∈ span S := left_mem_Icc.mpr (selected_pos hS).le
  have hu := mul_le_mul_of_nonneg_right (linear_upper h hS ht) hx
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy.2.le hx) κ_pos.le
  have he : (κ + 1) * right B ≤ B / 2 := by
    have := h.B_pos
    norm_num [κ, right, η]
    linarith
  change linearPart B S 0 * y 0 + κ * y 0 ^ 2 ≤ _
  linarith only [hu, hh, mul_le_mul_of_nonneg_right he hx, mul_nonneg h.b_pos.le hx]

theorem initial_absorb (h : Params a B) (hS : S ∈ latter) {y : Space} (hy : y ∈ core a B) :
    right B ^ 2 * exp (grow B S (y, 0)) ≤ exp (B * y 0) := by
  have hb : right B ≤ exp (B * y 0 / 4) := by
    have hd := mul_le_mul_of_nonneg_left (h.left.trans hy.1.le) h.B_pos.le
    linarith [h.b_le, h.B_pos, add_one_le_exp (B * y 0 / 4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.b_pos.le hb 2) (exp_pos _).le).trans ?_
  rw [pow_two, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [initial_phase h hS hy]

theorem initial_q (h : Params a B) (hS : S ∈ latter) {y : Space} (hy : y ∈ core a B) :
    -Conj.q (span S) (grow B S) (y, 0) ≤ startCost * right B ^ 2 := by
  have ht : (0 : ℝ) ∈ span S := left_mem_Icc.mpr (selected_pos hS).le
  have hp : (y, (0 : ℝ)) ∈ core a B ×ˢ span S := ⟨hy, ht⟩
  have hs : slope B S (y, 0) ≤ (1 + 2 * κ) * right B := by
    change linearPart B S 0 + 2 * κ * y 0 ≤ _
    linarith only [linear_upper h hS ht, h.b_pos,
      mul_le_mul_of_nonneg_left hy.2.le κ_pos.le]
  have hd := pow_le_pow_left₀ (by linarith [h.slope_two hp] : 0 ≤ slope B S (y, 0)) hs 2
  have hl := mul_le_mul_of_nonneg_left hy.2.le h.beta_pos.le
  have he : β B * right B = 2 * (1 / (4 * δ)) * right B ^ 2 := by rw [β]; ring
  rw [he] at hl
  rw [grow_q B hS (show (y, (0 : ℝ)) ∈ strip (span S) from ⟨mem_univ _, ht⟩), startCost]
  dsimp only
  linarith only [hd, hl]

theorem final_phase (B S : ℝ) (y : Space) : grow B S (y, S) = κ * y 0 ^ 2 := by
  simp [grow, linearPart]

theorem final_slope (B S : ℝ) (y : Space) : slope B S (y, S) = 2 * κ * y 0 := by
  simp [slope, linearPart]

theorem final_exponential (B S : ℝ) (y : Space) :
    exp (grow B S (y, S)) ≤ moment (y 0) ∧
    slope B S (y, S) ^ 2 * exp (grow B S (y, S)) ≤ 4 * κ * moment (y 0) := by
  have hn := mul_nonneg κ_pos.le (sq_nonneg (y 0))
  rw [final_phase, final_slope, moment, show 2 * κ * y 0 ^ 2 = κ * y 0 ^ 2 + κ * y 0 ^ 2 by ring]
  refine ⟨exp_le_exp.mpr (by linarith), ?_⟩
  rw [exp_add, ← mul_assoc]
  have he : κ * y 0 ^ 2 ≤ exp (κ * y 0 ^ 2) := by linarith [add_one_le_exp (κ * y 0 ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left he κ_pos.le]

end DoubleExp.Slab
