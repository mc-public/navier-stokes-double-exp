module

public import DoubleExp.Slab.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The endpoint and layer bounds before spatial integration -/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Real Set Conj Conj.Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a B S K : ℝ} {v : SpaceTime → E} {p : SpaceTime} {y : Space}

def mass (v : SpaceTime → E) (p : SpaceTime) := moment (p.1 0) * energy v p

def paid (a B S K : ℝ) (v : SpaceTime → E) (p : SpaceTime) :=
  bulk B S (field a B v) p + charge a B K * mass v p

def face (a B S : ℝ) (v : SpaceTime → E) (p : SpaceTime) :=
  multiplier p.2 * Mode.first.density (span S) (grow B S) (field a B v) p

theorem mass_nonneg (v : SpaceTime → E) (p : SpaceTime) : 0 ≤ mass v p :=
  mul_nonneg (exp_pos _).le (energy_nonneg _ _)

theorem paid_ge (a B S K : ℝ) (v : SpaceTime → E) (p : SpaceTime) :
    bulk B S (field a B v) p ≤ paid a B S K v p :=
  le_add_of_nonneg_right (mul_nonneg (charge_nonneg _ _ _) (mass_nonneg _ _))

theorem Step.outer_bound (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S)
    (hx : p.1 ∉ middle a B) :
    -(charge a B K * mass v p) ≤ bulk B S (field a B v) p := by
  have he := h.bulk_lower hp
  have ht : ‖backwardHeat (span S) (field a B v) p‖ ^ 2 ≤ cost K 10 * energy v p :=
    (le_add_of_nonneg_left (energy_nonneg _ _)).trans (h.field_energy hp)
  have hg : exp (grow B S p) ≤ exp (a * right B) * moment (p.1 0) := by
    rw [moment, ← exp_add, exp_le_exp]
    exact outer_phase h.params h.latter hp hx
  have hu := mul_le_mul (multiplier_le h.latter hp.2) hg (exp_pos _).le (exp_pos _).le
  have hc := mul_le_mul hu ht (sq_nonneg _) (by unfold moment; positivity)
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ multiplier p.2 from (exp_pos _).le)
    (exp_pos (grow B S p)).le) (energy_nonneg (field a B v) p)
  have hm := mul_nonneg (charge_nonneg a B K) (mass_nonneg v p)
  refine le_trans ?_ he
  unfold charge mass at hm ⊢
  linarith only [hc, hn, hm]

theorem Step.paid_nonneg (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S) :
    0 ≤ paid a B S K v p := by
  by_cases hi : p.1 ∈ middle a B
  · exact ((mul_nonneg (exp_pos _).le (energy_nonneg v p)).trans
      (h.inner_bound (p := p) ⟨hi, hp.2⟩)).trans (paid_ge _ _ _ _ _ _)
  · exact neg_le_iff_add_nonneg.mp (h.outer_bound hp hi)

theorem Step.target_bound (h : Step a B S K v) (hp : p ∈ target a B ×ˢ early) :
    exp (2 * (a * right B)) * (exp (right B * p.1 0 / 16) * energy v p) ≤ paid a B S K v p := by
  rw [← mul_assoc, ← exp_add]
  have hx : p ∈ middle a B ×ˢ span S := ⟨target_sub h.params hp.1, early_sub h.latter hp.2⟩
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (target_phase h.params h.latter hp))
    (energy_nonneg _ _)).trans ((h.inner_bound hx).trans (paid_ge _ _ _ _ _ _))

theorem Step.initial_point (h : Step a B S K v) (hy : y ∈ core a B) :
    -face a B S v (y, 0) ≤ startCost * (exp (B * y 0) * ‖v (y, 0)‖ ^ 2) := by
  let p : SpaceTime := (y, 0)
  have hn := h.weight_sq p
  have hq := initial_q h.params h.latter hy
  have ha := initial_absorb h.params h.latter hy
  have hc := startCost_pos
  have h₁ := mul_le_mul hq hn (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha
    (sq_nonneg ‖v (y, 0)‖)) hc.le
  have hm : multiplier 0 = 1 := by simp [multiplier]
  change -(multiplier 0 * (gradSq (weighted a B S v) p +
    q (span S) (grow B S) p * ‖weighted a B S v p‖ ^ 2)) ≤ _
  rw [hm, one_mul]
  dsimp only [p] at h₁ ⊢
  linarith only [h₁, h₂, gradSq_nonneg (weighted a B S v) (y, 0)]

theorem Step.final_gradient (h : Step a B S K v) (hy : y ∈ core a B) :
    gradSq (weighted a B S v) (y, S) ≤ (4 * K ^ 2 + 2 * κ) * mass v (y, S) := by
  have hs : S ∈ span S := right_mem_Icc.mpr (selected_pos h.latter).le
  have hp : (y, S) ∈ strip (span S) := ⟨mem_univ _, hs⟩
  have hd := (conjugate_gradients (grow_quadratic B S).smooth h.field_smooth hp).2
  rw [grow_grad] at hd
  have hv : gradSq (field a B v) (y, S) ≤ 2 * K ^ 2 * energy v (y, S) :=
    local_grad h.cutoff (isOpen_slab _ _) h.smooth (show (y, S) ∈ core a B ×ˢ span S from ⟨hy, hs⟩)
  obtain ⟨he, ht⟩ := final_exponential B S y
  have h₁ := mul_le_mul he hv (gradSq_nonneg _ _) (show 0 ≤ moment (y 0) from (exp_pos _).le)
  have h₂ := mul_le_mul_of_nonneg_left (h.weight_sq (y, S)) (sq_nonneg (slope B S (y, S)))
  have h₃ := mul_le_mul ht (show ‖v (y, S)‖ ^ 2 ≤ energy v (y, S) from
    le_add_of_nonneg_right (gradSq_nonneg _ _)) (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) κ_pos.le) (exp_pos _).le)
  change _ ≤ (4 * K ^ 2 + 2 * κ) * (moment (y 0) * energy v (y, S))
  unfold weighted at h₂ ⊢
  linarith only [hd, h₁, h₂, h₃]

theorem Step.final_point (h : Step a B S K v) (hy : y ∈ core a B) :
    face a B S v (y, S) ≤ endCost K * mass v (y, S) := by
  have hs : S ∈ span S := right_mem_Icc.mpr (selected_pos h.latter).le
  have hp : (y, S) ∈ strip (span S) := ⟨mem_univ _, hs⟩
  have hq : q (span S) (grow B S) (y, S) ≤ 0 := by
    rw [grow_q B h.latter hp]
    have hh := mul_nonneg h.params.beta_pos.le (h.params.a_pos.trans hy.1).le
    dsimp only
    linarith only [hh, sq_nonneg (slope B S (y, S))]
  have hl := mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg ‖weighted a B S v (y, S)‖)
  change multiplier S * (gradSq (weighted a B S v) (y, S) + _ * ‖weighted a B S v (y, S)‖ ^ 2) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hl) (exp_pos _).le).trans ?_
  rw [endCost, mul_assoc]
  exact mul_le_mul (multiplier_le h.latter hs) (h.final_gradient hy) (gradSq_nonneg _ _)
    (exp_pos _).le

end DoubleExp.Slab
