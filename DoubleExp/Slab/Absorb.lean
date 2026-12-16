module

public import DoubleExp.Slab.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption in the growing Carleman estimate

We first bound the *squared* weighted gradient in terms of the conjugated field.
In this way the original heat residual costs at most 100 times the weighted energy,
and the 1000 gradient coefficient still leaves a uniform lower bound.
-/

public section
noncomputable section
namespace DoubleExp.Slab

open Set Real Conj Conj.Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {g : Scalar} {p : SpaceTime} {a B S K : ℝ} {v : SpaceTime → E}

theorem conjugate_sq (g : Scalar) (v : SpaceTime → E) (p : SpaceTime) :
    ‖conjugate g v p‖ ^ 2 = exp (g p) * ‖v p‖ ^ 2 := by
  change ‖weight g p • v p‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, weight_sq]

theorem conjugate_gradients (hg : Smooth J g) (hv : Smooth J v) (hp : p ∈ strip J) :
    let f := conjugate g v
    exp (g p) * gradSq v p ≤ 2 * gradSq f p + gradSq g p * ‖f p‖ ^ 2 / 2 ∧
    gradSq f p ≤ 2 * (exp (g p) * gradSq v p) + gradSq g p * ‖f p‖ ^ 2 / 2 := by
  let f := conjugate g v
  let A := fun i ↦ conjugate g (dx i v) p
  let B := fun i ↦ (1 / 2 : ℝ) • dx i g p • f p
  have he (i) : A i = dx i f p - B i := conjugate_derivative hg hv i hp
  have hb (i) : ‖B i‖ ^ 2 = ‖dx i g p‖ ^ 2 * ‖f p‖ ^ 2 / 4 := by
    rw [show B i = (1 / 2 : ℝ) • dx i g p • f p from rfl,
      norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_smul]
    ring
  have ha (i) : ‖A i‖ ^ 2 = exp (g p) * ‖dx i v p‖ ^ 2 := conjugate_sq _ _ _
  dsimp only
  simp only [gradSq, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have ht : ‖A i‖ ≤ ‖dx i f p‖ + ‖B i‖ := by rw [he]; exact norm_sub_le _ _
    have hw := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le
    rw [ha, hb] at hw
    linarith only [hw]
  · apply Finset.sum_le_sum
    intro i _
    have ht : ‖dx i f p‖ ≤ ‖A i‖ + ‖B i‖ := by
      rw [← sub_add_cancel (dx i f p) (B i), ← he]
      exact norm_add_le _ _
    have hw := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le
    rw [ha, hb] at hw
    linarith only [hw]

theorem Params.slope_ge (h : Params a B) (hp : p ∈ core a B ×ˢ span S) :
    2 * κ * p.1 0 ≤ slope B S p :=
  le_add_of_nonneg_left (mul_nonneg h.beta_pos.le (sub_nonneg.mpr hp.2.2))

theorem Params.slope_two (h : Params a B) (hp : p ∈ core a B ×ˢ span S) : 2 ≤ slope B S p := by
  apply le_trans _ (h.slope_ge hp)
  unfold κ
  linarith [h.left, hp.1.1]

theorem Params.coeff_ge (h : Params a B) (hp : p ∈ core a B ×ˢ span S) :
    1000 * slope B S p ^ 2 ≤ costCoeff B S p := by
  have hl : 500 * p.1 0 ≤ slope B S p := by
    refine le_trans ?_ (h.slope_ge hp)
    unfold κ
    linarith [h.left, hp.1.1]
  rw [costCoeff]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by norm_num [κ]) (sq_nonneg _))
    (mul_nonneg h.beta_pos.le (sub_nonneg.mpr hl))

theorem multiplier_one {s : ℝ} (hs : 0 ≤ s) : 1 ≤ multiplier s :=
  one_le_exp_iff.mpr (mul_nonneg (by norm_num) hs)

theorem Step.gradient_lower (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S) :
    exp (grow B S p) * energy (field a B v) p ≤
      2 * gradSq (weighted a B S v) p + slope B S p ^ 2 * ‖weighted a B S v p‖ ^ 2 := by
  have he := (conjugate_gradients (grow_quadratic B S).smooth h.field_smooth
    (show p ∈ strip (span S) from ⟨mem_univ _, hp.2⟩)).1
  rw [grow_grad] at he
  have ht : 2 ≤ slope B S p ^ 2 := by nlinarith [h.params.slope_two hp]
  have hn := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖weighted a B S v p‖)
  rw [energy, mul_add, ← conjugate_sq]
  unfold weighted at hn ⊢
  linarith only [hn, he]

theorem Step.bulk_lower (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S) :
    let V := field a B v
    multiplier p.2 * (500 * (exp (grow B S p) * energy V p) -
      exp (grow B S p) * ‖backwardHeat (span S) V p‖ ^ 2 / 2) ≤ bulk B S V p := by
  have he := h.gradient_lower hp
  have hc := mul_le_mul_of_nonneg_right (h.params.coeff_ge hp) (sq_nonneg ‖weighted a B S v p‖)
  have hk := mul_nonneg κ_pos.le (sq_nonneg ‖dx 0 (weighted a B S v) p‖)
  dsimp only
  rw [bulk_eq B h.latter _ (show p ∈ strip (span S) from ⟨mem_univ _, hp.2⟩)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold weighted at he hc hk
  linarith only [he, hc, hk, mul_nonneg (sq_nonneg (slope B S p))
    (sq_nonneg ‖conjugate (grow B S) (field a B v) p‖)]

theorem Step.inner_bound (h : Step a B S K v) (hp : p ∈ middle a B ×ˢ span S) :
    exp (grow B S p) * energy v p ≤ bulk B S (field a B v) p := by
  have hx : p ∈ core a B ×ˢ span S := ⟨middle_sub h.params hp.1, hp.2⟩
  have he := h.bulk_lower hx
  obtain ⟨hV, ht⟩ := h.inner hp
  dsimp only at he
  rw [hV, ht] at he
  have hh : ‖backwardHeat (span S) v p‖ ^ 2 ≤ 200 * energy v p := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.heat hx) 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)).trans ?_
    rw [sq_sqrt (gradSq_nonneg _ _), energy]
    exact le_of_eq (by ring)
  have hn := mul_nonneg (exp_pos (grow B S p)).le (energy_nonneg v p)
  refine (le_mul_of_one_le_left hn (multiplier_one hp.2.1)).trans (le_trans ?_ he)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [hn, mul_le_mul_of_nonneg_left hh (exp_pos (grow B S p)).le]

end DoubleExp.Slab
