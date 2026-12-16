module

public import DoubleExp.Mass.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact exponents in the terminal mass estimate

The very large natural exponents are kept symbolic. In particular no evaluation of
A to the power F₀, P₀ or Q₀ is used in the proof.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Real Set MeasureTheory
open scoped ENNReal

def reserve (A : ℝ) := A ^ (2 * F₀ + 5)

variable {A D C : ℝ} {P : Stop} {v : Velocity}

theorem penalty_eq (A : ℝ) : penalty A = reserve A / 4 := by
  rw [penalty, h₀, slabWidth, reserve, pow_add, mul_comm 2 F₀, pow_mul, one_div,
    div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem reserve_ge (hA : 2 ≤ A) : A ≤ slabWidth A ∧ slabWidth A ≤ reserve A := by
  have ha : 1 ≤ A := by linarith
  exact ⟨le_self_pow₀ ha (by decide : F₀ ≠ 0), pow_le_pow_right₀ ha
    (show F₀ ≤ 2 * F₀ + 5 by omega)⟩

theorem reserve_room (hA : 4 ≤ A) : 9 * reserve A ≤ A ^ Q₀ := by
  have hp : 0 < A := by linarith
  have hn : 0 ≤ reserve A := pow_nonneg hp.le _
  rw [Q₀, show 2 * F₀ + 7 = (2 * F₀ + 5) + 2 by omega, pow_add, ← reserve, mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith : 9 ≤ A ^ 2) hn

theorem scale_upper (hA : 4 ≤ A) (hD : DerivativeControl D) (hc : 16 * factor D ≤ A) :
    scale A D ^ 3 ≤ exp (A ^ Q₀) := by
  have ha : 2 ≤ A := by linarith
  have hl : 0 < slabWidth A := by linarith [width_ge ha]
  have hd := factor_pos hD
  obtain ⟨h₁, h₂⟩ := reserve_ge ha
  have he : reserve A ≤ exp (reserve A) := by linarith [add_one_le_exp (reserve A)]
  have hu := h₂.trans he
  have ht : exp (penalty A) ≤ exp (reserve A) := by
    rw [penalty_eq, exp_le_exp]
    linarith
  have h₃ := mul_le_mul (hc.trans (h₁.trans hu)) hu hl.le (exp_pos _).le
  have h₄ := mul_le_mul h₃ ht (exp_pos _).le (by positivity)
  rw [← exp_add, ← exp_add] at h₄
  refine (pow_le_pow_left₀ (scale_pos ha hD).le h₄ 3).trans ?_
  rw [pow_succ, pow_two, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [reserve_room hA]

theorem cubic_bound (hA : 4 ≤ A) (hD : DerivativeControl D) (hc : 16 * factor D ≤ A)
    (hv : Clear (slabWidth A) v) (he : exp (-penalty A) < curlMass (slabWidth A) v) :
    ENNReal.ofReal (exp (-(A ^ Q₀))) ≤ cubic (slabWidth A) v := by
  have ha : 2 ≤ A := by linarith
  by_contra! h
  have hi := h.trans ENNReal.ofReal_lt_top
  have h₁ := raw_bound ha hD hv he hi.ne
  have h₂ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)
  have h₃ := mul_le_mul (scale_upper hA hD hc) h₂ ENNReal.toReal_nonneg (exp_pos _).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h₃
  linarith only [h₁, h₃, width_ge ha]

theorem count_bound (hA : 4 ≤ A) (hC : 0 < C) (hc : C ≤ A) :
    2 * ((⌈C * A ^ 3⌉₊ : ℝ) + 1) ≤ A ^ 5 := by
  have ha : 0 < A := by linarith
  have he := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * A ^ 3)).le
  have h₁ := mul_le_mul_of_nonneg_right hc (pow_pos ha 3).le
  have h₂ := mul_le_mul_of_nonneg_right hA (pow_pos ha 4).le
  have h₃ := pow_le_pow_left₀ (by norm_num) hA 4
  linarith only [he, h₁, h₂, h₃]

theorem placement (hA : 4 ≤ A) (hC : 0 < C) (hc : C ≤ A) (hp : P.Placed A C) :
    MapsTo (fun y : Space ↦ origin P + y) (region (slabWidth A)) (slab 1 (A ^ P₀)) := by
  intro y hy
  change 1 < (origin P + y) 0 ∧ (origin P + y) 0 < A ^ P₀
  rw [origin_first]
  have hl := width_ge (by linarith : 2 ≤ A)
  have hn := count_bound hA hC hc
  have hv : (⌈C * A ^ 3⌉₊ + 1 : ℝ) * (4 + slabWidth A) ≤ A ^ P₀ := by
    have ht := mul_le_mul_of_nonneg_left (show 4 + slabWidth A ≤ 2 * slabWidth A by linarith)
      (by positivity : 0 ≤ (⌈C * A ^ 3⌉₊ : ℝ) + 1)
    rw [P₀, pow_add, ← slabWidth]
    linarith only [ht, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ slabWidth A)]
  exact ⟨by linarith [hy.1, hp.1], by linarith only [hv, hy.2, hp.2]⟩

theorem translate_bound (hA : 4 ≤ A) (hC : 0 < C) (hc : C ≤ A) (hp : P.Placed A C)
    (u : Velocity) : cubic (slabWidth A) (shifted P u) ≤
      ∫⁻ x in slab 1 (A ^ P₀), ENNReal.ofReal (‖u (x, 0)‖ ^ 3) := by
  have he := (measurePreserving_add_left volume (origin P)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft (origin P)).measurableEmbedding
    (fun x ↦ ENNReal.ofReal (‖u (x, 0)‖ ^ 3)) (slab 1 (A ^ P₀))
  rw [← he]
  exact lintegral_mono_set (placement hA hC hc hp).subset_preimage

end DoubleExp.Mass
