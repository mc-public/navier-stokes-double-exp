module

public import DoubleExp.Count.Precise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the pointwise count to both bounds in Theorem 1.1 -/

@[expose] public section
noncomputable section
namespace DoubleExp.Count

open Real MeasureTheory Set
open scoped ENNReal

variable {A A₀ T : ℝ} {u : Velocity}

theorem norm_bound (ha : 2 ≤ A) (ht : 0 < T)
    (hf : AEStronglyMeasurable (fun x ↦ u (x, T)) volume)
    (hb : sliceNorm u 3 T ≤ ENNReal.ofReal A)
    (hs : ∀ x : Space, AtScales A ‖u (x, T)‖ T (x 0) (fun y ↦ u (y, T))) :
    ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal (preciseBound A) := by
  have hp := sqrt_pos.mpr ht
  have hu : ∀ᵐ x : Space ∂volume, ‖u (x, T)‖ ≤ preciseBound A / √T :=
    ae_of_all _ fun x ↦ (le_div_iff₀ hp).mpr (pointwise ha ht hf hb (hs x))
  rw [sliceNorm, eLpNorm_exponent_top hf]
  refine (mul_le_mul_right (eLpNormEssSup_le_of_ae_bound hu) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

def coarseFactor := (P₀ : ℝ) + 4
def coarseConstant (A₀ : ℝ) := coarseFactor * A₀ ^ Q₀

theorem exponent_large (ha : 2 ≤ A) : 1 ≤ A ^ Q₀ ∧ A ^ 3 * log A ≤ A ^ Q₀ := by
  have hp : 0 < A := by linarith
  have ho : 1 ≤ A := by linarith
  have he : log A ≤ A := by linarith [log_le_sub_one_of_pos hp]
  refine ⟨one_le_pow₀ ho, (mul_le_mul_of_nonneg_left he (pow_pos hp _).le).trans ?_⟩
  rw [← pow_succ]
  exact pow_le_pow_right₀ ho (by decide : 4 ≤ Q₀)

theorem scalar_absorb {R : ℝ} (hr : 1 ≤ R) :
    3 + (P₀ : ℝ) * R * exp R ≤ exp (coarseFactor * R) := by
  have hx : 1 ≤ exp R := one_le_exp_iff.mpr (by linarith)
  have he := one_le_mul_of_one_le_of_one_le hr hx
  have hd : ((P₀ : ℝ) + 3) * R ≤ exp (((P₀ : ℝ) + 3) * R) := by
    linarith [add_one_le_exp (((P₀ : ℝ) + 3) * R)]
  rw [show coarseFactor * R = ((P₀ : ℝ) + 3) * R + R by unfold coarseFactor; ring, exp_add]
  exact le_trans (by linarith only [he]) (mul_le_mul_of_nonneg_right hd (exp_pos _).le)

theorem absorb_precise (ha : 2 ≤ A) : preciseBound A ≤ exp (exp (coarseFactor * A ^ Q₀)) := by
  have hp : 2 * √2 ≤ exp 3 := by
    have hh : √2 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [hh, add_one_le_exp 3]
  obtain ⟨hr, hu⟩ := exponent_large ha
  rw [preciseBound]
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, mul_assoc (P₀ : ℝ) (A ^ 3)]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu P_pos.le) (exp_pos _).le) _) (scalar_absorb hr)

theorem coarse_two (h₀ : 2 ≤ A₀) : 2 ≤ coarseConstant A₀ := by
  have hc : 2 ≤ coarseFactor := by unfold coarseFactor; linarith [P_pos]
  exact hc.trans (le_mul_of_one_le_right (by linarith) (exponent_large h₀).1)

theorem uniform_coarse (ha : 2 ≤ A) (h₀ : 2 ≤ A₀) :
    preciseBound (max A₀ A) ≤ exp (exp (coarseConstant A₀ * A ^ Q₀)) := by
  refine (absorb_precise (ha.trans (le_max_right _ _))).trans ?_
  rw [exp_le_exp, exp_le_exp, coarseConstant, mul_assoc]
  have hc : 0 < coarseFactor := by unfold coarseFactor; linarith [P_pos]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rcases le_total A A₀ with h | h
  · rw [max_eq_left h]
    exact le_mul_of_one_le_right (zero_le_one.trans (exponent_large h₀).1) (exponent_large ha).1
  · rw [max_eq_right h]
    exact le_mul_of_one_le_left (zero_le_one.trans (exponent_large ha).1) (exponent_large h₀).1

theorem regularity_of_precise (h₀ : 2 ≤ A₀)
    (h : ∀ (T A : ℝ) (u : Velocity) (p : Pressure), 0 < T → A₀ ≤ A →
      ClassicalOn u p (Icc 0 T) → CriticalBound u (Icc 0 T) A →
      ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal (preciseBound A)) : Regularity := by
  refine ⟨A₀, coarseConstant A₀, h₀, coarse_two h₀, ?_⟩
  intro T A u p ht ha hsol hb
  have hc : CriticalBound u (Icc 0 T) (max A₀ A) := fun t hm ↦
    (hb t hm).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  exact ⟨(h T _ u p ht (le_max_left _ _) hsol hc).trans
    (ENNReal.ofReal_le_ofReal (uniform_coarse ha h₀)), fun he ↦ h T A u p ht he hsol hb⟩

end DoubleExp.Count
