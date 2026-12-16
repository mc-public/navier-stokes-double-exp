module

public import DoubleExp.Checks
public import DoubleExp.Restart.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint slabs at one physical time

This argument only uses a single function f : Space → Space. No choice of the stop,
the transverse coordinates or the time window in the mass proof enters the count.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Count

open MeasureTheory Set Real
open scoped ENNReal NNReal

def cube (f : Space → Space) (x : Space) := ENNReal.ofReal (‖f x‖ ^ 3)
def layer (c A r : ℝ) := slab (c + r) (c + A ^ P₀ * r)
def step (A r : ℝ) (j : ℕ) := r * (A ^ P₀) ^ j
def mass (A : ℝ) := exp (-(A ^ Q₀))

variable {A c r : ℝ} {f : Space → Space} {N : ℕ}

theorem cube_integral (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, cube f x) = eLpNorm f 3 volume ^ 3 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (3 : ℝ≥0) ≠ 0) hf
  norm_num [ENNReal.rpow_ofNat] at he
  rw [he]
  exact lintegral_congr fun x ↦ by
    rw [cube, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem total_le (ha : 2 ≤ A) (hf : AEStronglyMeasurable f volume)
    (hb : eLpNorm f 3 volume ≤ ENNReal.ofReal A) : (∫⁻ x, cube f x) ≤ ENNReal.ofReal (A ^ 3) := by
  rw [cube_integral hf, ENNReal.ofReal_pow (by linarith : 0 ≤ A)]
  exact ENNReal.pow_le_pow_left hb

theorem layer_eq (c A r : ℝ) (j : ℕ) :
    layer c A (step A r j) = slab (c + step A r j) (c + step A r (j + 1)) := by
  rw [layer, step, step, pow_succ, mul_comm (A ^ P₀) (r * _), mul_assoc]

theorem disjoint_layers (c : ℝ) (ha : 2 ≤ A) (hr : 0 ≤ r) (N : ℕ) :
    PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun j ↦ layer c A (step A r j)) := by
  intro i _ j _ hn
  have hq : 1 ≤ A ^ P₀ := one_le_pow₀ (by linarith)
  simp only [Function.onFun, layer_eq]
  rcases lt_or_gt_of_ne hn with h | h
  · exact scale_slabs_disjoint hq hr c h
  · exact (scale_slabs_disjoint hq hr c h).symm

theorem sum_lower (ha : 2 ≤ A) (hr : 0 ≤ r)
    (hm : ∀ j < N, ENNReal.ofReal (mass A) ≤ ∫⁻ x in layer c A (step A r j), cube f x) :
    ENNReal.ofReal ((N : ℝ) * mass A) ≤ ∫⁻ x, cube f x := by
  let S := fun j ↦ layer c A (step A r j)
  have hh : ∀ j ∈ Finset.range N, MeasurableSet (S j) := fun _ _ ↦ Restart.slab_measurable _ _
  refine le_trans ?_ (setLIntegral_le_lintegral (⋃ j ∈ Finset.range N, S j) (cube f))
  rw [lintegral_biUnion_finset (disjoint_layers c ha hr N) hh]
  have hc : ENNReal.ofReal ((N : ℝ) * mass A) =
      ∑ _j ∈ Finset.range N, ENNReal.ofReal (mass A) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hc]
  exact Finset.sum_le_sum fun j hj ↦ hm j (Finset.mem_range.mp hj)

theorem count_bound (ha : 2 ≤ A) (hr : 0 ≤ r) (hf : AEStronglyMeasurable f volume)
    (hb : eLpNorm f 3 volume ≤ ENNReal.ofReal A)
    (hm : ∀ j < N, ENNReal.ofReal (mass A) ≤ ∫⁻ x in layer c A (step A r j), cube f x) :
    (N : ℝ) * mass A ≤ A ^ 3 := by
  have hp : 0 < A := by linarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((sum_lower ha hr hm).trans (total_le ha hf hb))

end DoubleExp.Count
