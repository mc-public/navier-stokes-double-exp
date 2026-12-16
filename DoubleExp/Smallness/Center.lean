module

public import DoubleExp.Smallness.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact reduction of Lemma 2.1 to a unit top-center inequality

The center problem is posed for auxiliary globally smooth functions satisfying
the equations only in Q₁. Passing to a quarter cylinder changes Y by at most
2 · 4^(4/3); recovering the four terms costs at most 4³. Both factors are
absolute. The same constants control the open interior and the optional top.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open MeasureTheory Set Metric Real Scale
open scoped ENNReal

def CenterEstimate : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {u : Velocity} {p : Pressure}, Core u p →
    localSize u p 0 0 1 ≤ ENNReal.ofReal ε →
    ENNReal.ofReal (scaledSize u 1 0) ≤ ENNReal.ofReal C * localSize u p 0 0 1

def shiftCost := 2 * (1 / 4 : ℝ) ^ (-(4 / 3 : ℝ))

variable {u : Velocity} {p : Pressure} {z : SpaceTime} {ε C r b : ℝ} {y : Space}

theorem shiftCost_pos : 0 < shiftCost := by unfold shiftCost; positivity

theorem shiftCost_eq : shiftCost = 2 * (4 : ℝ) ^ (4 / 3 : ℝ) := by
  rw [shiftCost, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

theorem quarter_size (u : Velocity) (p : Pressure) (hz : z ∈ Q (1 / 2)) :
    localSize u p z.1 z.2 (1 / 4) ≤ ENNReal.ofReal shiftCost * localSize u p 0 0 1 :=
  nested u p (by norm_num) (by norm_num) ((open_in_box _ _ _).trans (quarter_inside hz))

theorem compare_radii (u : Velocity) (z : SpaceTime) :
    scaledSize u 1 z ≤ 64 * scaledSize u (1 / 4) z := by
  unfold scaledSize
  linarith only [norm_nonneg (u z), gradNorm_nonneg u z, norm_nonneg (curl u z)]

theorem small_shift (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal (ε / shiftCost))
    (hz : z ∈ Q (1 / 2)) : localSize u p z.1 z.2 (1 / 4) ≤ ENNReal.ofReal ε := by
  have hk := shiftCost_pos
  exact (quarter_size u p hz).trans ((mul_le_mul_right hy _).trans_eq (by
    rw [← ENNReal.ofReal_mul hk.le, mul_div_cancel₀ _ hk.ne']))

theorem half_estimate (hc : 0 < C)
    (test : ∀ {v : Velocity} {q : Pressure}, Core v q → localSize v q 0 0 1 ≤ ENNReal.ofReal ε →
      ENNReal.ofReal (scaledSize v 1 0) ≤ ENNReal.ofReal C * localSize v q 0 0 1)
    (h : LocalSolution u p 0 0 1) (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal (ε / shiftCost))
    (hz : z ∈ Q (1 / 2)) : ENNReal.ofReal (scaledSize u 1 z) ≤
      ENNReal.ofReal (64 * C * shiftCost) * localSize u p 0 0 1 := by
  obtain ⟨v, q, hs, hY, hvalue⟩ := model h hz
  have ht := test hs (hY.trans_le (small_shift hy hz))
  rw [hY, hvalue] at ht
  refine (ENNReal.ofReal_le_ofReal (compare_radii u z)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * C), ENNReal.ofReal_mul (by norm_num),
    mul_assoc, mul_assoc]
  exact mul_le_mul_right (ht.trans (mul_le_mul_right (quarter_size u p hz) _)) _

theorem restore (hr : 0 < r) (h : LocalSolution u p y b r)
    (hz : z ∈ cylinder y b (r / 4)) :
    ∃ w ∈ Q (1 / 4), scaledSize (velocity y b r u) 1 w = scaledSize u r z := by
  have hi : z ∈ cylinder y b (1 / 4 * r) := by rwa [show (1 : ℝ) / 4 * r = r / 4 by ring]
  obtain ⟨w, hw, he⟩ := inverse_point hr hi
  refine ⟨w, hw, ?_⟩
  rw [local_size_mul hr h.1 (half_in_one (quarter_in_half hw)), one_mul, he]

theorem of_center (h : CenterEstimate) : LocalSmallness := by
  obtain ⟨ε, C, he, hc, test⟩ := h
  have hk := shiftCost_pos
  apply of_open
  refine ⟨ε / shiftCost, 64 * C * shiftCost, by positivity, by positivity, ?_⟩
  intro u p y b r hr hs hy z hz
  have hY := unit_size u p y b hr
  obtain ⟨w, hw, hv⟩ := restore hr hs hz
  rw [← hv, ← hY]
  exact half_estimate hc test (unit_solution hr hs) (hY.trans_le hy) (quarter_in_half hw)

theorem center_iff : CenterEstimate ↔ LocalSmallness := by
  refine ⟨of_center, ?_⟩
  rintro ⟨ε, C, he, hc, h⟩
  refine ⟨ε, C, he, hc, ?_⟩
  intro u p hs hy
  exact (h u p 0 0 1 zero_lt_one hs.solves hy).2
    ⟨hs.velocity.contDiffOn, hs.pressure.contDiffOn⟩ 0 (mem_ball_self (by norm_num))

end DoubleExp.Smallness
