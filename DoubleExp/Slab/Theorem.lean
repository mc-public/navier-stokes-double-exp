module

public import DoubleExp.Slab.Integrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 4.3: one step on a finite slab without lateral data -/

@[expose] public section
noncomputable section
namespace DoubleExp

open Real MeasureTheory Set
open scoped ENNReal

namespace Slab

def boundaryCost (C K : ℝ) := endCost K * (2 / δ * C) + startCost
def constant (C K : ℝ) := boundaryCost C K + exp 1000 * Conj.Cut.cost K 10 * C

variable {a B C K S : ℝ} {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)}

theorem boundary_pos (hc : 0 < C) (K : ℝ) : 0 < boundaryCost C K := by
  have h₁ := startCost_pos
  have h₂ := endCost_pos K
  have h₃ := δ_pos
  unfold boundaryCost
  positivity

theorem constant_pos (hc : 0 < C) (K : ℝ) : 0 < constant C K :=
  add_pos_of_pos_of_nonneg (boundary_pos hc K)
    (mul_nonneg (mul_nonneg (exp_pos _).le (Conj.Cut.cost_nonneg _ _)) hc.le)

theorem absorb_cost (h : Params a B) (hc : 0 < C) (K : ℝ) :
    exp (-(2 * (a * right B))) * (boundaryCost C K + charge a B K * C) ≤
      constant C K * exp (-(a * right B)) := by
  have hm := one_le_exp_iff.mpr (mul_nonneg h.a_pos.le h.b_pos.le)
  have hb := le_mul_of_one_le_right (boundary_pos hc K).le hm
  have he : boundaryCost C K + charge a B K * C ≤ constant C K * exp (a * right B) := by
    unfold charge constant
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add, show -(2 * (a * right B)) + a * right B = -(a * right B) by ring]

theorem estimate (h : Step a B S K v) (hc : 0 < C) (hx : X₀ v a B ≤ ENNReal.ofReal C)
    (hs : slice v a B S ≤ ENNReal.ofReal (2 / δ) * X₀ v a B) :
    SlabOutput (constant C K) a (right B) v := by
  have hd := δ_pos
  have hu := hs.trans (mul_le_mul_right hx _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hu
  have hs' : (slice v a B S).toReal ≤ 2 / δ * C :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine (h.integrate hc hx).trans (ENNReal.ofReal_le_ofReal (le_trans ?_
    (absorb_cost h.params hc K)))
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hs' (endCost_pos K).le) _) _) (exp_pos _).le

end Slab

/-- The absolute constants from longitudinal averaging and localization are both
chosen before the slab, component count, and field, exactly as required in (4.2). -/
theorem finite_slab : FiniteSlab := by
  obtain ⟨C, hc, hC⟩ := Slab.longitudinal_bound
  obtain ⟨K, _, hK⟩ := Slab.uniform_cutoff
  refine ⟨Slab.constant C K, Slab.constant_pos hc K, ?_⟩
  intro a B n v ha hb hv
  have h : Slab.Params a B := ⟨ha, hb⟩
  obtain ⟨S, hS, hs⟩ := Slab.select_slice h hv
  exact Slab.estimate ⟨h, hv, hS, hK h⟩ hc (hC h hv) hs

end DoubleExp
