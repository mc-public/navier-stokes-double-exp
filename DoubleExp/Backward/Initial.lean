module

public import DoubleExp.Analysis.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First slice of the normalized backward test in Lemma 3.2

Small enstrophy on the large ball and the critical velocity bound are the only
quantitative data. The result controls kinetic energy on the smaller ball without
using a bound for the kinetic energy on the whole space.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Backward

open MeasureTheory Set Metric Real Conj Spatial
open scoped ENNReal

def times := Icc (-1 : ℝ) 0
def R (B : ℝ) := B ^ 14
def D (B : ℝ) := B ^ 5
def source (K : ℝ) := 2 * (1 + K ^ 2 * volumeFactor)
def sixCost (K : ℝ) := 1 + (sobolevConstant : ℝ) ^ 2 * source K
def initialCost (K : ℝ) := sixCost K * (2 * volumeFactor) ^ 2

structure Trial (B : ℝ) (v : Velocity) (p : Pressure) : Prop where
  large : 2 ≤ B
  solution : ClassicalOn v p times
  critical : CriticalBound v times B
  small : enstrophy v (ball 0 (R B)) (-1) ≤ ENNReal.ofReal (1 / B ^ 12)

variable {B K : ℝ} {v : Velocity} {p : Pressure}

theorem times_ok : IntervalOK times := interval_closed (by norm_num)
theorem initial_mem : (-1 : ℝ) ∈ times := left_mem_Icc.mpr (by norm_num)

theorem Trial.pos (h : Trial B v p) : 0 < B := by linarith [h.large]
theorem Trial.large_pos (h : Trial B v p) : 0 < R B := pow_pos h.pos _
theorem Trial.small_pos (h : Trial B v p) : 0 < D B := pow_pos h.pos _

theorem Trial.smooth (h : Trial B v p) : Smooth times v :=
  (h.solution (-1) 0 (by norm_num) Subset.rfl).1.1

theorem Trial.incompressible (h : Trial B v p) (x : Space) {s : ℝ} (hs : s ∈ times) :
    Spatial.div v (x, s) = 0 :=
  ((h.solution (-1) 0 (by norm_num) Subset.rfl).2.2 (x, s) ⟨mem_univ _, hs⟩).1

theorem radii (hB : 2 ≤ B) : 2 * D B ≤ R B / 2 := by
  have hp : 0 < B := by linarith
  have he : 4 ≤ B ^ 9 := (show (4 : ℝ) ≤ 2 ^ 9 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hB 9)
  rw [R, D, show (14 : ℕ) = 5 + 9 by rfl, pow_add]
  linarith only [mul_le_mul_of_nonneg_left he (pow_pos hp 5).le]

theorem source_pos (K : ℝ) : 0 < source K := by
  have := volumeFactor_pos
  unfold source
  positivity

theorem sixCost_pos (K : ℝ) : 0 < sixCost K := by
  have := source_pos K
  unfold sixCost
  positivity

theorem initialCost_pos (K : ℝ) : 0 < initialCost K := by
  have := sixCost_pos K
  have := volumeFactor_pos
  unfold initialCost
  positivity

theorem Trial.kinetic (h : Trial B v p) {s r : ℝ} (hs : s ∈ times) (hr : 0 < r) :
    Spatial.kinetic v (ball 0 r) s ≤ ENNReal.ofReal (B ^ 2 * (r * volumeFactor)) := by
  rw [ENNReal.ofReal_mul (sq_nonneg B), ENNReal.ofReal_pow h.pos.le]
  exact (kinetic_three h.smooth hs 0 hr).trans
    (mul_le_mul_left (ENNReal.pow_le_pow_left (h.critical s hs)) _)

theorem Trial.errors (h : Trial B v p) (K : ℝ) :
    2 * (enstrophy v (ball 0 (R B)) (-1) + ENNReal.ofReal ((K / R B) ^ 2) *
      Spatial.kinetic v (ball 0 (R B)) (-1)) ≤ ENNReal.ofReal (source K / B ^ 12) := by
  have hp := h.pos
  have hr := h.large_pos
  have hv := volumeFactor_pos
  have he := add_le_add h.small (mul_le_mul_right (h.kinetic initial_mem hr)
    (ENNReal.ofReal ((K / R B) ^ 2)))
  refine (mul_le_mul_right he 2).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold source R
  field_simp

theorem Trial.six (h : Trial B v p)
    (hk : ∀ z, √(gradSq (Cut.static (ballCut 0 (R B))) z) ≤ K / R B) :
    Spatial.six v (ball 0 (R B / 2)) (-1) ^ 2 ≤ ENNReal.ofReal (sixCost K / B ^ 12) := by
  have hi := six_curl times_ok h.smooth initial_mem h.large_pos
    (fun y _ ↦ h.incompressible y initial_mem) hk
  refine hi.trans ((mul_le_mul_right (h.errors K) _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (pow_pos h.pos _).le)

theorem initial_energy : ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {v : Velocity} {p : Pressure}, Trial B v p →
    kinetic v (ball 0 (2 * D B)) (-1) ≤ ENNReal.ofReal (C / B ^ 2) := by
  obtain ⟨K, _, hk⟩ := ballCut_grad
  refine ⟨initialCost K, initialCost_pos K, ?_⟩
  intro B v p h
  have hp := h.pos
  have hd := h.small_pos
  have hv := volumeFactor_pos
  have hc := sixCost_pos K
  have he := kinetic_six h.smooth initial_mem 0 (by positivity : 0 < 2 * D B) (radii h.large)
  refine he.trans ((mul_le_mul_left (h.six (hk 0 h.large_pos)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold D initialCost
  field_simp

end DoubleExp.Backward
