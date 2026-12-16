module

public import DoubleExp.Assembly
public import DoubleExp.Checks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restarting the weighted estimate: (5.11) to (5.12)

The time-selection argument uses the strict smallness of the right side of (5.11)
relative to the half-window length. This avoids any continuity hypothesis on slice
integrals. The next slice is compared as an actual iterated nonnegative integral.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real
open scoped ENNReal

theorem delta_pos : 0 < δ := by norm_num [δ]
theorem eta_pos : 0 < η := by norm_num [η]

theorem lower_pos (j : ℕ) : 0 < lower j := by unfold lower; positivity

theorem upper_pos {L : ℝ} (hL : 0 < L) (j : ℕ) : 0 < upper L j := by
  unfold upper
  positivity

theorem lower_succ (j : ℕ) : lower (j + 1) = 64 * lower j := by
  unfold lower
  rw [Nat.mul_succ, pow_add]
  ring

theorem upper_succ (L : ℝ) (j : ℕ) : upper L (j + 1) = η * upper L j / 128 := by
  unfold upper η
  rw [Nat.mul_succ, ← Nat.add_assoc, pow_add (2 : ℝ) (1 + 39 * j)]
  ring

theorem nodeMass_zero (P : Stop) (u : Velocity) (A : ℝ) :
    nodeMass P u A 0 0 = terminalMass P u A := by
  unfold nodeMass terminalMass
  simp only [lower, upper, Nat.mul_zero, Nat.add_zero, pow_zero, pow_one, mul_one, sub_zero]
  rw [div_div]

/-- The full output slice in (5.11), not just the restriction to the next slab. -/
def output (P : Stop) (u : Velocity) (A : ℝ) (j : ℕ) (t s : ℝ) : ℝ≥0∞ :=
  let U := upper (slabWidth A) j
  weightedSlice P u s (64 * lower j) (η * U / 4) (η * U / (32 * (P.S - t)))

def window (P : Stop) (t : ℝ) : Set ℝ := Icc t (t + δ * (P.S - t) / 4)

def latterWindow (P : Stop) (t : ℝ) : Set ℝ :=
  Icc (t + δ * (P.S - t) / 8) (t + δ * (P.S - t) / 4)

def stepCost (P : Stop) (A C : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  C * (P.S - t) * exp (-(η * lower j * upper (slabWidth A) j) / (P.S - t))

/-- The estimate obtained after rescaling Proposition 4.3. This is an explicit premise
of `choose_next`, not a new hypothesis of Lemma 5.2. -/
def StepEstimate (P : Stop) (u : Velocity) (A C : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  (∫⁻ s in window P t, output P u A j t s) ≤ ENNReal.ofReal (stepCost P A C j t)

theorem time_bounds {P : Stop} {t s : ℝ} (hs : s ∈ latterWindow P t) :
    (1 - δ / 4) * (P.S - t) ≤ P.S - s ∧ P.S - s ≤ (1 - δ / 8) * (P.S - t) := by
  obtain ⟨hl, hu⟩ := hs
  constructor <;> linarith

theorem time_progress {P : Stop} {t s : ℝ} (ht : t < P.S) (hs : s ∈ latterWindow P t) :
    t < s ∧ s < P.S ∧ Icc t s ⊆ window P t := by
  obtain ⟨hl, hu⟩ := hs
  have hd : 0 < δ * (P.S - t) := mul_pos delta_pos (sub_pos.mpr ht)
  refine ⟨by linarith, ?_, Icc_subset_Icc le_rfl hu⟩
  unfold δ at hu
  linarith

/-- By monotonicity alone: a slice at most one exists on the latter half. -/
theorem select_time {P : Stop} {t : ℝ} (ht : t < P.S) (f : ℝ → ℝ≥0∞)
    (h : (∫⁻ s in window P t, f s) < ENNReal.ofReal (δ * (P.S - t) / 8)) :
    ∃ s ∈ latterWindow P t, f s ≤ 1 := by
  have hd := mul_pos delta_pos (sub_pos.mpr ht)
  have hsub : latterWindow P t ⊆ window P t := Icc_subset_Icc (by linarith) le_rfl
  by_contra! hf
  apply not_le_of_gt h
  calc
    _ = ∫⁻ _s in latterWindow P t, (1 : ℝ≥0∞) := by
      rw [setLIntegral_one, latterWindow, Real.volume_Icc]
      congr 1
      ring
    _ ≤ ∫⁻ s in latterWindow P t, f s :=
      setLIntegral_mono' measurableSet_Icc fun s hs ↦ (hf s hs).le
    _ ≤ _ := lintegral_mono_set hsub

/-- Shrinking the spatial interval and lowering the weight are both necessary. -/
theorem nodeMass_le_output {P : Stop} (u : Velocity) {A t s : ℝ} (hA : 0 < A)
    (j : ℕ) (ht : t < P.S) (hs : s ∈ latterWindow P t) :
    nodeMass P u A (j + 1) s ≤ output P u A j t s := by
  let U := upper (slabWidth A) j
  have hU : 0 < U := upper_pos (pow_pos hA _) j
  have hηU := mul_pos eta_pos hU
  have hsub : Ioo (64 * lower j) (η * U / 128) ⊆ Ioo (64 * lower j) (η * U / 4) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  unfold nodeMass output
  rw [lower_succ, upper_succ]
  unfold weightedSlice
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' measurableSet_Ioo
  intro z hz
  have hz0 : 0 ≤ z := le_trans (by have := lower_pos j; positivity) hz.1.le
  have hweight := restart_weight hU.le (sub_pos.mpr ht) hz0 (time_bounds hs).1
  simp only [div_mul_eq_mul_div] at hweight ⊢
  apply lintegral_mono
  intro ξ
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le) (sq_nonneg _)

/-- Restart, including the full time interval to be charged to this step in (5.13). -/
theorem choose_next {P : Stop} {u : Velocity} {A C t : ℝ} {j : ℕ}
    (hA : 0 < A) (ht : t < P.S) (hstep : StepEstimate P u A C j t)
    (hsmall : stepCost P A C j t < δ * (P.S - t) / 8) :
    ∃ s ∈ latterWindow P t, t < s ∧ s < P.S ∧ Icc t s ⊆ window P t ∧
      nodeMass P u A (j + 1) s ≤ 1 := by
  have hpos : 0 < δ * (P.S - t) / 8 :=
    div_pos (mul_pos delta_pos (sub_pos.mpr ht)) (by norm_num)
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hsmall
  obtain ⟨s, hs, hslice⟩ := select_time ht (output P u A j t) (lt_of_le_of_lt hstep hlt)
  obtain ⟨hts, hsS, hsub⟩ := time_progress ht hs
  exact ⟨s, hs, hts, hsS, hsub, (nodeMass_le_output u hA j ht hs).trans hslice⟩

end DoubleExp.Restart
