module

public import DoubleExp.Restart.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From (5.11) to the upper bound on the same physical ball, (5.13)

All integrals are nonnegative. In the upper-bound direction, inequalities for the
integral of a pushforward and for iterated integration avoid extra regularity assumptions.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real
open scoped ENNReal

def gain (A : ℝ) : ℝ := η * A ^ 25 * distanceScale A ^ 2 / 96
def loss (A : ℝ) : ℝ := exp (-gain A + distanceScale A)

theorem loss_pos (A : ℝ) : 0 < loss A := exp_pos _

theorem ball_weight {P : Stop} {A t z : ℝ} {ξ : Transverse} {j : ℕ}
    (hA : 2 ≤ A) (hj : j ≤ maxSteps A) (ht : t < P.S) (hr : P.S - t ≤ 1)
    (h : chart P (z, ξ) ∈ P.targetBall A) :
    1 ≤ loss A * (exp (η * upper (slabWidth A) j / (32 * (P.S - t)) * z) *
      transverseWeight ξ) := by
  obtain ⟨hl, _, hξ⟩ := ball_position hA h
  have hd := distance_large hA
  have hd0 : 0 < distanceScale A := by linarith
  have hrad : √(1 + ‖ξ‖ ^ 2) ≤ distanceScale A := by
    refine sqrt_le_iff.mpr ⟨hd0.le, ?_⟩
    have hs := (sq_le_sq₀ (norm_nonneg ξ) (by linarith)).mpr hξ
    nlinarith only [hd, hs]
  have hη := eta_pos
  have ha : 0 < A := by linarith
  have hm := mul_le_mul (upper_reserve hA hj) hl.le (by positivity)
    (upper_pos (pow_pos ha _) j).le
  have hrate : gain A ≤ η * upper (slabWidth A) j / (32 * (P.S - t)) * z := by
    have hden : 0 < 32 * (P.S - t) := by have := sub_pos.mpr ht; positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have hg : 0 ≤ gain A := by unfold gain; positivity
    have hsmall := mul_le_mul_of_nonneg_left (show 32 * (P.S - t) ≤ 32 by linarith) hg
    refine hsmall.trans ?_
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left hm hη.le]
  rw [loss, transverseWeight, ← exp_add, ← exp_add, one_le_exp_iff]
  linarith only [hrad, hrate]

/-- An arbitrary charge restricted to a measurable D is dominated by an iterated integral
over the open interval J when D lies above J and the integrand dominates there. -/
theorem restrict_chart {P : Stop} {D : Set Space} {J : Set ℝ} (hD : MeasurableSet D)
    (hJ : MeasurableSet J) (f : Space → ℝ≥0∞) (g : ℝ → Transverse → ℝ≥0∞)
    (h : ∀ z ξ, chart P (z, ξ) ∈ D → z ∈ J ∧ f (chart P (z, ξ)) ≤ g z ξ) :
    (∫⁻ x in D, f x) ≤ ∫⁻ z in J, ∫⁻ ξ, g z ξ := by
  rw [← lintegral_indicator hD, ← lintegral_indicator hJ]
  refine (chart_integral_le P _).trans (lintegral_mono fun z ↦ ?_)
  by_cases hz : z ∈ J
  · rw [indicator_of_mem hz]
    apply lintegral_mono
    intro ξ
    change D.indicator f (chart P (z, ξ)) ≤ g z ξ
    by_cases hx : chart P (z, ξ) ∈ D
    · rw [indicator_of_mem hx]
      exact (h z ξ hx).2
    · rw [indicator_of_notMem hx]
      exact zero_le
  · rw [indicator_of_notMem hz]
    have he : ∀ ξ : Transverse, D.indicator f (chart P (z, ξ)) = 0 := by
      intro ξ
      exact indicator_of_notMem (fun hx ↦ hz (h z ξ hx).1) f
    simp only [he, lintegral_zero, le_refl]

theorem ball_slice {P : Stop} {A t : ℝ} {j : ℕ} (u : Velocity) (s : ℝ)
    (hA : 4 ≤ A) (hj : j ≤ maxSteps A) (ht : t < P.S) (hr : P.S - t ≤ 1) :
    enstrophy u (P.targetBall A) (-s) ≤ ENNReal.ofReal (loss A) * output P u A j t s := by
  have hc : ENNReal.ofReal (loss A) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold output weightedSlice
  dsimp only
  rw [← lintegral_const_mul' _ _ hc]
  simp_rw [← lintegral_const_mul' _ _ hc]
  apply restrict_chart (P := P) measurableSet_ball measurableSet_Ioo
  intro z ξ hx
  refine ⟨ball_inside hA hj hx, ?_⟩
  rw [← ENNReal.ofReal_mul (loss_pos A).le, ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_left (sq_nonneg _) (ball_weight (by linarith) hj ht hr hx)

theorem stepCost_le {P : Stop} {A C t : ℝ} (j : ℕ) (hA : 0 < A) (hC : 0 ≤ C)
    (ht : t < P.S) (hr : P.S - t ≤ 1) : stepCost P A C j t ≤ C := by
  have hr0 := sub_pos.mpr ht
  have hη := eta_pos
  have hl := lower_pos j
  have hu : 0 < upper (slabWidth A) j := upper_pos (pow_pos hA _) _
  apply le_trans _ (mul_le_of_le_one_right hC hr)
  apply mul_le_of_le_one_right (mul_nonneg hC hr0.le)
  have hnum := neg_nonpos.mpr (mul_nonneg (mul_nonneg hη.le hl.le) hu.le)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hnum hr0.le)

/-- Equation (5.13) with the constant from (5.11) and the same stop and target as (5.3).
The only analytic step supplied from outside this proof is (5.11) at active nodes. -/
theorem upper_on_ball {P : Stop} {A C : ℝ} {u : Velocity}
    (hA : 4 ≤ A) (hC : 0 ≤ C) (hthreshold : 8 * C / δ ≤ η * A) (hP : P.Valid A u)
    (hzero : terminalMass P u A ≤ 1)
    (steps : ∀ j t, Active P u A j t → StepEstimate P u A C j t) :
    (∫⁻ s in Icc 0 (targetTime P A), enstrophy u (P.targetBall A) (-s)) ≤
      (maxSteps A : ℝ≥0∞) * (ENNReal.ofReal (loss A) * ENNReal.ofReal C) := by
  have ha : 2 ≤ A := by linarith
  apply cover ha hP hthreshold hzero
  intro j t hact
  have hest := steps j t hact
  have ht := hact.2.2.1.trans (time_margin ha hP).2.1
  have hr := (hact.gap hP).2
  refine ⟨hest, ?_⟩
  refine (lintegral_mono (fun s ↦ ball_slice u s hA hact.1.le ht hr)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (hest.trans
    (ENNReal.ofReal_le_ofReal (stepCost_le j (by linarith) hC ht hr))) zero_le

end DoubleExp.Restart
