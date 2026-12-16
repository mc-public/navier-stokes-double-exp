module

public import DoubleExp.Restart.Section
import Mathlib.Tactic.Linarith

/-! # Feeding a normalized vorticity field into Proposition 4.3

This separates the differential part of the application from the integrations. In
particular the input trace is derived from the actual node mass, not hypothesized again.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Set

def inputRegion (ℓ U ρ : ℝ) : Set SpaceTime :=
  slab (leftParam ℓ ρ / 2) (2 * rightParam U ρ) ×ˢ Icc 0 1

/-- Three local properties to prove by differentiating the rescaling. -/
structure Controls (v : Velocity) (ℓ U ρ : ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) v (inputRegion ℓ U ρ)
  differential : ∀ q ∈ inputRegion ℓ U ρ,
    ‖backwardHeat (Icc 0 1) v q‖ ≤ 10 * (‖v q‖ + gradNorm v q)
  pointwise : ∀ q ∈ inputRegion ℓ U ρ,
    energy v q ≤ 16 * ρ ^ 3 * transverseWeight (ρ • tail q.1)

theorem normalized_input {P : Stop} {u : Velocity} {A t ρ : ℝ} {j : ℕ}
    (ha : 0 < A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (he : ρ ^ 2 = P.S - t)
    (hnode : nodeMass P u A j t ≤ 1)
    (h : Controls (normalized P u t ρ) (lower j) (upper (slabWidth A) j) ρ) :
    SlabInput (leftParam (lower j) ρ) (rightParam (upper (slabWidth A) j) ρ)
      (normalized P u t ρ) := by
  refine ⟨h.smooth, h.differential, ?_, ?_⟩
  · intro θ hθ X hX
    refine section_bound hρ hρ1 _ fun Ξ ↦ ?_
    have hpt := h.pointwise (join X Ξ, θ) ⟨hX, hθ⟩
    simpa only [tail_join] using hpt
  · have hu : 0 < upper (slabWidth A) j := upper_pos (pow_pos ha _) j
    have htrace := input_trace P u t hρ (lower_pos j).le hu.le h.smooth
    conv_rhs at htrace => rw [he]
    exact htrace.trans hnode

/-- The remaining differential input, quantified on the same solution and same stop.
This contains neither an integral estimate nor any terminal smallness beyond `Active`. -/
def NormalizedControls : Prop :=
  ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop),
    2 ≤ A → OneScale A u p → P.Valid A u → ∀ j t, Active P u A j t →
      Controls (normalized P u t (radius P t)) (lower j) (upper (slabWidth A) j) (radius P t)

theorem propagation_of_controls (finite : FiniteSlab) (localBounds : NormalizedControls) :
    Propagation := by
  obtain ⟨C, hC, hfinite⟩ := finite
  refine ⟨C, 2, hC, le_rfl, ?_⟩
  intro A u p P hA data hP j t active
  have ha : 0 < A := by linarith
  obtain ⟨hρ, hρ1, he⟩ := radius_spec hA hP active
  obtain ⟨hleft, hright⟩ := parameters hA active.1.le hρ hρ1
  have h := localBounds A u p P hA data hP j t active
  have hin := normalized_input ha hρ hρ1 he active.2.2.2 h
  have hout := hfinite _ _ 3 _ hleft hright hin
  exact transfer_output ha hρ he h.smooth hout

/-- No step estimate, trace bound, sectional bound or induction is left to assume. -/
theorem terminal_of_controls (epoch : RegularEpoch) (lowerBound : TargetBallLower)
    (finite : FiniteSlab) (localBounds : NormalizedControls) : TerminalEnstrophy :=
  terminal_of_steps epoch lowerBound (propagation_of_controls finite localBounds)

end DoubleExp.Restart
