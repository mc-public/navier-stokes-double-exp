module

public import DoubleExp.FiniteSlab
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Local cylinders and the linear smallness conclusion of Lemma 2.1

There is no global energy or pressure normalization assumption on a local solution.
We subtract a different pressure mean on each slice. Only the optional top-face conclusion
requires smoothness at the top, not at the lateral or bottom boundary.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Metric Set
open scoped ENNReal

def curl (u : Velocity) (z : SpaceTime) : Space :=
  !₂[dx 1 u z 2 - dx 2 u z 1, dx 2 u z 0 - dx 0 u z 2, dx 0 u z 1 - dx 1 u z 0]

def gradNorm (u : Velocity) (z : SpaceTime) : ℝ := Real.sqrt (gradSq u z)

/-- The quantity in (2.1), with the *outer* radius used in all three factors. -/
def scaledSize (u : Velocity) (r : ℝ) (z : SpaceTime) : ℝ :=
  r * ‖u z‖ + r ^ 2 * (gradNorm u z + ‖curl u z‖) + r ^ 3 * gradNorm (curl u) z

def cylinder (y : Space) (b r : ℝ) : Set SpaceTime :=
  ball y r ×ˢ Ioo (b - r ^ 2) b

def topCylinder (y : Space) (b r : ℝ) : Set SpaceTime :=
  ball y r ×ˢ Ioc (b - r ^ 2) b

def LocalSolution (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ) : Prop :=
  let Q := cylinder y b r
  ContDiffOn ℝ (⊤ : ℕ∞) u Q ∧ ContDiffOn ℝ (⊤ : ℕ∞) p Q ∧
  ∀ z ∈ Q,
    (∑ j : Fin 3, dx j (fun w ↦ u w j) z) = 0 ∧
    ∀ i : Fin 3, dt (Ioo (b - r ^ 2) b) (fun w ↦ u w i) z - lap (fun w ↦ u w i) z +
      (∑ j : Fin 3, dx j (fun w ↦ u w i * u w j) z) + dx i p z = 0

def SmoothToTop (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) u (topCylinder y b r) ∧ ContDiffOn ℝ (⊤ : ℕ∞) p (topCylinder y b r)

def pressureMean (p : Pressure) (y : Space) (r t : ℝ) : ℝ :=
  (∫ x in ball y r, p (x, t)) / volume.real (ball y r)

def localVelocity (u : Velocity) (y : Space) (b r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (-(2 / 3 : ℝ))) * eLpNorm u 3 (volume.restrict (cylinder y b r))

def pressureOscillation (p : Pressure) (y : Space) (b r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (-(4 / 3 : ℝ))) *
    eLpNorm (fun z ↦ p z - pressureMean p y r z.2) (3 / 2) (volume.restrict (cylinder y b r))

def localSize (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ) : ℝ≥0∞ :=
  localVelocity u y b r + pressureOscillation p y b r

/-- Lemma 2.1. The same constant controls both the open cylinder and the conditional top.
Finiteness of the oscillation forces integrability of the centered pressure on almost every
slice, hence of the pressure itself on those finite-volume balls. -/
def LocalSmallness : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ), 0 < r →
      LocalSolution u p y b r → localSize u p y b r ≤ ENNReal.ofReal ε →
      let bound := ENNReal.ofReal C * localSize u p y b r
      (∀ z ∈ cylinder y b (r / 4), ENNReal.ofReal (scaledSize u r z) ≤ bound) ∧
      (SmoothToTop u p y b r →
        ∀ x ∈ ball y (r / 4), ENNReal.ofReal (scaledSize u r (x, b)) ≤ bound)

end DoubleExp
