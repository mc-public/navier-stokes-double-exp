module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-! # Whole-space conventions and the equation in §1

Space precedes time, as in PaperLib. Fields are total functions; their values outside the
specified time interval are immaterial. In particular no extension across a closed endpoint
is used to define the time derivative.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev SpaceTime := Space × ℝ
abbrev Velocity := SpaceTime → Space
abbrev Pressure := SpaceTime → ℝ

def slab (a b : ℝ) : Set Space := {x | a < x 0 ∧ x 0 < b}

def strip (I : Set ℝ) : Set SpaceTime := univ ×ˢ I

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial derivatives are taken on a time slice, even at a time endpoint. -/
def dx (j : Fin 3) (f : SpaceTime → E) (z : SpaceTime) : E :=
  fderiv ℝ (fun x ↦ f (x, z.2)) z.1 (EuclideanSpace.single j 1)

def dt (I : Set ℝ) (f : SpaceTime → E) (z : SpaceTime) : E :=
  derivWithin (fun t ↦ f (z.1, t)) I z.2

def lap (f : SpaceTime → E) (z : SpaceTime) : E :=
  ∑ j : Fin 3, dx j (dx j f) z

/-- The equation (1.1) in flux form. No use of incompressibility to change the flux. -/
def SolvesOn (u : Velocity) (p : Pressure) (I : Set ℝ) : Prop :=
  ∀ z ∈ strip I,
    (∑ j : Fin 3, dx j (fun w ↦ u w j) z) = 0 ∧
    ∀ i : Fin 3, dt I (fun w ↦ u w i) z - lap (fun w ↦ u w i) z +
      (∑ j : Fin 3, dx j (fun w ↦ u w i * u w j) z) + dx i p z = 0

/-- All space-time derivatives, including order zero, on one closed interval.
Only finiteness is required. Each order has its own essential bound. -/
def SmoothL2 (f : SpaceTime → E) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (strip I) ∧
  ∀ n : ℕ, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ᵐ t ∂(volume.restrict I),
    eLpNorm (fun x : Space ↦ iteratedFDerivWithin ℝ n f (strip I) (x, t)) 2 volume ≤ K

/-- Used only on nondegenerate intervals. In particular `Ico 0 T` does not contain `T`. -/
def ClassicalOn (u : Velocity) (p : Pressure) (I : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Icc a b ⊆ I →
    SmoothL2 u (Icc a b) ∧ SmoothL2 p (Icc a b) ∧ SolvesOn u p (Icc a b)

def sliceNorm (u : Velocity) (q : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x : Space ↦ u (x, t)) q volume

/-- A uniform bound at every time, not an essential supremum in time. -/
def CriticalBound (u : Velocity) (I : Set ℝ) (A : ℝ) : Prop :=
  ∀ t ∈ I, sliceNorm u 3 t ≤ ENNReal.ofReal A

/-- Extension of the pair, not just agreement of weak representatives almost everywhere. -/
def ExtendsPast (u : Velocity) (p : Pressure) (T : ℝ) : Prop :=
  ∃ S : ℝ, T < S ∧ ∃ v : Velocity, ∃ q : Pressure,
    ClassicalOn v q (Ico 0 S) ∧ EqOn v u (strip (Ico 0 T)) ∧ EqOn q p (strip (Ico 0 T))

end DoubleExp
