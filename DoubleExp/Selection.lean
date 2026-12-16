module

public import DoubleExp.Local
public import DoubleExp.Targets

/-! # The stopping point and the common regular epoch (§3)

Witnesses are data. Their properties are separate predicates, so there is no choice of
a new point when passing between two claims. All times in the epoch are physical times.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Metric Set
open scoped ENNReal

def density (u : Velocity) (p : Pressure) (z : SpaceTime) : ℝ :=
  ‖u z‖ ^ 3 + |p z| ^ (3 / 2 : ℝ)

def cylinderMass (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ) : ℝ≥0∞ :=
  (∫⁻ z in cylinder y b r, ENNReal.ofReal (density u p z)) / ENNReal.ofReal (r ^ 2)

def h₀ (A : ℝ) : ℝ := 1 / A ^ 5
def distanceScale (A : ℝ) : ℝ := A ^ (D₀ + 150)
def slabWidth (A : ℝ) : ℝ := A ^ F₀

/-- All the one-scale assumptions, except the threshold on A. -/
def OneScale (A : ℝ) (u : Velocity) (p : Pressure) : Prop :=
  ClassicalOn u p (Icc (-2) 0) ∧ CriticalBound u (Icc (-2) 0) A ∧ 2 ≤ ‖u (0, 0)‖

/-- The first two coordinates of this record are reverse time and position; S is the
right endpoint of the interval of regularity in reverse time. -/
structure Stop where
  s : ℝ
  x : Space
  S : ℝ

def Bad (u : Velocity) (s : ℝ) (x : Space) : Prop := 1 < scaledSize u 1 (x, -s)

def Stop.Clear (P : Stop) (A : ℝ) (u : Velocity) : Prop :=
  ∀ s ∈ Icc 0 P.S, ∀ x : Space, x 0 - P.x 0 ∈ Icc 4 (4 + slabWidth A) →
    scaledSize u 1 (x, -s) ≤ 1

/-- No bound on the transverse position. The upper displacement budget is used only
when placing the final mass inside the slab of Proposition 1.3. -/
def Stop.Valid (P : Stop) (A : ℝ) (u : Velocity) : Prop :=
  0 ≤ P.s ∧ P.s ≤ P.S - h₀ A ∧ P.S ≤ 1 ∧ Bad u P.s P.x ∧ P.Clear A u

def Stop.Placed (P : Stop) (A C₀ : ℝ) : Prop :=
  0 ≤ P.x 0 ∧ P.x 0 ≤ (⌈C₀ * A ^ 3⌉₊ : ℝ) * (4 + slabWidth A)

/-- Lemma 3.1, including the closed faces of the adjacent slab. -/
def StoppingPoint : Prop :=
  ∃ C₀ A₀ : ℝ, 0 < C₀ ∧ 2 ≤ A₀ ∧
    ∀ (A : ℝ) (u : Velocity) (p : Pressure), A₀ ≤ A → OneScale A u p →
      ∃ P : Stop, P.Valid A u ∧ P.Placed A C₀

def Stop.offsets (P : Stop) (A : ℝ) : Set ℝ :=
  Icc (-P.s - h₀ A / 2) (-P.s - h₀ A / 4)

def enstrophy (u : Velocity) (D : Set Space) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (‖curl u (x, t)‖ ^ 2)

def Stop.Seeded (P : Stop) (A : ℝ) (u : Velocity) : Prop :=
  ∀ h ∈ Icc (h₀ A / 4) (h₀ A / 2),
    ENNReal.ofReal (1 / (A ^ 120 * Real.sqrt h)) <
      enstrophy u (ball P.x (A ^ 140 * Real.sqrt h)) (-P.s - h)

/-- Lemma 3.2. The concentration inequality is strict, for every allowed h. -/
def BackwardConcentration : Prop :=
  ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop),
    A₀ ≤ A → OneScale A u p → P.Valid A u → P.Seeded A u

structure Epoch where
  lo : ℝ
  hi : ℝ

def Epoch.times (I : Epoch) : Set ℝ := Icc I.lo I.hi
def Epoch.length (I : Epoch) : ℝ := I.hi - I.lo
def Epoch.latter (I : Epoch) : Set ℝ := Icc (I.hi - I.length / 2) I.hi

/-- The two length constants and the regularity bounds are fixed before the solution.
The same upper constant can be used by taking the maximum of the four upper constants. -/
def Epoch.Valid (I : Epoch) (P : Stop) (A c C : ℝ) (u : Velocity) : Prop :=
  I.times ⊆ P.offsets A ∧ c / A ^ 15 ≤ I.length ∧ I.length ≤ C / A ^ 15 ∧
  ∀ z ∈ strip I.times,
    ‖u z‖ ≤ C * A ^ (15 / 2 : ℝ) ∧ gradNorm u z + ‖curl u z‖ ≤ C * A ^ 15 ∧
    gradNorm (curl u) z ≤ C * A ^ (45 / 2 : ℝ)

/-- Lemma 3.3. A single closed epoch works for every point in space. -/
def RegularEpoch : Prop :=
  ∃ c C A₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ A₀ ∧
    ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop),
      A₀ ≤ A → OneScale A u p → P.Valid A u → ∃ I : Epoch, I.Valid P A c C u

end DoubleExp
