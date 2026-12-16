module

public import DoubleExp.FiniteSlab
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Conjugation on a time interval (Lemma 4.1)

Only space is cut off. At an included endpoint we take all time derivatives within the
same nondegenerate interval. The commutator below is the difference of two compositions,
not a definition by either of the two formulas to be proved.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set

namespace Conj

abbrev Scalar := SpaceTime → ℝ

/-- All degree-at-most-two phases, including mixed spatial terms. Coefficients are
smooth on J, not necessarily on the whole line. There is no bound on their sizes. -/
def Quadratic (J : Set ℝ) (g : Scalar) : Prop :=
  ∃ (a : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ → ℝ),
    ContDiffOn ℝ (⊤ : ℕ∞) a J ∧ (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (b i) J) ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (c i j) J) ∧
    ∀ s ∈ J, ∀ y : Space,
      g (y, s) = a s + (∑ i, b i s * y i) + ∑ i, ∑ j, c i j s * y i * y j

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SpatialSupport (J : Set ℝ) (V : SpaceTime → E) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ ∀ s ∈ J, ∀ y ∉ K, V (y, s) = 0

def conjugate (g : Scalar) (V : SpaceTime → E) (z : SpaceTime) : E :=
  Real.exp (g z / 2) • V z

def q (J : Set ℝ) (g : Scalar) (z : SpaceTime) : ℝ :=
  dt J g z / 2 - gradSq g z / 4

def F (J : Set ℝ) (g : Scalar) (z : SpaceTime) : ℝ :=
  dt J g z - lap g z - gradSq g z

def drift (g : Scalar) (f : SpaceTime → E) (z : SpaceTime) : E :=
  ∑ i : Fin 3, dx i g z • dx i f z

def D (J : Set ℝ) (g : Scalar) (f : SpaceTime → E) (z : SpaceTime) : E :=
  dt J f z - drift g f z - (lap g z / 2) • f z

def A (J : Set ℝ) (g : Scalar) (f : SpaceTime → E) (z : SpaceTime) : E :=
  -lap f z + q J g z • f z

def commutator (J : Set ℝ) (g : Scalar) (f : SpaceTime → E) : SpaceTime → E :=
  D J g (A J g f) - A J g (D J g f)

def pairing (f h : SpaceTime → E) (s : ℝ) : ℝ :=
  ∫ y : Space, inner ℝ (f (y, s)) (h (y, s))

def square (f : SpaceTime → E) (s : ℝ) : ℝ := ∫ y : Space, ‖f (y, s)‖ ^ 2

def hessianTerm (g : Scalar) (f : SpaceTime → E) (z : SpaceTime) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, 2 * dx i (dx j g) z * inner ℝ (dx i f z) (dx j f z)

def energyForm (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) (s : ℝ) : ℝ :=
  ∫ y : Space, Real.exp (g (y, s)) *
    (gradSq V (y, s) + F J g (y, s) / 2 * ‖V (y, s)‖ ^ 2)

def firstForm (J : Set ℝ) (g : Scalar) (f : SpaceTime → E) (s : ℝ) : ℝ :=
  ∫ y : Space, hessianTerm g f (y, s) +
    (dt J (q J g) (y, s) - drift g (q J g) (y, s)) * ‖f (y, s)‖ ^ 2

def secondForm (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) (s : ℝ) : ℝ :=
  ∫ y : Space, Real.exp (g (y, s)) *
    (hessianTerm g V (y, s) + backwardHeat J (F J g) (y, s) / 2 * ‖V (y, s)‖ ^ 2)

/-- The energy formula, its actual derivative and both commutator representations. -/
def IdentityAt (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) (s : ℝ) : Prop :=
  let f := conjugate g V
  let E₀ := pairing (A J g f) f
  let comm := pairing (commutator J g f) f s
  E₀ s = energyForm J g V s ∧
  HasDerivWithinAt E₀ (comm + square (D J g f + A J g f) s / 2 -
    square (conjugate g (backwardHeat J V)) s / 2) J s ∧
  comm = firstForm J g f s ∧ comm = secondForm J g V s

end Conj

/-- Lemma 4.1, simultaneously for all finite component counts and time intervals. -/
def ConjugationIdentity : Prop :=
  ∀ (n : ℕ) (J : Set ℝ) (g : Conj.Scalar) (V : SpaceTime → EuclideanSpace ℝ (Fin n)),
    OrdConnected J → J.Nontrivial → ContDiffOn ℝ (⊤ : ℕ∞) V (strip J) →
    Conj.SpatialSupport J V → Conj.Quadratic J g → ∀ s ∈ J, Conj.IdentityAt J g V s

end DoubleExp
