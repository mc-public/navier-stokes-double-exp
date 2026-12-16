module

public import DoubleExp.FiniteSlab

/-! # The two spatial geometries of Lemma 4.2

The gradient and backward heat operator are always three-dimensional. Only the weight,
the region, and the sectional control distinguish the two cases.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set Real
open scoped ENNReal

inductive Geometry where
  | axial
  | radial

def Geometry.radius : Geometry → Space → ℝ
  | .axial => fun y ↦ |y 0|
  | .radial => fun y ↦ ‖y‖

def Geometry.region (m : Geometry) (r : ℝ) : Set Space := {y | m.radius y < r}

def Geometry.gauss (m : Geometry) (s : ℝ) (y : Space) : ℝ :=
  exp (-(m.radius y ^ 2) / (4 * s))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration over the zero-dimensional transverse space is evaluation, not zero. -/
def SectionBound (m : Geometry) (r M : ℝ) (w : SpaceTime → E) (s : ℝ) : Prop :=
  match m with
  | .axial => ∀ x : ℝ, |x| < r →
      (∫⁻ ξ : Transverse, ENNReal.ofReal (energy w (join x ξ, s))) ≤ ENNReal.ofReal (M ^ 2)
  | .radial => ∀ y : Space, ‖y‖ < r → energy w (y, s) ≤ M ^ 2

def GaussianInput (m : Geometry) (r M : ℝ) (w : SpaceTime → E) : Prop :=
  let J := Icc (0 : ℝ) 100
  let Q := m.region r ×ˢ J
  ContDiffOn ℝ (⊤ : ℕ∞) w Q ∧
  (∀ z ∈ Q, ‖backwardHeat J w z‖ ≤ (1 / 1000) * (‖w z‖ + Real.sqrt (gradSq w z))) ∧
  ∀ s ∈ J, SectionBound m r M w s

def gaussianBulk (m : Geometry) (r : ℝ) (w : SpaceTime → E) : ℝ≥0∞ :=
  ∫⁻ s in Icc (1 : ℝ) 2, ∫⁻ y in m.region (r / 2),
    ENNReal.ofReal (m.gauss s y * energy w (y, s))

def gaussianTrace (m : Geometry) (r σ : ℝ) (w : SpaceTime → E) : ℝ≥0∞ :=
  ∫⁻ y in m.region r, ENNReal.ofReal (m.gauss σ y * ‖w (y, 0)‖ ^ 2)

/-- Lemma 4.2. The absolute constant is chosen before the geometry and all scales. -/
def DecayingGaussian : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : Geometry) (r σ M : ℝ) (n : ℕ)
    (w : SpaceTime → EuclideanSpace ℝ (Fin n)), 100 ≤ r → 0 < σ → σ ≤ 1 →
    GaussianInput m r M w →
    gaussianBulk m r w ≤ ENNReal.ofReal (C * M ^ 2 * exp (-(r ^ 2) / 800)) +
      ENNReal.ofReal (C * exp (r ^ 2 * log (exp 1 / σ))) * gaussianTrace m r σ w

end DoubleExp
