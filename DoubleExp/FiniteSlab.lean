module

public import DoubleExp.Setting

/-! # The finite-slab problem, independent of the Navier–Stokes hypotheses -/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set
open scoped ENNReal

def δ : ℝ := 1 / 2 ^ 40
def η : ℝ := 1 / 2 ^ 32

abbrev Transverse := EuclideanSpace ℝ (Fin 2)

def join (x : ℝ) (ξ : Transverse) : Space := !₂[x, ξ 0, ξ 1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def backwardHeat (I : Set ℝ) (v : SpaceTime → E) (z : SpaceTime) : E :=
  dt I v z + lap v z

/-- The gradient has the sum-of-squares norm, not the operator norm. -/
def gradSq (v : SpaceTime → E) (z : SpaceTime) : ℝ :=
  ∑ j : Fin 3, ‖dx j v z‖ ^ 2

def energy (v : SpaceTime → E) (z : SpaceTime) : ℝ := ‖v z‖ ^ 2 + gradSq v z

def SlabInput (a B : ℝ) (v : SpaceTime → E) : Prop :=
  let J := Icc (0 : ℝ) 1
  let D := slab (a / 2) (2 * B)
  ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J) ∧
  (∀ z ∈ D ×ˢ J, ‖backwardHeat J v z‖ ≤ 10 * (‖v z‖ + Real.sqrt (gradSq v z))) ∧
  (∀ s ∈ J, ∀ x ∈ Ioo (a / 2) (2 * B),
    (∫⁻ ξ : Transverse, ENNReal.ofReal (energy v (join x ξ, s))) ≤ 128) ∧
  (∫⁻ y in D, ENNReal.ofReal (Real.exp (B * y 0) * ‖v (y, 0)‖ ^ 2)) ≤ 1

def SlabOutput (C a b : ℝ) (v : SpaceTime → E) : Prop :=
  (∫⁻ s in Icc 0 (δ / 4), ∫⁻ y in slab (32 * a) (b / 2),
    ENNReal.ofReal (Real.exp (b * y 0 / 16) * energy v (y, s))) ≤
    ENNReal.ofReal (C * Real.exp (-(a * b)))

/-- Proposition 4.3. Real vector fields, no lateral boundary condition, nonzero error. -/
def FiniteSlab : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a B : ℝ) (n : ℕ) (v : SpaceTime → EuclideanSpace ℝ (Fin n)),
    10 ≤ a → 100 * a ≤ η * B → SlabInput a B v → SlabOutput C a (η * B) v

end DoubleExp
