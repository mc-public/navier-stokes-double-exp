module

public import DoubleExp.Selection

/-! # Comparing enstrophy on the same ball and time window (§5) -/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Metric Set Real
open scoped ENNReal

def Stop.target (P : Stop) (A : ℝ) : Space :=
  P.x + EuclideanSpace.single 0 (distanceScale A)

def Stop.targetBall (P : Stop) (A : ℝ) : Set Space :=
  ball (P.target A) (distanceScale A / 2)

def ballMass (u : Velocity) (P : Stop) (A : ℝ) (I : Epoch) : ℝ≥0∞ :=
  ∫⁻ t in I.latter, enstrophy u (P.targetBall A) t

/-- Lemma 5.1, uniform in every witness of the fixed epoch estimates. Neither the point
nor the interval can be reselected by the conclusion. -/
def TargetBallLower : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ C₁ A₀ : ℝ, 0 < C₁ ∧ 2 ≤ A₀ ∧
    ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop) (I : Epoch),
      A₀ ≤ A → OneScale A u p → P.Valid A u → I.Valid P A c C u →
      ENNReal.ofReal (exp (-(C₁ * A ^ 17 * distanceScale A ^ 2))) ≤ ballMass u P A I

def transverseWeight (ξ : Transverse) : ℝ := exp (-Real.sqrt (1 + ‖ξ‖ ^ 2))

/-- Reverse time, with both transverse coordinates translated by the given stop. -/
def Stop.omega (P : Stop) (u : Velocity) (s z : ℝ) (ξ : Transverse) : Space :=
  curl u (P.x + join (4 + z) ξ, -s)

/-- Generic slice functional shared by (5.6), (5.8) and the restart step. -/
def weightedSlice (P : Stop) (u : Velocity) (s lo hi rate : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo lo hi, ∫⁻ ξ : Transverse,
    ENNReal.ofReal (exp (rate * z) * transverseWeight ξ * ‖P.omega u s z ξ‖ ^ 2)

def terminalMass (P : Stop) (u : Velocity) (A : ℝ) : ℝ≥0∞ :=
  weightedSlice P u 0 10 (slabWidth A / 2) (slabWidth A / (2 * P.S))

/-- Lemma 5.2. A strict inequality at the original terminal time, with no assumption
on the size of the terminal trace. -/
def TerminalEnstrophy : Prop :=
  ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop),
    A₀ ≤ A → OneScale A u p → P.Valid A u → 1 < terminalMass P u A

namespace Restart

def lower (j : ℕ) : ℝ := 10 * 2 ^ (6 * j)
def upper (L : ℝ) (j : ℕ) : ℝ := L / 2 ^ (1 + 39 * j)
def maxSteps (A : ℝ) : ℕ := 6 * 2 ^ 43 * ⌈log A / log 2⌉₊
def targetTime (P : Stop) (A : ℝ) : ℝ := P.s + h₀ A / 2

/-- The time is explicit: nodes are selected during the proof, not given in advance. -/
def nodeMass (P : Stop) (u : Velocity) (A : ℝ) (j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  let U := upper (slabWidth A) j
  weightedSlice P u t (lower j) U (U / (P.S - t))

end Restart
end DoubleExp
