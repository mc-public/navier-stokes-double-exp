module

public import DoubleExp.Setting

/-! # Open targets from §§1, 6 and Appendix B

These are propositions, not proofs or axioms. Quantitative norms and nonnegative integrals
stay in `ℝ≥0∞` throughout so that infinity never becomes zero by `toReal`.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

def D₀ : ℕ := 2 ^ 52
def F₀ : ℕ := 2 * D₀ + 175
def P₀ : ℕ := F₀ + 5
def Q₀ : ℕ := 2 * F₀ + 7

def preciseBound (A : ℝ) : ℝ :=
  2 * Real.sqrt 2 * exp ((P₀ : ℝ) * A ^ 3 * log A * exp (A ^ Q₀))

/-- Theorem 1.1, including the coefficient one inside the inner exponential in (1.4). -/
def Regularity : Prop :=
  ∃ A₀ C : ℝ, 2 ≤ A₀ ∧ 2 ≤ C ∧
    ∀ (T A : ℝ) (u : Velocity) (p : Pressure), 0 < T → 2 ≤ A →
      ClassicalOn u p (Icc 0 T) → CriticalBound u (Icc 0 T) A →
      let value := ENNReal.ofReal (Real.sqrt T) * sliceNorm u ⊤ T
      value ≤ ENNReal.ofReal (exp (exp (C * A ^ Q₀))) ∧
        (A₀ ≤ A → value ≤ ENNReal.ofReal (preciseBound A))

def logScale (T t : ℝ) : ℝ := log (log (exp (exp 1) + T / (T - t)))

def growthRatio (u : Velocity) (T γ t : ℝ) : ℝ≥0∞ :=
  sliceNorm u 3 t / ENNReal.ofReal (logScale T t ^ γ)

/-- Theorem 1.2. Both assertions use the left filter, including the infinite limsup. -/
def Blowup : Prop :=
  ∀ (T : ℝ) (u : Velocity) (p : Pressure), 0 < T →
    ClassicalOn u p (Ico 0 T) → ¬ ExtendsPast u p T →
    1 ≤ limsup (growthRatio u T (1 / (Q₀ : ℝ))) (𝓝[<] T) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 / (Q₀ : ℝ) → limsup (growthRatio u T γ) (𝓝[<] T) = ⊤

/-- Proposition 1.3. The final time and the first direction are fixed. -/
def SlabMass : Prop :=
  ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ (A : ℝ) (u : Velocity) (p : Pressure), A₀ ≤ A →
    ClassicalOn u p (Icc (-2) 0) → CriticalBound u (Icc (-2) 0) A →
    2 ≤ ‖u (0, 0)‖ → ENNReal.ofReal (exp (-(A ^ Q₀))) ≤
      ∫⁻ x in slab 1 (A ^ P₀), ENNReal.ofReal (‖u (x, 0)‖ ^ 3)

/-- Proposition B.1. The hypothesis is an integral on the original half-open interval. -/
def Continuation : Prop :=
  ∀ (T : ℝ) (u : Velocity) (p : Pressure), 0 < T → ClassicalOn u p (Ico 0 T) →
    (∫⁻ t in Ico 0 T, (sliceNorm u ⊤ t) ^ 2) < ⊤ → ExtendsPast u p T

end DoubleExp
