module

public import DoubleExp.Mass.Test
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial integration by parts for the terminal weighted curl

We use the whole-space integration-by-parts theorem with the three product
integrability hypotheses proved in `Mass.Test`. Thus no boundary term at transverse
infinity is postulated. The six signed scalar contributions are estimated separately.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Set Real MeasureTheory

variable {L D : ℝ} {v : Velocity}

def entry (L : ℝ) (v : Velocity) (k i j : Fin 3) (y : Space) :=
  test L v k (y, 0) * dx i (component v j) (y, 0)

def summand (L : ℝ) (v : Velocity) (k : Fin 3) (y : Space) :=
  entry L v k (k + 1) (k + 2) y - entry L v k (k + 2) (k + 1) y

def factor (D : ℝ) := 6 * (D + 2)

theorem parts (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v) (k i j : Fin 3) :
    (∫ y, entry L v k i j y) =
      -∫ y : Space, dx i (test L v k) (y, 0) * component v j (y, 0) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun y : Space ↦ test L v k (y, 0)) (g := fun y ↦ component v j (y, 0))
    (v := EuclideanSpace.single i 1)
    (dx_pair_integrable hD hl hv k i j) (pair_dx_integrable hl hv k i j)
    (pair_integrable hl hv k j)
    (fun y _ ↦ slice_differentiable isOpen_univ (test_smooth hv k) (at_zero y))
    (fun y _ ↦ slice_differentiable isOpen_univ (smooth_component j hv.smooth) (at_zero y))

theorem entry_bound (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v) (k i j : Fin 3) :
    |∫ y, entry L v k i j y| ≤ (D + 2) * firstMoment L v := by
  rw [parts hD hl hv, abs_neg, ← Real.norm_eq_abs, firstMoment, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((first_integrable hl hv).const_mul (D + 2))
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  have hd := hD.1
  exact mul_le_mul (test_derivative hD hl hv i k y) (component_bound v j y)
    (abs_nonneg _) (mul_nonneg (by positivity) (majorant_nonneg _ _))

theorem summand_integrable (hl : 32 ≤ L) (hv : Clear L v) (k : Fin 3) :
    Integrable (summand L v k) volume :=
  (pair_dx_integrable hl hv k (k + 1) (k + 2)).sub (pair_dx_integrable hl hv k (k + 2) (k + 1))

theorem summand_bound (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v) (k : Fin 3) :
    (∫ y, summand L v k y) ≤ 2 * ((D + 2) * firstMoment L v) := by
  have hi (i j : Fin 3) : Integrable (entry L v k i j) volume := pair_dx_integrable hl hv k i j
  have h₁ := (abs_le.mp (entry_bound hD hl hv k (k + 1) (k + 2))).2
  have h₂ := (abs_le.mp (entry_bound hD hl hv k (k + 2) (k + 1))).1
  unfold summand
  rw [integral_sub (hi _ _) (hi _ _)]
  linarith only [h₁, h₂]

theorem curl_sum (hv : Clear L v) (y : Space) :
    curlDensity L v y = ∑ k : Fin 3, summand L v k y := by
  rw [curlDensity, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [summand, entry, entry, ← mul_sub]
  have he := curl_component k hv.smooth (at_zero y)
  rw [Pi.sub_apply] at he
  rw [← he, test, Pi.mul_apply, mul_assoc, ← pow_two]
  rfl

theorem curl_bound (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v) :
    curlMass L v ≤ factor D * firstMoment L v := by
  have he : curlDensity L v = fun y ↦ ∑ k : Fin 3, summand L v k y := funext (curl_sum hv)
  rw [curlMass, he, integral_finsetSum _ (fun k _ ↦ summand_integrable hl hv k)]
  refine (Finset.sum_le_sum (fun k _ ↦ summand_bound hD hl hv k)).trans_eq ?_
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, factor]
  ring

end DoubleExp.Mass
