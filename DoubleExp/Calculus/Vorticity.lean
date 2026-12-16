module

public import DoubleExp.Calculus.Momentum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Vorticity transport and stretching from the actual flux equation

The cyclic indices are in `Fin 3`. We isolate the matrix identity before using div u = 0;
this also fixes the sign in the reverse-time equation.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set Real

namespace Rotation

def axial (M : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  M (k + 1) (k + 2) - M (k + 2) (k + 1)

theorem matrix_identity (M : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    (∑ j, M (k + 1) j * M j (k + 2)) - (∑ j, M (k + 2) j * M j (k + 1)) =
      (∑ j, M j j) * axial M k - ∑ j, axial M j * M j k := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, axial] <;> ring

theorem stretch {J : Set ℝ} {u : Velocity} {z : SpaceTime} (k : Fin 3)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) (hz : z ∈ strip J)
    (hdiv : (∑ i, dx i (component u i) z) = 0) :
    shear u (k + 1) (k + 2) z - shear u (k + 2) (k + 1) z =
      -advect (curl u) (component u k) z := by
  let M := fun i j ↦ dx i (component u j) z
  have htr : (∑ j, M j j) = 0 := hdiv
  have hrot : axial M = fun j ↦ component (curl u) j z :=
    funext fun j ↦ (curl_component j hu hz).symm
  have he := matrix_identity M k
  rw [htr, zero_mul, zero_sub, hrot] at he
  exact he

end Rotation

variable {a b : ℝ} {u : Velocity} {p : Pressure} {z : SpaceTime}

theorem vorticity_component (k : Fin 3) (hab : a < b)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b)))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p (strip (Icc a b))) (hns : SolvesOn u p (Icc a b))
    (hz : z ∈ strip (Icc a b)) :
    lap (component (curl u) k) z - dt (Icc a b) (component (curl u) k) z =
      advect u (component (curl u) k) z - advect (curl u) (component u k) z := by
  have ht := uniqueDiffOn_Icc hab
  have hω := curl_component k hu
  have h₁ := smooth_dx (k + 1) isOpen_univ ht (smooth_component (k + 2) hu)
  have h₂ := smooth_dx (k + 2) isOpen_univ ht (smooth_component (k + 1) hu)
  rw [lap_congr hω hz, dt_congr hω hz, advect_congr hω hz,
    lap_sub ht h₁ h₂ hz, dt_sub ht h₁ h₂ hz, advect_sub u h₁ h₂ hz]
  have hpressure := dx_comm (k + 1) (k + 2) isOpen_univ hab hp hz
  have hstretch := Rotation.stretch k hu hz (hns z hz).1
  have hleft := momentum_derivative (k + 1) (k + 2) hab hu hp hns hz
  have hright := momentum_derivative (k + 2) (k + 1) hab hu hp hns hz
  linarith only [hpressure, hstretch, hleft, hright]

def convection (v w : Velocity) (z : SpaceTime) : Space := ∑ j, v z j • dx j w z

theorem convection_component {J : Set ℝ} {v w : Velocity} (k : Fin 3)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (strip J)) (hz : z ∈ strip J) :
    convection v w z k = advect v (component w k) z := by
  change EuclideanSpace.proj k (∑ j, v z j • dx j w z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, dx_component j k hw hz]
  rfl

theorem convection_norm (v w : Velocity) (z : SpaceTime) :
    ‖convection v w z‖ ≤ ‖v z‖ * gradNorm w z := by
  unfold convection
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  rw [EuclideanSpace.norm_eq (v z)]
  exact sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖v z j‖) (fun j ↦ ‖dx j w z‖)

/-- Equation (5.2) before composing with the time reversal. -/
theorem vorticity_equation (hab : a < b)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b)))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p (strip (Icc a b))) (hns : SolvesOn u p (Icc a b))
    (hz : z ∈ strip (Icc a b)) :
    lap (curl u) z - dt (Icc a b) (curl u) z =
      convection u (curl u) z - convection (curl u) u z := by
  have ht := uniqueDiffOn_Icc hab
  have hω := smooth_curl ht hu
  apply PiLp.ext
  intro k
  rw [PiLp.sub_apply, PiLp.sub_apply, ← lap_component k ht hω hz, ← dt_component k ht hω hz,
    convection_component k hω hz, convection_component k hu hz]
  exact vorticity_component k hab hu hp hns hz

theorem vorticity_bound (hab : a < b)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b)))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p (strip (Icc a b))) (hns : SolvesOn u p (Icc a b))
    (hz : z ∈ strip (Icc a b)) :
    ‖lap (curl u) z - dt (Icc a b) (curl u) z‖ ≤
      ‖u z‖ * gradNorm (curl u) z + ‖curl u z‖ * gradNorm u z := by
  rw [vorticity_equation hab hu hp hns hz]
  exact (norm_sub_le _ _).trans (add_le_add (convection_norm _ _ _) (convection_norm _ _ _))

end DoubleExp
