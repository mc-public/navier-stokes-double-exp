module

public import PoolProbe.VelocityDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Second heat representation with the full pressure tensor

Reunite the two pressure pieces at the level of the localized equation. The
product rule cancels the old force term against the added diagonal flux and
leaves only a cutoff derivative times pressure in the zero-order source.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Conj Conj.Cut Smallness Elliptic Energy

def diagonal (q : ScalarField) (i j : Fin 3) : ScalarField := if j = i then q else 0

def fullPrincipal (u : Velocity) (p : Pressure) (i j : Fin 3) : ScalarField :=
  -(velocityCut * (tensor u i j + diagonal p i j))
def fullFlux (u : Velocity) (p : Pressure) (i j : Fin 3) : ScalarField :=
  fluxSource velocityCut u p i j - diagonal (velocityCut * regularPart p) i j
def fullRim (u : Velocity) (p : Pressure) (i : Fin 3) : ScalarField :=
  rimSource u p i + dx i velocityCut * regularPart p

variable {u : Velocity} {p : Pressure}

theorem diagonal_test {q : ScalarField} (hq : Test univ q) (i j : Fin 3) :
    Test univ (diagonal q i j) := by
  unfold diagonal
  split
  · exact hq
  · exact ⟨contDiffOn_const, ∅, isCompact_empty, fun _ _ _ _ ↦ rfl⟩

theorem diagonal_dx (q : ScalarField) (i : Fin 3) (z : SpaceTime) :
    ∑ j, dx j (diagonal q i j) z = dx i q z := by
  have he (j : Fin 3) : dx j (diagonal q i j) z = if j = i then dx i q z else 0 := by
    unfold diagonal
    split <;> rename_i h
    · subst j; rfl
    · simp [dx]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem fullFlux_test (h : Core u p) (i j : Fin 3) : Test univ (fullFlux u p i j) :=
  (flux_test h velocityCut_test.toTest i j).sub
    (diagonal_test (test_mul velocityCut_test.toTest (regular_smooth h.pressure).contDiffOn) i j)

theorem fullRim_test (h : Core u p) (i : Fin 3) : Test univ (fullRim u p i) :=
  (rimSource_test h i).add (test_mul (velocityCut_test.toTest.dx univ_interval i)
    (regular_smooth h.pressure).contDiffOn)

theorem fullPrincipal_test (h : Core u p) (i j : Fin 3) : Test univ (fullPrincipal u p i j) := by
  refine (test_mul velocityCut_test.toTest ((tensor_smooth h.vel i j).add ?_)).neg
  unfold diagonal
  split
  · exact h.pres
  · exact contDiffOn_const

theorem fullFlux_eq (u : Velocity) (p : Pressure) (i j : Fin 3) :
    fullFlux u p i j = fullPrincipal u p i j + rimFlux u i j := by
  funext z
  by_cases hij : j = i <;>
    (simp only [fullFlux, fullPrincipal, rimFlux, fluxSource, stress, diagonal, hij, ite_true,
      ite_false, quadraticPart, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; ring)

theorem fullRim_eq (u : Velocity) (p : Pressure) (i : Fin 3) (z : SpaceTime) :
    fullRim u p i z = (∑ j, dx j velocityCut z * (tensor u i j + diagonal p i j) z) +
      (dt univ velocityCut z + lap velocityCut z) * component u i z := by
  simp only [fullRim, rimSource, Pi.add_apply, Pi.mul_apply, stress, diagonal, mul_add,
    Finset.sum_add_distrib]
  have he (q : ScalarField) : (∑ j, dx j velocityCut z * (if j = i then q else 0 : ScalarField) z) =
      dx i velocityCut z * q z := by
    have hh (j : Fin 3) : dx j velocityCut z * (if j = i then q else 0 : ScalarField) z =
        if j = i then dx i velocityCut z * q z else 0 := by
      split <;> rename_i hj
      · subst j; simp
      · simp
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he, he, quadraticPart, Pi.sub_apply]
  ring

theorem full_equation (h : Core u p) (i : Fin 3) (z : SpaceTime) (ht : z.2 ∈ times 1) :
    forward (velocityCut * component u i) z =
      (∑ j, dx j (fullFlux u p i j) z) + fullRim u p i z := by
  have hv := velocityCut_test.toTest
  have hd (j : Fin 3) : dx j (fullFlux u p i j) z =
      dx j (fluxSource velocityCut u p i j) z -
        dx j (diagonal (velocityCut * regularPart p) i j) z :=
    dx_sub j (flux_test h hv i j).smooth (diagonal_test (test_mul hv
      (regular_smooth h.pressure).contDiffOn) i j).smooth (whole z)
  rw [cutoff_equation h velocityCut_test i z ht]
  simp only [hd, Finset.sum_sub_distrib, diagonal_dx, errorSource, fullRim, rimSource, Pi.add_apply,
    Pi.mul_apply, Pi.sub_apply]
  rw [dx_mul i hv.smooth (regular_smooth h.pressure).contDiffOn (whole z)]
  ring

theorem full_representation (h : Core u p) (i : Fin 3) : u (0, 0) i =
    (∑ j, conv (lag (dKernel j)) (timeWindow (fullPrincipal u p i j)) 0) +
    (∑ j, conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) 0) +
    conv (lag kernel) (timeWindow (fullRim u p i)) 0 := by
  have hv := test_mul velocityCut_test.toTest (smooth_component i h.vel)
  have he := flux_representation hv (fullFlux_test h i) (fullRim_test h i)
    (by norm_num : (-1 : ℝ) < 0) (0 : Space) (fun y ↦ by simp [velocityCut_bottom])
    (fun s hs y ↦ full_equation h i (y, s) (unit_times.symm ▸ hs))
  have hφ : velocityCut (0, 0) = 1 :=
    velocityCut_one (mem_closedBall_self (by norm_num)) ⟨by norm_num, le_rfl⟩
  rw [Pi.mul_apply, hφ, one_mul] at he
  simp_rw [← flux_convolution (fullFlux_test h i _) _ (by norm_num : (-1 : ℝ) ≤ 0) le_rfl 0,
    ← source_convolution (fullRim_test h i) (by norm_num : (-1 : ℝ) ≤ 0) le_rfl 0, fullFlux_eq,
    lag_window_add (fullPrincipal_test h i _) (rimFlux_test h i _)
      (causal_derivative_integrable _) _,
    Finset.sum_add_distrib] at he
  exact he

end DoubleExp.Pool.HeatKernel
