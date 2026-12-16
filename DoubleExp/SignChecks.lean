module

public import DoubleExp.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! # A sign-sensitive check on the reverse-time operator

The scalar polynomial x₁² − 2s has Laplacian 2 and time derivative −2, including at the
two endpoints. This is a local operator test, not an assertion of transverse integrability.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.SignCheck

open Set

def coord : Space →L[ℝ] ℝ := EuclideanSpace.proj 0

def profile (z : SpaceTime) : ℝ := coord z.1 * coord z.1 - 2 * z.2

theorem time {a b : ℝ} (hab : a < b) (z : SpaceTime) (hs : z.2 ∈ Icc a b) :
    dt (Icc a b) profile z = -2 := by
  have h := ((hasDerivAt_id' z.2).const_mul (2 : ℝ)).const_sub (coord z.1 * coord z.1)
  simpa only [dt, profile, mul_one] using
    h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab z.2 hs)

theorem first (i : Fin 3) : dx i profile = fun z ↦
    (coord z.1 + coord z.1) * coord (EuclideanSpace.single i 1) := by
  funext z
  have h : HasFDerivAt coord coord z.1 := coord.hasFDerivAt
  have hh := (h.mul h).sub_const (2 * z.2)
  have e := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hh.fderiv
  simpa only [dx, profile, Pi.mul_def, add_apply, smul_apply, smul_eq_mul, add_mul] using e

theorem second (i : Fin 3) (z : SpaceTime) :
    dx i (dx i profile) z = (coord (EuclideanSpace.single i 1) +
      coord (EuclideanSpace.single i 1)) * coord (EuclideanSpace.single i 1) := by
  rw [first]
  have h : HasFDerivAt coord coord z.1 := coord.hasFDerivAt
  have hc := hasFDerivAt_const (𝕜 := ℝ) (coord (EuclideanSpace.single i 1)) z.1
  have hh := (h.add h).mul hc
  have e := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hh.fderiv
  simpa only [dx, Pi.mul_def, Pi.add_def, add_apply, smul_zero, zero_add, smul_apply,
    smul_eq_mul, mul_comm] using e

theorem laplacian (z : SpaceTime) : lap profile z = 2 := by
  unfold lap
  simp only [second, Fin.sum_univ_succ]
  change ((1 : ℝ) + 1) * 1 + _ = 2
  norm_num [coord, EuclideanSpace.proj, EuclideanSpace.single, PiLp.single_apply]

theorem backward {a b : ℝ} (hab : a < b) (z : SpaceTime) (hs : z.2 ∈ Icc a b) :
    backwardHeat (Icc a b) profile z = 0 := by
  rw [backwardHeat, time hab z hs, laplacian, neg_add_cancel]

end DoubleExp.SignCheck
