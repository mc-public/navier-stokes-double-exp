module

public import DoubleExp.Weights.Regular
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Pointwise conjugation for the backward heat operator

The identity is proved for every smooth phase. The quadratic restriction is needed
later for the commutator. The operators are those of the frozen Lemma 4.1.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set Real

variable {J : Set ℝ} {g : Scalar} {z : SpaceTime}

def weight (g : Scalar) (z : SpaceTime) : ℝ := exp (g z / 2)

theorem weight_sq (g : Scalar) (z : SpaceTime) : weight g z ^ 2 = exp (g z) := by
  rw [weight, pow_two, ← exp_add, add_halves]

theorem smooth_weight (hg : Smooth J g) : Smooth J (weight g) := (hg.div_const 2).exp

theorem dt_weight (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) :
    dt J (weight g) z = weight g z * (dt J g z / 2) :=
  ((has_dt h.unique hg hz).div_const 2).exp.derivWithin (h.unique _ hz.2)

theorem dx_half (hg : Smooth J g) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (fun q ↦ g q / 2) z = dx i g z / 2 := by
  have hd := (slice_differentiable isOpen_univ hg hz).hasFDerivAt.mul_const (2 : ℝ)⁻¹
  have he := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hd.fderiv
  simpa only [dx, div_eq_mul_inv, smul_apply, smul_eq_mul, mul_comm] using he

theorem dx_weight (hg : Smooth J g) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (weight g) z = weight g z * (dx i g z / 2) := by
  have hd := (slice_differentiable isOpen_univ (hg.div_const 2) hz).hasFDerivAt.exp
  rw [← dx_half hg hz i]
  exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hd.fderiv

theorem dx_dx_weight (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (dx i (weight g)) z = weight g z *
      (dx i (dx i g) z / 2 + ‖dx i g z‖ ^ 2 / 4) := by
  have he : EqOn (dx i (weight g)) (weight g • fun y ↦ dx i g y / 2) (strip J) :=
    fun _ hy ↦ dx_weight hg hy i
  rw [dx_congr isOpen_univ he i hz,
    dx_smul i isOpen_univ (smooth_weight hg) ((h.spatial hg i).div_const 2) hz,
    dx_half (h.spatial hg i) hz i, dx_weight hg hz i, smul_eq_mul, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  ring

theorem lap_weight (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) :
    lap (weight g) z = weight g z * (lap g z / 2 + gradSq g z / 4) := by
  simp only [lap, gradSq, dx_dx_weight h hg hz, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_div]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : SpaceTime → E}

theorem smooth_conjugate (hg : Smooth J g) (hV : Smooth J V) : Smooth J (conjugate g V) :=
  (smooth_weight hg).smul hV

theorem IntervalOK.smooth_drift (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V) :
    Smooth J (drift g V) :=
  ContDiffOn.sum (f := fun i ↦ dx i g • dx i V) fun i _ ↦ (h.spatial hg i).smul (h.spatial hV i)

theorem IntervalOK.smooth_D (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V) :
    Smooth J (D J g V) :=
  ((h.temporal hV).sub (h.smooth_drift hg hV)).sub (((h.laplacian hg).div_const 2).smul hV)

theorem IntervalOK.smooth_A (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V) :
    Smooth J (A J g V) := (h.laplacian hV).neg.add ((h.smooth_q hg).smul hV)

theorem dx_conjugate (hg : Smooth J g) (hV : Smooth J V) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (conjugate g V) z = weight g z • dx i V z +
      (weight g z * (dx i g z / 2)) • V z := by
  change dx i (weight g • V) z = _
  rw [dx_smul i isOpen_univ (smooth_weight hg) hV hz, dx_weight hg hz i]

theorem dt_conjugate (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V)
    (hz : z ∈ strip J) : dt J (conjugate g V) z = weight g z • dt J V z +
      (weight g z * (dt J g z / 2)) • V z := by
  rw [← dt_weight h hg hz]
  exact ((has_dt h.unique (smooth_weight hg) hz).fun_smul (has_dt h.unique hV hz)).derivWithin
    (h.unique _ hz.2)

theorem lap_conjugate (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V)
    (hz : z ∈ strip J) : lap (conjugate g V) z = weight g z • lap V z +
      (weight g z * (lap g z / 2 + gradSq g z / 4)) • V z + weight g z • drift g V z := by
  change lap (weight g • V) z = _
  rw [lap_smul isOpen_univ h.unique (smooth_weight hg) hV hz, lap_weight h hg hz]
  congr 1
  rw [drift, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx_weight hg hz i]
  module

theorem drift_conjugate (hg : Smooth J g) (hV : Smooth J V) (hz : z ∈ strip J) :
    drift g (conjugate g V) z = weight g z • drift g V z +
      (weight g z * (gradSq g z / 2)) • V z := by
  unfold drift gradSq
  rw [Finset.smul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx_conjugate hg hV hz i, Real.norm_eq_abs, sq_abs]
  module

/-- The pointwise identity in the first line of the proof of Lemma 4.1, with the
backward sign convention and with any included time endpoints retained. -/
theorem pointwise (h : IntervalOK J) (hg : Smooth J g) (hV : Smooth J V) (hz : z ∈ strip J) :
    D J g (conjugate g V) z - A J g (conjugate g V) z =
      conjugate g (backwardHeat J V) z := by
  rw [D, A, dt_conjugate h hg hV hz, drift_conjugate hg hV hz, lap_conjugate h hg hV hz, q]
  change _ - (lap g z / 2) • (weight g z • V z) -
    (_ + _ • (weight g z • V z)) = weight g z • (dt J V z + lap V z)
  module

end DoubleExp.Conj
