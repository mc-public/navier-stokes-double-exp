module

public import DoubleExp.Weights.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Module

/-! # Operator rules on a strip, valid also at the time faces -/

public section
noncomputable section
namespace DoubleExp.Conj

open Set

variable {J : Set ℝ} {z : SpaceTime} {a g : Scalar}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f v : SpaceTime → E}

theorem space_sub (hf : Smooth J f) (hv : Smooth J v) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (f - v) z = dx i f z - dx i v z := by
  have he := (slice_differentiable isOpen_univ hf hz).hasFDerivAt.fun_sub
    (slice_differentiable isOpen_univ hv hz).hasFDerivAt
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) he.fderiv

theorem time_sub (h : IntervalOK J) (hf : Smooth J f) (hv : Smooth J v) (hz : z ∈ strip J) :
    dt J (f - v) z = dt J f z - dt J v z :=
  ((has_dt h.unique hf hz).fun_sub (has_dt h.unique hv hz)).derivWithin (h.unique _ hz.2)

theorem time_smul (h : IntervalOK J) (ha : Smooth J a) (hf : Smooth J f) (hz : z ∈ strip J) :
    dt J (a • f) z = a z • dt J f z + dt J a z • f z :=
  ((has_dt h.unique ha hz).fun_smul (has_dt h.unique hf hz)).derivWithin (h.unique _ hz.2)

theorem lap_difference (h : IntervalOK J) (hf : Smooth J f) (hv : Smooth J v)
    (hz : z ∈ strip J) : lap (f - v) z = lap f z - lap v z := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx i (f - v)) (dx i f - dx i v) (strip J) :=
    fun _ hy ↦ space_sub hf hv hy i
  rw [dx_congr isOpen_univ he i hz]
  exact space_sub (h.spatial hf i) (h.spatial hv i) hz i

theorem space_sum (W : Fin 3 → SpaceTime → E) (hw : ∀ j, Smooth J (W j))
    (hz : z ∈ strip J) (i : Fin 3) : dx i (fun y ↦ ∑ j, W j y) z = ∑ j, dx i (W j) z := by
  have he := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun j x ↦ W j (x, z.2)) (fun j _ ↦
      (slice_differentiable isOpen_univ (hw j) hz).hasFDerivAt)
  have hv := congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) he.fderiv
  rw [sum_apply] at hv
  exact hv

theorem time_sum (h : IntervalOK J) (W : Fin 3 → SpaceTime → E) (hw : ∀ j, Smooth J (W j))
    (hz : z ∈ strip J) : dt J (fun y ↦ ∑ j, W j y) z = ∑ j, dt J (W j) z := by
  have he := HasDerivWithinAt.fun_sum (u := Finset.univ) (A := fun j t ↦ W j (z.1, t))
    (A' := fun j ↦ dt J (W j) z) (fun j _ ↦ has_dt h.unique (hw j) hz)
  exact he.derivWithin (h.unique _ hz.2)

theorem lap_sum (h : IntervalOK J) (W : Fin 3 → SpaceTime → E) (hw : ∀ j, Smooth J (W j))
    (hz : z ∈ strip J) : lap (fun y ↦ ∑ j, W j y) z = ∑ j, lap (W j) z := by
  unfold lap
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx i (fun y ↦ ∑ j, W j y)) (fun y ↦ ∑ j, dx i (W j) y) (strip J) :=
    fun _ hy ↦ space_sum W hw hy i
  rw [dx_congr isOpen_univ he i hz]
  exact space_sum (fun j ↦ dx i (W j)) (fun j ↦ h.spatial (hw j) i) hz i

theorem IntervalOK.dt_lap (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    dt J (lap f) z = lap (dt J f) z := by
  refine (time_sum h (fun i ↦ dx i (dx i f)) (fun i ↦ h.spatial (h.spatial hf i) i) hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dt J (dx i f)) (dx i (dt J f)) (strip J) := fun _ hy ↦ h.dt_swap hf hy i
  exact (h.dt_swap (h.spatial hf i) hz i).trans (dx_congr isOpen_univ he i hz)

theorem IntervalOK.dx_lap (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) (k : Fin 3) :
    dx k (lap f) z = lap (dx k f) z := by
  refine (space_sum (fun i ↦ dx i (dx i f)) (fun i ↦ h.spatial (h.spatial hf i) i) hz k).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx k (dx i f)) (dx i (dx k f)) (strip J) := fun _ hy ↦ h.dx_swap hf hy k i
  exact (h.dx_swap (h.spatial hf i) hz k i).trans (dx_congr isOpen_univ he i hz)

theorem space_const (c : ℝ) (hf : Smooth J f) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (c • f) z = c • dx i f z := by
  have h := (slice_differentiable isOpen_univ hf hz).hasFDerivAt.const_smul c
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) h.fderiv

theorem lap_const (c : ℝ) (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    lap (c • f) z = c • lap f z := by
  unfold lap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx i (c • f)) (c • dx i f) (strip J) := fun _ hy ↦ space_const c hf hy i
  rw [dx_congr isOpen_univ he i hz, space_const c (h.spatial hf i) hz i]

theorem time_const (c : ℝ) (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    dt J (c • f) z = c • dt J f z :=
  ((has_dt h.unique hf hz).const_smul c).derivWithin (h.unique _ hz.2)

theorem lap_congr_on (he : EqOn f v (strip J)) (hz : z ∈ strip J) : lap f z = lap v z :=
  Finset.sum_congr rfl fun i _ ↦ dx_congr isOpen_univ (dx_congr isOpen_univ he i) i hz

end DoubleExp.Conj
