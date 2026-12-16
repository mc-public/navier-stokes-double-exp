module

public import DoubleExp.Analysis.DivCurl
public import DoubleExp.Weights.Integrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local energy balance in physical time

Start from the original flux form of the equations. The velocity square, not half
of it, is differentiated. Both the viscous dissipation and pressure in the flux
therefore carry a factor two. No spatial support is assumed for the solution.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Energy

open Set Conj

def speed (u : Velocity) (z : SpaceTime) := ‖u z‖ ^ 2
def head (u : Velocity) (p : Pressure) : ScalarField := speed u + (2 : ℝ) • p

variable {J : Set ℝ} {u : Velocity} {p : Pressure} {z : SpaceTime} {f : ScalarField}

theorem speed_expand (u : Velocity) :
    speed u = fun y ↦ ∑ i, (component u i * component u i) y := by
  funext y
  rw [speed, EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two, Pi.mul_apply, component]

theorem smooth_square (hu : Smooth J u) (i : Fin 3) : Smooth J (component u i * component u i) :=
  (smooth_component i hu).mul (smooth_component i hu)

theorem smooth_speed (hu : Smooth J u) : Smooth J (speed u) := by
  rw [speed_expand]
  exact ContDiffOn.sum (f := fun i ↦ component u i * component u i)
    fun i _ ↦ (smooth_component i hu).mul (smooth_component i hu)

theorem smooth_head (hu : Smooth J u) (hp : Smooth J p) : Smooth J (head u p) :=
  (smooth_speed hu).add (hp.const_smul (2 : ℝ))

theorem smooth_dissipation (h : IntervalOK J) (hu : Smooth J u) : Smooth J (gradSq u) := by
  have hi (i : Fin 3) := h.spatial hu i
  refine ContDiffOn.sum (f := fun i z ↦ ‖dx i u z‖ ^ 2) fun i _ ↦ ?_
  simpa only [real_inner_self_eq_norm_sq] using (hi i).inner ℝ (hi i)

theorem square_dt (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    dt J (f * f) z = 2 * f z * dt J f z := by
  change dt J (f • f) z = _
  rw [time_smul h hf hf hz, smul_eq_mul, smul_eq_mul]
  ring

theorem square_lap (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    lap (f * f) z = 2 * f z * lap f z + 2 * ∑ i, dx i f z ^ 2 := by
  change lap (f • f) z = _
  rw [lap_smul isOpen_univ h.unique hf hf hz]
  simp only [smul_eq_mul, pow_two]
  ring

theorem speed_dt (h : IntervalOK J) (hu : Smooth J u) (hz : z ∈ strip J) :
    dt J (speed u) z = ∑ i, 2 * component u i z * dt J (component u i) z := by
  rw [speed_expand, time_sum h _ (smooth_square hu) hz]
  exact Finset.sum_congr rfl fun i _ ↦ square_dt h (smooth_component i hu) hz

theorem speed_lap (h : IntervalOK J) (hu : Smooth J u) (hz : z ∈ strip J) :
    lap (speed u) z = (∑ i, 2 * component u i z * lap (component u i) z) + 2 * gradSq u z := by
  rw [speed_expand, lap_sum h _ (smooth_square hu) hz]
  simp only [square_lap h (smooth_component _ hu) hz, Finset.sum_add_distrib, ← Finset.mul_sum,
    dx_component _ _ hu hz, gradSq, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm (f := fun (i j : Fin 3) ↦ (dx j u z i) ^ 2)]

theorem transported_speed (w : Velocity) (hu : Smooth J u) (hz : z ∈ strip J) :
    advect w (speed u) z = ∑ i, 2 * component u i z * advect w (component u i) z := by
  have he (i : Fin 3) : dx i (speed u) z =
      ∑ j, 2 * component u j z * dx i (component u j) z := by
    rw [speed_expand, dx_sum i _ (smooth_square hu) hz]
    apply Finset.sum_congr rfl
    intro j _
    rw [dx_mul i (smooth_component j hu) (smooth_component j hu) hz]
    ring
  simp only [advect, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem speed_advect (hu : Smooth J u) (hz : z ∈ strip J) :
    advect u (speed u) z = ∑ i, 2 * component u i z * advect u (component u i) z :=
  transported_speed u hu hz

theorem head_advect (hu : Smooth J u) (hp : Smooth J p) (hz : z ∈ strip J) :
    advect u (head u p) z = advect u (speed u) z + 2 * advect u p z := by
  have hh : Smooth J ((2 : ℝ) • p) := hp.const_smul (2 : ℝ)
  have he (i : Fin 3) : dx i (head u p) z = dx i (speed u) z + 2 * dx i p z := by
    rw [head, dx_add i isOpen_univ (smooth_speed hu) hh hz, space_const _ hp hz, smul_eq_mul]
  simp only [advect, he, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem pointwise (h : IntervalOK J) (hu : Smooth J u) (hp : Smooth J p)
    (hns : SolvesOn u p J) (hz : z ∈ strip J) :
    dt J (speed u) z + 2 * gradSq u z = lap (speed u) z - advect u (head u p) z := by
  rw [speed_dt h hu hz, speed_lap h hu hz, head_advect hu hp hz, speed_advect hu hz]
  have he (i : Fin 3) : 2 * component u i z * dt J (component u i) z =
      2 * component u i z * lap (component u i) z -
      2 * component u i z * advect u (component u i) z - 2 * (component u i z * dx i p z) := by
    have hm := momentum_eq i hu hns hz
    rw [Pi.sub_apply, Pi.add_apply] at hm
    linarith only [congrArg (fun r ↦ 2 * component u i z * r) hm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, advect]
  ring

end DoubleExp.Energy
