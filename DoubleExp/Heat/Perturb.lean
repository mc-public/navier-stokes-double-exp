module

public import DoubleExp.Heat.Profile
public import DoubleExp.Energy.Parts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbation equation in the square-root clock

Write U = u(-2+r²), v = U-a. Both U and v are divergence-free. The term
2v · (U · ∇)U is written as U · ∇(|U|²-|a|²) - 2a · (U · ∇)v. Thus the
only remaining bulk product contains ∇v, not a derivative of the comparison.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Set Conj Energy

def transportEnergy (U a : Velocity) := speed U - speed a
def transfer (U a v : Velocity) (z : SpaceTime) :=
  ∑ i, component a i z * advect U (component v i) z
def pairingError (v e : Velocity) (z : SpaceTime) := ∑ i, component v i z * component e i z

variable {A M : ℝ} {u a e : Velocity} {p : Pressure} {z : SpaceTime}

theorem run_div (h : Data A u p) (z : SpaceTime) (hz : z ∈ strip radii) :
    Spatial.div (run u) z = 0 := (h.solves (z.1, clock z.2) ⟨mem_univ _, clock_maps hz.2⟩).1

theorem Profile.rest_div (h : Profile A M u p a e) (z : SpaceTime) (hz : z ∈ strip radii) :
    Spatial.div (remainder u a) z = 0 := by
  have he (i : Fin 3) : component (remainder u a) i = component (run u) i - component a i := rfl
  have h₁ := run_div h.toData z hz
  have h₂ := h.div_zero z
  unfold Spatial.div at h₁ h₂ ⊢
  simp only [he, dx_sub _ (smooth_component _ h.velocity) (smooth_component _ h.regular) hz,
    Finset.sum_sub_distrib, h₁, h₂, sub_zero]

theorem run_momentum (h : Data A u p) (hz : z ∈ strip radii) (i : Fin 3) :
    dt radii (component (run u) i) z = (2 * z.2) * (lap (component (run u) i) z -
      advect (run u) (component (run u) i) z - dx i (run p) z) := by
  have he := momentum_eq i h.u_l2.1 h.solves
    (show (z.1, clock z.2) ∈ strip physical from ⟨mem_univ _, clock_maps hz.2⟩)
  rw [Pi.sub_apply, Pi.add_apply] at he
  change dt radii (run (component u i)) z = _
  rw [run_time (smooth_component i h.u_l2.1) hz, smul_eq_mul]
  apply congrArg (fun r ↦ 2 * z.2 * r)
  change dt physical (component u i) (z.1, clock z.2) = lap (component u i) (z.1, clock z.2) -
    advect u (component u i) (z.1, clock z.2) - dx i p (z.1, clock z.2)
  linarith only [he]

theorem Profile.momentum (h : Profile A M u p a e) (hz : z ∈ strip radii) (i : Fin 3) :
    dt radii (component (remainder u a) i) z =
      2 * z.2 * (lap (component (remainder u a) i) z -
        advect (run u) (component (run u) i) z - dx i (run p) z) - component e i z := by
  have he : component (remainder u a) i = component (run u) i - component a i := rfl
  have ht : dt radii (component a i) z = (2 * z.2) * lap (component a i) z + component e i z := by
    rw [dt_component i radii_ok.unique h.regular hz, h.heat z hz,
      lap_component i radii_ok.unique h.regular hz]
    rfl
  have hv := smooth_component i h.velocity
  have ha := smooth_component i h.regular
  rw [he, dt_sub radii_ok.unique hv ha hz, lap_sub radii_ok.unique hv ha hz, ht,
    run_momentum h.toData hz i]
  ring

theorem Profile.transport (h : Profile A M u p a e) (hz : z ∈ strip radii) :
    (∑ i, 2 * component (remainder u a) i z * advect (run u) (component (run u) i) z) =
      advect (run u) (transportEnergy (run u) a) z - 2 * transfer (run u) a (remainder u a) z := by
  rw [transportEnergy, advect_sub _ (smooth_speed h.velocity) (smooth_speed h.regular) hz,
    transported_speed _ h.velocity hz, transported_speed _ h.regular hz, transfer, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : component (remainder u a) i = component (run u) i - component a i := rfl
  rw [he, advect_sub _ (smooth_component i h.velocity) (smooth_component i h.regular) hz,
    Pi.sub_apply]
  ring

theorem Profile.pointwise (h : Profile A M u p a e) (hz : z ∈ strip radii) :
    let U := run u
    let v := remainder u a
    dt radii (speed v) z + 2 * z.2 * (2 * gradSq v z) =
      2 * z.2 * (lap (speed v) z - advect U (transportEnergy U a) z -
        2 * advect v (run p) z + 2 * transfer U a v z) - 2 * pairingError v e z := by
  let v := remainder u a
  have he (i : Fin 3) : 2 * component v i z * dt radii (component v i) z =
      2 * z.2 * (2 * component v i z * lap (component v i) z -
        2 * component v i z * advect (run u) (component (run u) i) z -
        2 * (component v i z * dx i (run p) z)) - 2 * (component v i z * component e i z) := by
    rw [show dt radii (component v i) z = _ from h.momentum hz i]
    unfold v
    ring
  dsimp only
  rw [speed_dt radii_ok h.rest hz, speed_lap radii_ok h.rest hz, pairingError]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ he i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  unfold v at hh
  rw [hh, h.transport hz]
  change _ = _ * (_ - _ - 2 * (∑ i, component (remainder u a) i z * dx i (run p) z) + _) - _
  ring

end DoubleExp.Heat
