module

public import PoolProbe.CenterVelocity
public import DoubleExp.Calculus.Vorticity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The local vorticity equation in transport and divergence form

The global smoothness of the auxiliary model suffices for the commutations.
The momentum and incompressibility equations hold only on the open cylinder:
differentiate their equalities there, not on a whole-space time strip.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness Conj Conj.Cut

variable {u : Velocity} {p : Pressure} {z : SpaceTime}

theorem local_advect_dx (hu : Smooth univ u) (z : SpaceTime) (i k : Fin 3) :
    dx i (advect u (component u k)) z =
      advect u (dx i (component u k)) z + shear u i k z := by
  have hk := smooth_component k hu
  have hj j := univ_interval.spatial hk j
  refine (dx_sum i (fun j ↦ component u j * dx j (component u k))
    (fun j ↦ (smooth_component j hu).mul (hj j)) (whole z)).trans ?_
  unfold advect shear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_mul i (smooth_component j hu) (hj j) (whole z), univ_interval.dx_swap hk (whole z) i j]

theorem local_momentum_dx (h : Core u p) (hz : z ∈ Q 1) (i k : Fin 3) :
    lap (dx i (component u k)) z - dt univ (dx i (component u k)) z =
      advect u (dx i (component u k)) z + shear u i k z + dx i (dx k p) z := by
  have he : EqOn (lap (component u k) - dt univ (component u k))
      (advect u (component u k) + dx k p) (Q 1) := by
    intro w hw
    rw [Pi.sub_apply, Pi.add_apply]
    linarith only [h.momentum hw k]
  have hd := dx_congr isOpen_ball he i hz
  have H := univ_interval
  have hk := smooth_component k h.vel
  have hw := whole z
  rw [dx_sub i (H.laplacian hk) (H.temporal hk) hw, H.dx_lap hk hw i, ← H.dt_swap hk hw i,
    dx_add i isOpen_univ (smooth_advect H.unique h.vel hk) (H.spatial h.pres k) hw,
    local_advect_dx h.vel] at hd
  exact hd

theorem omega_transport (h : Core u p) (hz : z ∈ Q 1) (k : Fin 3) :
    forward (component (curl u) k) z =
      advect (curl u) (component u k) z - advect u (component (curl u) k) z := by
  have H := univ_interval
  have hw := whole z
  have hω := curl_component k h.vel
  have h₁ := H.spatial (smooth_component (k + 2) h.vel) (k + 1)
  have h₂ := H.spatial (smooth_component (k + 1) h.vel) (k + 2)
  rw [forward, Pi.sub_apply, lap_congr hω hw, dt_congr hω hw, advect_congr hω hw,
    lap_sub H.unique h₁ h₂ hw, dt_sub H.unique h₁ h₂ hw, advect_sub u h₁ h₂ hw]
  have hp := H.dx_swap h.pres hw (k + 1) (k + 2)
  have hs := Rotation.stretch k h.vel hw (h.solves.2.2 z hz).1
  linarith only [hp, hs, local_momentum_dx h hz (k + 1) (k + 2),
    local_momentum_dx h hz (k + 2) (k + 1)]

theorem omega_dx (hu : Smooth univ u) (z : SpaceTime) (i k : Fin 3) :
    dx i (component (curl u) k) z = dx i (dx (k + 1) (component u (k + 2))) z -
      dx i (dx (k + 2) (component u (k + 1))) z := by
  rw [dx_congr isOpen_univ (curl_component k hu) i (whole z)]
  exact dx_sub i (univ_interval.spatial (smooth_component _ hu) _)
    (univ_interval.spatial (smooth_component _ hu) _) (whole z)

theorem omega_solenoidal (hu : Smooth univ u) (z : SpaceTime) :
    (∑ j, dx j (component (curl u) j) z) = 0 := by
  simp only [omega_dx hu]
  norm_num [Fin.sum_univ_succ]
  have he (i j k : Fin 3) := univ_interval.dx_swap (smooth_component k hu) (whole z) i j
  linarith only [he 0 1 2, he 1 2 0, he 2 0 1]

def omegaTensor (u : Velocity) (i j : Fin 3) :=
  component u i * component (curl u) j - component (curl u) i * component u j

theorem omega_smooth (hu : Smooth univ u) : Smooth univ (curl u) :=
  smooth_curl univ_interval.unique hu

theorem omegaTensor_smooth (hu : Smooth univ u) (i j : Fin 3) : Smooth univ (omegaTensor u i j) :=
  ((smooth_component i hu).mul (smooth_component j (omega_smooth hu))).sub
    ((smooth_component i (omega_smooth hu)).mul (smooth_component j hu))

theorem cross_div {v : Velocity} (hu : Smooth univ u) (hv : Smooth univ v) (i : Fin 3)
    (hdiv : (∑ j, dx j (component v j) z) = 0) :
    (∑ j, dx j (component u i * component v j) z) = advect v (component u i) z := by
  simp only [dx_mul _ (smooth_component _ hu) (smooth_component _ hv) (whole z),
    Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem omega_divergence (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    forward (component (curl u) i) z = ∑ j, dx j (omegaTensor u i j) z := by
  have hω := omega_smooth h.vel
  have hd : (∑ j, dx j (component u j) z) = 0 := (h.solves.2.2 z hz).1
  rw [omega_transport h hz, ← cross_div h.vel hω i (omega_solenoidal h.vel z),
    ← cross_div hω h.vel i hd, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (dx_sub j
    ((smooth_component i h.vel).mul (smooth_component j hω))
    ((smooth_component i hω).mul (smooth_component j h.vel)) (whole z)).symm

end DoubleExp.Pool.HeatKernel
