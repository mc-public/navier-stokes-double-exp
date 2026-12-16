module

public import PoolProbe.OmegaBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Recover the velocity gradient without differentiating the pressure

At a fixed time the heat operator applied to a frozen component is just its
negative spatial Laplacian. The div-curl identity only needs incompressibility
on the spatial ball at this time.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness Conj Conj.Cut

def freeze (t : ℝ) (f : ScalarField) : ScalarField := fun z ↦ f (z.1, t)

variable {u : Velocity} {p : Pressure} {f : ScalarField} {z : SpaceTime} {L : ℝ}

theorem freeze_smooth (hf : Smooth univ f) (t : ℝ) : Smooth univ (freeze t f) :=
  hf.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (fun _ _ ↦ whole _)

theorem freeze_dx (t : ℝ) (f : ScalarField) (j : Fin 3) (z : SpaceTime) :
    dx j (freeze t f) z = dx j f (z.1, t) := rfl

theorem freeze_forward (t : ℝ) (f : ScalarField) (z : SpaceTime) :
    forward (freeze t f) z = -lap f (z.1, t) := by
  have ht : dt univ (freeze t f) z = 0 := by simp [dt, freeze]
  rw [forward, Pi.sub_apply, ht, zero_sub]
  rfl

theorem differentiate_div (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    (∑ j, dx j (dx i (component u j)) z) = 0 := by
  have hd : EqOn (Spatial.div u) 0 (Q 1) := fun _ hw ↦ (h.solves.2.2 _ hw).1
  have he := dx_congr isOpen_ball hd i hz
  have hc (j : Fin 3) := univ_interval.spatial (smooth_component j h.vel) j
  unfold Spatial.div at he
  rw [dx_sum i _ hc (whole z)] at he
  have hs (j : Fin 3) := univ_interval.dx_swap (smooth_component j h.vel) (whole z) i j
  simp_rw [hs] at he
  exact he.trans (by simp [dx])

theorem curl_curl (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    component (curl (curl u)) i z = -lap (component u i) z := by
  have hd := differentiate_div h hz i
  rw [curl_component i (omega_smooth h.vel) (whole z), Pi.sub_apply, omega_dx h.vel, omega_dx h.vel]
  fin_cases i <;> norm_num [lap, Fin.sum_univ_succ] at hd ⊢ <;> linarith only [hd]

theorem freeze_velocity (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) (s : ℝ) :
    ‖forward (freeze z.2 (component u i)) (z.1, s)‖ ≤ 2 * gradNorm (curl u) z := by
  rw [freeze_forward]
  change ‖-lap (component u i) z‖ ≤ _
  rw [← curl_curl h hz]
  refine (PiLp.norm_apply_le (curl (curl u) z) i).trans ?_
  have hg := gradNorm_nonneg (curl u) z
  have he := omega_sq (curl u) z
  rw [← gradNorm_sq] at he
  nlinarith only [he, hg, sq_nonneg (gradNorm (curl u) z)]

theorem omega_force (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    ‖forward (component (curl u) i) z‖ ≤
      ‖curl u z‖ * gradNorm u z + ‖u z‖ * gradNorm (curl u) z := by
  rw [omega_transport h hz, ← convection_component i h.vel (whole z),
    ← convection_component i (omega_smooth h.vel) (whole z)]
  exact (norm_sub_le _ _).trans (add_le_add
    ((PiLp.norm_apply_le _ _).trans (convection_norm _ _ _))
    ((PiLp.norm_apply_le _ _).trans (convection_norm _ _ _)))

theorem coordinate_grad (hu : Smooth univ u) (z : SpaceTime) (i j : Fin 3) :
    ‖dx j (component u i) z‖ ≤ gradNorm u z := by
  rw [dx_component j i hu (whole z), ← gradientColumns_norm]
  exact (PiLp.norm_apply_le (dx j u z) i).trans (PiLp.norm_apply_le (gradientColumns u z) j)

theorem grad_of_coordinates (hu : Smooth univ u) (hL : 0 ≤ L)
    (h : ∀ i j, ‖dx j (component u i) z‖ ≤ L) : gradNorm u z ≤ 9 * L := by
  have hd (j : Fin 3) : ‖dx j u z‖ ≤ 3 * L := by
    apply three_components
    intro i
    rw [← dx_component j i hu (whole z)]
    exact h i j
  have hs : gradNorm u z ^ 2 ≤ 3 * (3 * L) ^ 2 := by
    rw [gradNorm_sq, gradSq]
    refine (Finset.sum_le_sum (g := fun _ ↦ (3 * L) ^ 2)
      (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hd j) 2)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  nlinarith only [hs, hL, sq_nonneg L]

end DoubleExp.Pool.HeatKernel
