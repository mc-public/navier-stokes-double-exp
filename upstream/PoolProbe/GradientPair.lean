module

public import PoolProbe.FrozenVelocity
public import PoolProbe.ShortScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous control of the two gradients on nested cylinders

Apply the same short-time derivative estimate to the vorticity and the velocity
with time frozen at the target point. Choose the window parameter once, before
the solution, the radii and the provisional bound on the larger cylinder.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness Conj Conj.Cut

def joint (u : Velocity) (z : SpaceTime) := gradNorm u z + gradNorm (curl u) z

def JointStep (Z : SpaceTime → ℝ) (A : ℝ) : Prop :=
  ∀ {r R G : ℝ}, 1 / 4 ≤ r → r < R → R ≤ 3 / 8 → 0 ≤ G → (∀ w ∈ Q R, Z w ≤ G) →
    ∀ z ∈ Q r, Z z ≤ A / (R - r) + G / 4

variable {u : Velocity} {p : Pressure} {E D G r R η H : ℝ} {z : SpaceTime}

theorem sub_three_eighths (hr : 0 ≤ R) (hl : R ≤ 3 / 8) : Q R ⊆ Q (3 / 8) :=
  fun _ hw ↦ ⟨ball_subset_ball hl hw.1,
    (sub_le_sub_left (pow_le_pow_left₀ hr hl 2) 0).trans_lt hw.2.1, hw.2.2⟩

theorem joint_inputs (h : Core u p) (hd : 0 < D) (he : E ≤ 1)
    (hb : ∀ w ∈ Q (3 / 8), ‖u w‖ + ‖curl u w‖ ≤ D * E)
    (hz : z ∈ Q (3 / 8)) (hg : joint u z ≤ G) (i : Fin 3) :
    (‖component (curl u) i z‖ ≤ D * E ∧ (∀ j, ‖dx j (component (curl u) i) z‖ ≤ G) ∧
      ‖forward (component (curl u) i) z‖ ≤ (D + 2) * G) ∧
    (∀ s, ‖freeze z.2 (component u i) (z.1, s)‖ ≤ D * E ∧
      (∀ j, ‖dx j (freeze z.2 (component u i)) (z.1, s)‖ ≤ G) ∧
      ‖forward (freeze z.2 (component u i)) (z.1, s)‖ ≤ (D + 2) * G) := by
  have hw := Q_sub (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) hz
  have h₁ := gradNorm_nonneg u z
  have h₂ := gradNorm_nonneg (curl u) z
  have hv := (le_add_of_nonneg_right (norm_nonneg _)).trans (hb z hz)
  have hω := (le_add_of_nonneg_left (norm_nonneg _)).trans (hb z hz)
  have h₃ := mul_le_of_le_one_right hd.le he
  unfold joint at hg
  have hG := (add_nonneg h₁ h₂).trans hg
  constructor
  · refine ⟨(PiLp.norm_apply_le _ _).trans hω,
      fun j ↦ (coordinate_grad (omega_smooth h.vel) z i j).trans
        ((le_add_of_nonneg_left h₁).trans hg), (omega_force h hw i).trans ?_⟩
    have hl := mul_le_mul_of_nonneg_right (hω.trans h₃) h₁
    have hr := mul_le_mul_of_nonneg_right (hv.trans h₃) h₂
    linarith only [hG, hl, hr, mul_le_mul_of_nonneg_left hg hd.le]
  · intro s
    refine ⟨(PiLp.norm_apply_le _ _).trans hv,
      fun j ↦ (coordinate_grad h.vel z i j).trans ((le_add_of_nonneg_right h₂).trans hg),
      (freeze_velocity h hw i s).trans ?_⟩
    linarith only [h₁, hg, mul_nonneg hd.le hG]

theorem joint_local : ∃ H : ℝ, 0 < H ∧ ∀ {u : Velocity} {p : Pressure} {E D G r R η : ℝ},
    Core u p → 0 < D → 0 ≤ E → E ≤ 1 → (∀ w ∈ Q (3 / 8), ‖u w‖ + ‖curl u w‖ ≤ D * E) →
    1 / 4 ≤ r → r < R → R ≤ 3 / 8 → 0 ≤ G → (∀ w ∈ Q R, joint u w ≤ G) → 0 < η → η ≤ 1 →
    ∀ z ∈ Q r, joint u z ≤ H * (D * E / (η * (R - r)) + η * (G + (D + 2) * G)) := by
  obtain ⟨K, hk, hs⟩ := short_scale
  refine ⟨18 * K, by positivity, ?_⟩
  intro u p E D G r R η h hd hn he hb hr hl hu hG hg hη ht z hz
  have hp : 0 < R - r := sub_pos.mpr hl
  have hq : R - r ≤ 1 := by linarith
  have hsub := nested_backward (by linarith : 0 ≤ r) hl hz
  have hinside := sub_three_eighths (by linarith : 0 ≤ R) hu
  have inputs (w : SpaceTime) (hw : w ∈ Q R) := joint_inputs h hd he hb (hinside hw) (hg w hw)
  let L := K * (D * E / (η * (R - r)) + η * (G + (D + 2) * G))
  have hL : 0 ≤ L := by unfold L; positivity
  have hω : gradNorm (curl u) z ≤ 9 * L := by
    apply grad_of_coordinates (omega_smooth h.vel) hL
    intro i j
    exact hs (smooth_component i (omega_smooth h.vel)) (mul_nonneg hd.le hn) hG
      (by positivity : 0 ≤ (D + 2) * G) hp hq hη ht z.1 z.2
      (fun w hw ↦ (inputs w (hsub hw) i).1) j
  have hv : gradNorm u z ≤ 9 * L := by
    apply grad_of_coordinates h.vel hL
    intro i j
    have hbound := hs (freeze_smooth (smooth_component i h.vel) z.2) (mul_nonneg hd.le hn) hG
      (by positivity : 0 ≤ (D + 2) * G) hp hq hη ht z.1 z.2 (by
        intro w hw
        have hm : (w.1, z.2) ∈ Q R := ⟨(hsub hw).1, (hsub hw).2.1.trans hw.2.2, hz.2.2⟩
        exact (inputs _ hm i).2 w.2) j
    exact hbound
  unfold joint
  exact (add_le_add hv hω).trans_eq (by unfold L; ring)

theorem choose_short (hh : 0 < H) (hd : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ H * (D + 3) * η ≤ 1 / 4 := by
  have hp : 0 < H * (D + 3) := by positivity
  refine ⟨min 1 ((1 / 4) / (H * (D + 3))), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hp]
  exact min_le_right _ _

theorem joint_step (hd : 0 < D) : ∃ K : ℝ, 0 < K ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ 1 →
      (∀ w ∈ Q (3 / 8), ‖u w‖ + ‖curl u w‖ ≤ D * E) → JointStep (joint u) (K * E) := by
  obtain ⟨H, hh, hlocal⟩ := joint_local
  obtain ⟨η, hη, ht, hs⟩ := choose_short hh hd
  refine ⟨H * D / η, by positivity, ?_⟩
  intro u p E h hn he hb r R G hr hl hu hG hg z hz
  refine (hlocal h hd hn he hb hr hl hu hG hg hη ht z hz).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact le_of_eq (by rw [← div_div]; ring)
  · linarith only [mul_le_mul_of_nonneg_right hs hG]

end DoubleExp.Pool.HeatKernel
