module

public import PoolProbe.ShortInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer the adjustable gradient estimate to a backward cylinder -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Real Conj Conj.Cut Smallness Scale Parabolic

def startTime (t ℓ η : ℝ) := t - ℓ ^ 2 * η ^ 2

variable {f : ScalarField} {V G F ℓ η s : ℝ} {y : Space}

theorem short_map (x : Space) (t : ℝ) (hℓ : 0 < ℓ) (hl : η ≤ 1) (hη : 0 < η)
    (hs : s ∈ Ioo 0 (η ^ 2)) (hy : y ∈ B 1) :
    point x ℓ (clock (startTime t ℓ η) ℓ) (y, s) ∈ cylinder x t ℓ := by
  have ht := mul_le_of_le_one_right (sq_nonneg ℓ) (pow_le_one₀ hη.le hl (n := 2))
  change x + ℓ • y ∈ ball x ℓ ∧ t - ℓ ^ 2 < t - ℓ ^ 2 * η ^ 2 + ℓ ^ 2 * s ∧
    t - ℓ ^ 2 * η ^ 2 + ℓ ^ 2 * s < t
  refine ⟨?_, by linarith only [ht, mul_pos (sq_pos_of_pos hℓ) hs.1], ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hℓ.le]
    exact mul_lt_of_lt_one_right hℓ (mem_ball_zero_iff.mp hy)
  · linarith only [mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hℓ)]

theorem short_end (x : Space) (t ℓ η : ℝ) :
    point x ℓ (clock (startTime t ℓ η) ℓ) (0, η ^ 2) = (x, t) := by
  simp [point, clock, startTime]

theorem pull_forward (hf : Smooth univ f) (x : Space) (a ℓ : ℝ) (w : SpaceTime) :
    forward (pull x ℓ (clock a ℓ) f) w = ℓ ^ 2 * forward f (point x ℓ (clock a ℓ) w) := by
  have hm : MapsTo (clock a ℓ) univ univ := fun _ _ ↦ mem_univ _
  have H := univ_interval.unique
  rw [forward, Pi.sub_apply, time x ℓ (ℓ ^ 2) H H hf hm (clock_deriv a ℓ w.2) (mem_univ _),
    Parabolic.laplacian x ℓ H hf (mem_univ _), smul_eq_mul, smul_eq_mul, ← mul_sub]
  rfl

theorem short_scale : ∃ H : ℝ, 0 < H ∧ ∀ {f : ScalarField} {V G F ℓ η : ℝ}, Smooth univ f →
    0 ≤ V → 0 ≤ G → 0 ≤ F → 0 < ℓ → ℓ ≤ 1 → 0 < η → η ≤ 1 → ∀ (x : Space) (t : ℝ),
    (∀ z ∈ cylinder x t ℓ, ‖f z‖ ≤ V ∧ (∀ j, ‖dx j f z‖ ≤ G) ∧ ‖forward f z‖ ≤ F) →
    ∀ i, ‖dx i f (x, t)‖ ≤ H * (V / (η * ℓ) + η * (G + F)) := by
  obtain ⟨H, hh, h⟩ := short_interior
  refine ⟨H, hh, ?_⟩
  intro f V G F ℓ η hf hv hg hF hℓ hl hη he x t hb i
  let a := startTime t ℓ η
  let v := pull x ℓ (clock a ℓ) f
  have hm : MapsTo (clock a ℓ) univ univ := fun _ _ ↦ mem_univ _
  have hs : Smooth univ v := Parabolic.smooth x ℓ (clock_smooth a ℓ) hm hf
  have hd (j : Fin 3) (w : SpaceTime) : ‖dx j v w‖ = ℓ * ‖dx j f (point x ℓ (clock a ℓ) w)‖ := by
    rw [show v = pull x ℓ (clock a ℓ) f from rfl, Parabolic.space j x ℓ hf (mem_univ _),
      norm_smul, Real.norm_of_nonneg hℓ.le]
  have ht := h hs hv (mul_nonneg hℓ.le hg) (mul_nonneg hℓ.le hF) hη he (by
    intro s hs' y hy
    obtain ⟨h₁, h₂, h₃⟩ := hb _ (short_map x t hℓ he hη hs' hy)
    refine ⟨h₁, fun j ↦ ?_, ?_⟩
    · rw [hd]
      exact mul_le_mul_of_nonneg_left (h₂ j) hℓ.le
    · unfold v
      rw [pull_forward hf, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (by rw [pow_two]; exact mul_le_of_le_one_right hℓ.le hl) h₃
        (norm_nonneg _) hℓ.le) i
  rw [hd, show point x ℓ (clock a ℓ) (0, η ^ 2) = (x, t) from short_end _ _ _ _] at ht
  apply le_of_mul_le_mul_left _ hℓ
  exact ht.trans_eq (by field_simp)

theorem nested_backward {r R : ℝ} (hr : 0 ≤ r) (hl : r < R) {z : SpaceTime} (hz : z ∈ Q r) :
    cylinder z.1 z.2 (R - r) ⊆ Q R := by
  intro w hw
  refine ⟨?_, ?_, hw.2.2.trans hz.2.2⟩
  · rw [mem_ball]
    exact (dist_triangle _ z.1 _).trans_lt (by linarith only [mem_ball.mp hw.1, mem_ball.mp hz.1])
  · linarith only [hz.2.1, hw.2.1, mul_nonneg hr (sub_nonneg.mpr hl.le)]

end DoubleExp.Pool.HeatKernel
