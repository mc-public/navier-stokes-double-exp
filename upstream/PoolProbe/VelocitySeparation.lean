module

public import PoolProbe.VelocityCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Support separation for the cutoff errors -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Filter Smallness
open scoped Topology

theorem constant_derivatives {f : ScalarField} {c : ℝ} {D : Set Space} {J : Set ℝ}
    (hD : IsOpen D) (hJ : IsOpen J) (hf : EqOn f (fun _ ↦ c) (D ×ˢ J)) {z : SpaceTime}
    (hz : z ∈ D ×ˢ J) : (∀ i, dx i f z = 0) ∧ dt univ f z = 0 ∧ lap f z = 0 := by
  have hs (i : Fin 3) : EqOn (dx i f) 0 (D ×ˢ J) := by
    intro w hw
    rw [dx_congr hD hf i hw]
    simp [dx]
  refine ⟨fun i ↦ hs i hz, ?_, ?_⟩
  · have he : (fun s ↦ f (z.1, s)) =ᶠ[𝓝 z.2] (fun _ ↦ c) := by
      filter_upwards [hJ.mem_nhds hz.2] with s hs
      exact hf ⟨hz.1, hs⟩
    rw [dt, derivWithin_univ, he.deriv_eq, deriv_const]
  · unfold lap
    have he (i : Fin 3) : dx i (dx i f) z = 0 := by
      rw [dx_congr hD (hs i) i hz]
      simp [dx]
    simp only [he, Finset.sum_const_zero]

theorem velocityCut_exterior {z : SpaceTime} (hz : z.1 ∉ closedBall 0 (11 / 16)) :
    (∀ i, dx i velocityCut z = 0) ∧ dt univ velocityCut z = 0 ∧ lap velocityCut z = 0 := by
  apply constant_derivatives (D := (closedBall 0 (11 / 16))ᶜ) (J := univ)
    isClosed_closedBall.isOpen_compl isOpen_univ (c := 0) _ ⟨hz, mem_univ _⟩
  exact fun w hw ↦ velocityCut_outer w.1 hw.1 w.2

theorem velocityCut_plateau {z : SpaceTime} (hx : z.1 ∈ B (5 / 8))
    (ht : z.2 ∈ Ioo (-(25 / 64) : ℝ) (25 / 64)) :
    (∀ i, dx i velocityCut z = 0) ∧ dt univ velocityCut z = 0 ∧ lap velocityCut z = 0 := by
  apply constant_derivatives (D := B (5 / 8)) (J := Ioo (-(25 / 64) : ℝ) (25 / 64))
    isOpen_ball isOpen_Ioo (c := 1) _ ⟨hx, ht⟩
  intro w hw
  have hs : w.2 ∈ closedBall 0 timeCut.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨hw.2.1.le, hw.2.2.le⟩
  rw [velocityCut, spaceCut.one_of_mem_closedBall (ball_subset_closedBall hw.1),
    timeCut.one_of_mem_closedBall hs, one_mul]

theorem velocity_error_separation {x y : Space} {t s : ℝ}
    (hx : x ∈ closedBall 0 (1 / 2)) (ht : -(1 / 4) ≤ t) (hs : s ≤ 0) :
    (∀ j, dx j velocityCut (y, s) = 0) ∧ dt univ velocityCut (y, s) = 0 ∧
      lap velocityCut (y, s) = 0 ∨ (1 / 8 : ℝ) ≤ t - s ∨ 1 / 8 ≤ ‖x - y‖ := by
  by_cases h₁ : y ∈ B (5 / 8)
  · by_cases h₂ : -(25 / 64 : ℝ) < s
    · exact .inl (velocityCut_plateau h₁ ⟨h₂, hs.trans_lt (by norm_num)⟩)
    · exact .inr (.inl (by linarith [le_of_not_gt h₂]))
  · have hy : (5 / 8 : ℝ) ≤ ‖y‖ := le_of_not_gt fun h ↦ h₁ (mem_ball_zero_iff.mpr h)
    have hx' : ‖x‖ ≤ (1 / 2 : ℝ) := mem_closedBall_zero_iff.mp hx
    have hh := dist_triangle y x (0 : Space)
    rw [dist_comm y x, dist_eq_norm x y, dist_zero_right, dist_zero_right] at hh
    exact .inr (.inr (by linarith))

end DoubleExp.Pool.HeatKernel
