module

public import PoolProbe.VelocityPieces
public import PoolProbe.HeatOffDiagonal
import Mathlib.Tactic.NormNum

/-! # Estimating cutoff errors by the spatially and temporally separated kernels -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Conj Smallness

def separated (δ : ℝ) (z : SpaceTime) := δ ≤ z.2 ∨ δ ≤ ‖z.1‖

theorem remote_convolution {k : ℝ → Space → ℝ} {F : ScalarField} {δ K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ s > 0, ∀ y : Space, separated δ (y, s) → ‖k s y‖ ≤ K)
    (hF : Integrable (timeWindow F) volume) (z : SpaceTime)
    (hzero : ∀ w, ¬ separated δ (z - w) → timeWindow F w = 0) :
    ‖conv (lag k) (timeWindow F) z‖ ≤ K * ∫ w, ‖timeWindow F w‖ := by
  have := DoubleExp.Pool.spacetime_haar
  unfold conv
  -- Reflect the integration variable to keep the input norm at its original point.
  have he := integral_sub_left_eq_self (fun w ↦ lag k (z - w) * timeWindow F w) volume z
  simp only [sub_sub_cancel] at he
  rw [he]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul K) (ae_of_all _ fun w ↦ ?_)
  by_cases h : separated δ (z - w)
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show lag k (z - w) = lag k ((z - w).1, (z - w).2) from rfl, lag_apply]
    by_cases hs : (z - w).2 ∈ lagTime
    · rw [indicator_of_mem hs]
      exact hk (z - w).2 hs.1 (z - w).1 h
    · rw [indicator_of_notMem hs, norm_zero]
      exact hK
  · rw [hzero w h, mul_zero, norm_zero, mul_zero]

theorem rimFlux_vanish {u : Velocity} (i j : Fin 3) {w : SpaceTime}
    (h : dx j velocityCut w = 0) : rimFlux u i j w = 0 := by
  simp [rimFlux, h]

theorem rimSource_vanish {u : Velocity} {p : Pressure} (i : Fin 3) {w : SpaceTime}
    (h : (∀ j, dx j velocityCut w = 0) ∧ dt univ velocityCut w = 0 ∧ lap velocityCut w = 0) :
    rimSource u p i w = 0 := by
  simp [rimSource, h.1, h.2.1, h.2.2]

theorem remote_rims : ∃ K : ℝ, 0 < K ∧ ∀ {u : Velocity} {p : Pressure} {x : Space} {t : ℝ},
    x ∈ closedBall 0 (1 / 2) → -(1 / 4) ≤ t → ∀ i,
    (∀ j, Integrable (timeWindow (rimFlux u i j)) volume →
      ‖conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) (x, t)‖ ≤
        K * ∫ w, ‖timeWindow (rimFlux u i j) w‖) ∧
    (Integrable (timeWindow (rimSource u p i)) volume →
      ‖conv (lag kernel) (timeWindow (rimSource u p i)) (x, t)‖ ≤
        K * ∫ w, ‖timeWindow (rimSource u p i) w‖) := by
  obtain ⟨A, hA, h₁⟩ := kernel_off_diagonal (by norm_num : 0 < (1 / 8 : ℝ))
  obtain ⟨B, hB, h₂⟩ := dKernel_off_diagonal (by norm_num : 0 < (1 / 8 : ℝ))
  have hK := hA.trans_le (le_max_left A B)
  refine ⟨max A B, hK, ?_⟩
  intro u p x t hx ht i
  have hd (w : SpaceTime) (hw : w ∈ univ ×ˢ times 1)
      (hz : ¬ separated (1 / 8) ((x, t) - w)) :
      (∀ j, dx j velocityCut w = 0) ∧ dt univ velocityCut w = 0 ∧ lap velocityCut w = 0 := by
    have hs : w.2 ∈ Ioo (-1 : ℝ) 0 := by simpa only [unit_times] using hw.2
    exact (velocity_error_separation hx ht hs.2.le).resolve_right hz
  constructor
  · intro j hj
    refine remote_convolution hK.le (δ := 1 / 8)
      (fun s hs y hy ↦ (h₂ s hs y hy j).trans (le_max_right _ _)) hj _ ?_
    intro w hz
    by_cases hw : w ∈ univ ×ˢ times 1
    · rw [timeWindow, indicator_of_mem hw, rimFlux_vanish i j ((hd w hw hz).1 j)]
    · exact indicator_of_notMem hw _
  · intro hi
    refine remote_convolution hK.le (δ := 1 / 8)
      (fun s hs y hy ↦ (h₁ s hs y hy).trans (le_max_left _ _)) hi _ ?_
    intro w hz
    by_cases hw : w ∈ univ ×ˢ times 1
    · rw [timeWindow, indicator_of_mem hw, rimSource_vanish i (hd w hw hz)]
    · exact indicator_of_notMem hw _

end DoubleExp.Pool.HeatKernel
