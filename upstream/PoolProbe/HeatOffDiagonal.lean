module

public import PoolProbe.HeatLag
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Kernel bounds away from the singular spacetime diagonal -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Real

theorem gaussian_off_diagonal (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s > 0, ∀ y : Space, (δ ≤ s ∨ δ ≤ ‖y‖) →
      ‖iteratedFDeriv ℝ m (kernel s) y‖ ≤ K := by
  let a : ℝ := (3 + m) / 2
  let c : ℝ := δ ^ 2 / 8
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨L, hL, h⟩ := gaussian m
  obtain ⟨M, hM, hbound⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le ha hc
  let K := L * max (δ⁻¹ ^ a) (M + 1)
  have hK : 0 < K := mul_pos hL ((by linarith : 0 < M + 1).trans_le (le_max_right _ _))
  refine ⟨K, hK, fun s hs y hd ↦ (h s hs y).trans ?_⟩
  have he : exp (-‖y‖ ^ 2 / (8 * s)) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  change L * s ^ (-(3 + (m : ℝ)) / 2) * exp (-‖y‖ ^ 2 / (8 * s)) ≤ K
  rw [neg_div, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  rcases hd with hd | hd
  · refine (mul_le_of_le_one_right (rpow_nonneg (inv_nonneg.mpr hs.le) _) he).trans ?_
    exact (rpow_le_rpow (inv_nonneg.mpr hs.le) (inv_anti₀ hδ hd) ha).trans (le_max_left _ _)
  · have hy : -(c * s⁻¹) ≥ -‖y‖ ^ 2 / (8 * s) := by
      have h₂ : δ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hδ.le hd 2
      dsimp only [c]
      rw [← div_eq_mul_inv, div_div]
      simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 8 * s))
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy)
      (rpow_nonneg (inv_nonneg.mpr hs.le) _)).trans ((hbound s⁻¹ (inv_nonneg.mpr hs.le)).trans ?_)
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)

theorem kernel_off_diagonal {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s > 0, ∀ y : Space, (δ ≤ s ∨ δ ≤ ‖y‖) → ‖kernel s y‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := gaussian_off_diagonal 0 hδ
  exact ⟨K, hK, fun s hs y hy ↦ by simpa only [norm_iteratedFDeriv_zero] using h s hs y hy⟩

theorem dKernel_off_diagonal {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s > 0, ∀ y : Space, (δ ≤ s ∨ δ ≤ ‖y‖) → ∀ i,
      ‖dKernel i s y‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := gaussian_off_diagonal 1 hδ
  exact ⟨K, hK, fun s hs y hy i ↦ (dKernel_norm i s y).trans (h s hs y hy)⟩

end DoubleExp.Pool.HeatKernel
