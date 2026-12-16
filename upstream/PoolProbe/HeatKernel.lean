module

public import PoolProbe.Young
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Heat-kernel estimates in the Euclidean coordinates of DoubleExp

Identify the trace of the spatial Hessian with the project's sum of coordinate
derivatives. Reuse TauCeti's estimates with the original Euclidean volume, not
the norm of an unweighted coordinate triple.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory InnerProductSpace Elliptic Real Set
open scoped Laplacian Convolution

abbrev kernel (t : ℝ) : Space → ℝ := TauCeti.heatKernel t

theorem laplace_eq {f : Space → ℝ} (hf : ContDiff ℝ 2 f) : Δ f = laplace f := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    EuclideanSpace.basisFun_apply]
  unfold mixed partialAt
  rw [fderiv_clm_apply ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    (by norm_num) x) (differentiableAt_const _)]
  simp

theorem formula (t : ℝ) (x : Space) :
    kernel t x = (4 * π * t) ^ (-(3 : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [kernel, TauCeti.heatKernel_apply, show Module.finrank ℝ Space = 3 by simp [Space],
    Nat.cast_ofNat]

theorem mass {t : ℝ} (ht : 0 < t) : (∫ x, kernel t x) = 1 := TauCeti.integral_heatKernel ht

theorem equation {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s ↦ kernel s x) (laplace (kernel t) x) t := by
  simpa only [laplace_eq (TauCeti.contDiff_heatKernel t)] using
    TauCeti.hasDerivAt_heatKernel ht x

theorem gaussian (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x : Space,
    ‖iteratedFDeriv ℝ m (kernel t) x‖ ≤
      C * t ^ (-((3 : ℝ) + m) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  obtain ⟨C, h⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Space) m
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht x ↦ (h t ht x).trans ?_⟩
  rw [show Module.finrank ℝ Space = 3 by simp [Space], Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg ht.le _)) (exp_pos _).le

theorem derivative_integral (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t > 0,
    (∫ x, ‖iteratedFDeriv ℝ m (kernel t) x‖) ≤ C * t ^ (-(m : ℝ) / 2) := by
  obtain ⟨C, h⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Space) m
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht ↦
    (h t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg ht.le _))⟩

def orbit (f : Space → ℝ) (t : ℝ) (x : Space) := ∫ y, kernel t y * f (x - y)

theorem orbit_derivative {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : Space) :
    HasDerivAt (fun s ↦ orbit f s x) (orbit (laplace f) t x) t := by
  simpa only [orbit, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, laplace_eq hf]
    using TauCeti.hasDerivAt_heatKernel_convolution_of_hasCompactSupport hf hs ht x

theorem duhamel_gradient : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → Space → ℝ} {M t : ℝ},
    StronglyMeasurable f.uncurry →
    (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) → 0 ≤ M → 0 < t → ∀ x,
      ‖fderiv ℝ (fun y ↦ ∫ s in 0..t, orbit (f s) (t - s) y) x‖ ≤ C * M * √t := by
  obtain ⟨C, h⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := Space) (F := ℝ)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f M t hm hb hM ht x
  have he := (h hm hb ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) hM) (sqrt_nonneg t))
  have hpoint : TauCeti.heatDuhamelPotential f t =
      (fun y ↦ ∫ s in 0..t, orbit (f s) (t - s) y) := by
    funext y
    simp only [TauCeti.heatDuhamelPotential_def, orbit, kernel, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rwa [hpoint] at he

end DoubleExp.Pool.HeatKernel
