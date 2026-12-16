module

public import DoubleExp.Heat.Spatial
public import DoubleExp.Weights.Control
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A signed Gaussian error from the derivative of the truncation

The integration-by-parts identity for a Gaussian is exact only before truncation.
Its defect is dominated by an absolute multiple of (n+1)⁻¹ times the *full*
Gaussian probability density, not by the truncated density that may vanish.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Real Conj.Cut

def rim (n : ℕ) (i : Fin 3) (y : Space) := 2 * (mass n)⁻¹ * diff i (cutoff n) y * bell y

theorem diff_bell (i : Fin 3) (y : Space) : diff i bell y = -(y i / 2) * bell y := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_mul (-(1 / 4 : ℝ))).exp
  have he : fderiv ℝ bell y = _ := hd.fderiv
  rw [diff, he]
  simp [innerSL_apply_apply, axis, EuclideanSpace.inner_single_right, bell]
  ring

theorem diff_weight (n : ℕ) (i : Fin 3) (y : Space) :
    weight n y * y i = -2 * diff i (weight n) y + rim n i y := by
  have hd := (((cutoff_smooth n).differentiable (by simp) y).hasFDerivAt.mul
    (bell_smooth.differentiable (by simp) y).hasFDerivAt).const_mul (mass n)⁻¹
  have he : fderiv ℝ (weight n) y = _ := hd.fderiv
  have hb : fderiv ℝ bell y (axis i) = -(y i / 2) * bell y := diff_bell i y
  rw [diff, he]
  simp only [smul_apply, add_apply, hb, smul_eq_mul, weight, raw, rim, diff]
  ring

theorem rim_smooth (n : ℕ) (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (rim n i) :=
  (contDiff_const.mul (diff_smooth (cutoff_smooth n) i)).mul bell_smooth

theorem diff_compact {w : Space → ℝ} (hw : HasCompactSupport w) (i : Fin 3) :
    HasCompactSupport (diff i w) := hw.fderiv_apply (𝕜 := ℝ) _

theorem rim_compact (n : ℕ) (i : Fin 3) : HasCompactSupport (rim n i) := by
  have hh : HasCompactSupport (fun y ↦ 2 * (mass n)⁻¹ * diff i (cutoff n) y) :=
    (diff_compact (cutoff_compact n) i).mul_left
  exact hh.mul_right

theorem rim_bound : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (i : Fin 3) (y : Space),
    |rim n i y| ≤ (K * factor n) * gaussian y := by
  obtain ⟨M, hm, hd⟩ := derivative_bounds
  have hc := coreMass_pos
  have hg := fullMass_pos
  refine ⟨2 * coreMass⁻¹ * M * fullMass, by positivity, fun n i y ↦ ?_⟩
  have hn := mass_pos n
  have h₁ := sqrt_le_sqrt (dx_sq_le (mask n) (y, 0) i)
  rw [sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at h₁
  have h₂ : |diff i (cutoff n) y| ≤ M * factor n := h₁.trans (hd n (y, 0)).1
  have h₃ := mul_le_mul_of_nonneg_left (inv_anti₀ hc (mass_lower n)) zero_le_two
  rw [rim, abs_mul, abs_mul, abs_of_pos (bell_pos y), abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity))
    (bell_pos y).le).trans_eq ?_
  unfold gaussian
  field_simp

end DoubleExp.Heat
