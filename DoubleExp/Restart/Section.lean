module

public import DoubleExp.Restart.Transfer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dimension-two bound giving the sectional constant 128

The paper uses polar coordinates. Instead dilate by √2 and dominate by the product
of two one-dimensional exponentials. This gives 8 in place of 2π; the non-strict
inequality in the input of Proposition 4.3 is important here.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real
open scoped ENNReal

theorem line_mass : (∫⁻ x : ℝ, ENNReal.ofReal (exp (-|x|))) = 2 := by
  have h : (∫ x : ℝ, exp (-|x|)) = 2 := by
    rw [integral_comp_abs (f := fun t ↦ exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  have hi : Integrable (fun x : ℝ ↦ exp (-|x|)) volume := by
    by_contra hn
    rw [integral_undef hn] at h
    norm_num at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun _ ↦ (exp_pos _).le)), h, ENNReal.ofReal_ofNat]

theorem two_coordinates :
    MeasurePreserving (fun q : ℝ × ℝ ↦ (!₂[q.1, q.2] : Transverse)) volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  exact h

theorem product_majorant (q : ℝ × ℝ) :
    transverseWeight (√2 • (!₂[q.1, q.2] : Transverse)) ≤ exp (-|q.1|) * exp (-|q.2|) := by
  rw [transverseWeight, ← exp_add, exp_le_exp, ← neg_add, neg_le_neg_iff]
  apply le_sqrt_of_sq_le
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (|q.1| + |q.2|) ^ 2 ≤ 1 + 2 * (q.1 ^ 2 + q.2 ^ 2)
  nlinarith only [sq_nonneg (|q.1| - |q.2|), sq_abs q.1, sq_abs q.2]

theorem transverse_mass : (∫⁻ ξ, ENNReal.ofReal (transverseWeight ξ)) ≤ 8 := by
  have hρ : 0 < √(2 : ℝ) := by positivity
  rw [dilate_transverse hρ, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  let f := fun ξ : Transverse ↦ ENNReal.ofReal (transverseWeight (√2 • ξ))
  have h := lintegral_map_le f two_coordinates.aemeasurable
  rw [two_coordinates.map_eq] at h
  have hprod := h.trans (lintegral_prod_le (μ := volume) (ν := volume)
    (fun q : ℝ × ℝ ↦ f !₂[q.1, q.2]))
  have hfour : (∫⁻ ξ, f ξ) ≤ 4 := by
    calc
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal (exp (-|x|)) * ENNReal.ofReal (exp (-|y|)) := by
        refine hprod.trans (lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_)
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (product_majorant (x, y))
      _ = 4 := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, line_mass]
        rw [lintegral_mul_const' _ _ (by norm_num), line_mass]
        norm_num
  exact (mul_le_mul_of_nonneg_left hfour zero_le).trans (by norm_num)

/-- The factor ρ³ is not the transverse Jacobian. After changing just the two transverse
variables the expression still has a factor ρ. -/
theorem section_mass {ρ : ℝ} (hρ : 0 < ρ) :
    (∫⁻ Ξ : Transverse, ENNReal.ofReal (16 * ρ ^ 3 * transverseWeight (ρ • Ξ))) =
      ENNReal.ofReal (16 * ρ) * ∫⁻ ξ, ENNReal.ofReal (transverseWeight ξ) := by
  rw [dilate_transverse hρ (fun ξ ↦ ENNReal.ofReal (transverseWeight ξ)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * ρ), show 16 * ρ * ρ ^ 2 = 16 * ρ ^ 3 by ring,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (by positivity)

theorem section_bound {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (g : Transverse → ℝ)
    (h : ∀ Ξ, g Ξ ≤ 16 * ρ ^ 3 * transverseWeight (ρ • Ξ)) :
    (∫⁻ Ξ, ENNReal.ofReal (g Ξ)) ≤ 128 := by
  refine (lintegral_mono fun Ξ ↦ ENNReal.ofReal_le_ofReal (h Ξ)).trans ?_
  rw [section_mass hρ]
  have h16 := ENNReal.ofReal_le_ofReal (show 16 * ρ ≤ 16 by linarith)
  exact (mul_le_mul h16 transverse_mass zero_le zero_le).trans (by norm_num)

end DoubleExp.Restart
