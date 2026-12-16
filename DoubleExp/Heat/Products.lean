module

public import DoubleExp.Heat.Balance
public import DoubleExp.Energy.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hölder estimates for the terms of the perturbation energy

One product bound handles the comparison error as well as all boundary terms.
The remaining bulk term is estimated only from above, after absorbing one copy
of the weighted dissipation pointwise.
-/

public section
noncomputable section
namespace DoubleExp.Heat

open Real MeasureTheory Set Conj Energy
open scoped ENNReal

theorem holder_three_half : ENNReal.HolderTriple 3 (3 / 2) 1 := by
  have hh := zero_lt_one.trans_le Elliptic.half_ge_one
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by simp [hh.ne'])]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

theorem holder_three_six : ENNReal.HolderTriple 3 6 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

theorem total_product {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Space → E} {g : Space → F} {P Q : ℝ≥0∞}
    [ENNReal.HolderTriple P Q 1] {a b K : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Continuous f) (hg : Continuous g) (h₁ : eLpNorm f P volume ≤ ENNReal.ofReal a)
    (h₂ : eLpNorm g Q volume ≤ ENNReal.ofReal b) {φ : ScalarField} {s : ℝ}
    (h : ∀ y, |φ (y, s)| ≤ K * (‖f y‖ * ‖g y‖)) : |total φ s| ≤ K * (a * b) := by
  let G := fun y ↦ ‖f y‖ • g y
  have hG : Continuous G := hf.norm.smul hg
  have hu : eLpNorm G 1 volume ≤ ENNReal.ofReal a * ENNReal.ofReal b := by
    have he := eLpNorm_smul_le_mul_eLpNorm (p := P) (q := Q) (r := 1)
      hf.norm.aestronglyMeasurable (hg.aestronglyMeasurable (μ := volume))
    rw [eLpNorm_norm f hf.aestronglyMeasurable] at he
    exact he.trans (mul_le_mul h₁ h₂ zero_le zero_le)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K * (a * b)),
    ENNReal.ofReal_mul hK, ENNReal.ofReal_mul ha, ← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (mul_le_mul_right hu _))
  rw [eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK, Real.norm_eq_abs]
  unfold G
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h y)

theorem error_point (v e : Velocity) (z : SpaceTime) :
    |pairingError v e z| ≤ ‖v z‖ * ‖e z‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [component, abs_mul, EuclideanSpace.norm_eq, Real.norm_eq_abs]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem component_grad {v : Velocity} (hv : Smooth radii v) {z : SpaceTime} (hz : z ∈ strip radii)
    (i : Fin 3) : √(gradSq (component v i) z) ≤ gradNorm v z := by
  apply sqrt_le_sqrt
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [dx_component j i hv hz]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2

theorem transfer_point (U a : Velocity) {v : Velocity} (hv : Smooth radii v)
    {z : SpaceTime} (hz : z ∈ strip radii) :
    |transfer U a v z| ≤ 3 * (‖U z‖ * ‖a z‖) * gradNorm v z := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin 3, ‖a z‖ * (‖U z‖ * gradNorm v z)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, ← Real.norm_eq_abs (component a i z)]
    have he := (advect_bound U (component v i) z).trans
      (mul_le_mul_of_nonneg_left (component_grad hv hz i) (norm_nonneg _))
    exact mul_le_mul (PiLp.norm_apply_le _ _) he (abs_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    exact le_of_eq (by ring)

theorem bulk_point (U a : Velocity) {v : Velocity} (hv : Smooth radii v) {z : SpaceTime}
    (hz : z ∈ strip radii) (R : ℝ) :
    bulk (test R) U a v z ≤ 9 * ‖‖U z‖ • a z‖ ^ 2 := by
  have h₀ := (le_abs_self _).trans (transfer_point U a hv hz)
  have h₁ : 2 * transfer U a v z - gradSq v z ≤ 9 * (‖U z‖ * ‖a z‖) ^ 2 := by
    linarith only [h₀, gradNorm_sq v z, sq_nonneg (gradNorm v z - 3 * (‖U z‖ * ‖a z‖))]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (test_range R z).1
  have h₃ := mul_le_of_le_one_left (by positivity : 0 ≤ 9 * (‖U z‖ * ‖a z‖) ^ 2) (test_range R z).2
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  simp only [bulk, loss, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  linarith only [h₂, h₃]

theorem total_upper {φ : ScalarField} {s : ℝ} (hφ : Test radii φ) (hs : s ∈ radii) :
    ENNReal.ofReal (total φ s) ≤ ∫⁻ y, ENNReal.ofReal (φ (y, s)) := by
  rw [total, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hφ.integrable hs)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

end DoubleExp.Heat
