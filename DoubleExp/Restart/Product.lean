module

public import DoubleExp.Calculus.Gradient
public import DoubleExp.Restart.Multiplier
public import DoubleExp.Restart.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From unweighted regularity to the normalized bounds

At included time endpoints the time derivative is the derivative within [0,1]. These
estimates concern the product with the transverse multiplier and are independent of the
particular way in which the unweighted field is obtained.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Set Real

theorem multiplier_grad_le {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (z : SpaceTime) :
    √(gradSq (multiplier ρ) z) ≤ multiplier ρ z / 2 :=
  sqrt_le_iff.mpr ⟨half_pos (multiplier_pos hρ z) |>.le, multiplier_grad hρ h1 z⟩

/-- The two estimates just before the sectional bound in §5.2. -/
theorem weighted_product {D : Set Space} {w : Velocity} {z : SpaceTime} {ρ : ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (D ×ˢ Icc 0 1)) (hz : z ∈ D ×ˢ Icc 0 1)
    (hheat : ‖backwardHeat (Icc 0 1) w z‖ ≤ ‖w z‖ + gradNorm w z)
    (hreg : ‖w z‖ + gradNorm w z ≤ 1) :
    let v := multiplier ρ • w
    ‖backwardHeat (Icc 0 1) v z‖ ≤ 4 * ‖v z‖ + 2 * gradNorm v z ∧
      ‖v z‖ + gradNorm v z ≤ 4 * multiplier ρ z := by
  let a := multiplier ρ
  have ha : 0 < a z := multiplier_pos hρ z
  have hg : √(gradSq a z) ≤ a z / 2 := multiplier_grad_le hρ h1 z
  have hl : |lap a z| ≤ 2 * a z := multiplier_lap hρ h1 z
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) a (D ×ˢ Icc 0 1) := (multiplier_smooth ρ).contDiffOn
  have hp := grad_smul_bounds hD hsm hw hz ha.le
  have hnorm : ‖(a • w) z‖ = a z * ‖w z‖ := norm_smul_of_nonneg ha.le _
  have hgrad := mul_le_mul_of_nonneg_right hg (norm_nonneg (w z))
  have hcross := (mixed_norm a w z).trans (mul_le_mul_of_nonneg_right hg (gradNorm_nonneg w z))
  have hterm : ‖backwardHeat (Icc 0 1) (a • w) z‖ ≤
      a z * ‖backwardHeat (Icc 0 1) w z‖ + |lap a z| * ‖w z‖ +
        2 * ‖∑ i : Fin 3, dx i a z • dx i w z‖ := by
    have hprod := heat_smul_static (amplitude ρ) hD uniqueDiffOn_Icc_zero_one
      (Weight.amplitude_smooth ρ) hw hz
    change backwardHeat _ (a • w) z = a z • backwardHeat (Icc 0 1) w z + lap a z • w z +
      (2 : ℝ) • ∑ i : Fin 3, dx i a z • dx i w z at hprod
    rw [hprod]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_smul_of_nonneg ha.le, norm_smul, Real.norm_eq_abs]
    · rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  change ‖backwardHeat (Icc 0 1) (a • w) z‖ ≤ 4 * ‖(a • w) z‖ + 2 * gradNorm (a • w) z ∧
    ‖(a • w) z‖ + gradNorm (a • w) z ≤ 4 * a z
  rw [hnorm]
  constructor
  · linarith only [hterm, hcross, mul_le_mul_of_nonneg_left hheat ha.le,
      mul_le_mul_of_nonneg_right hl (norm_nonneg (w z)), hp.2, hgrad]
  · linarith only [hp.1, hgrad, mul_le_mul_of_nonneg_left hreg ha.le,
      mul_nonneg ha.le (gradNorm_nonneg w z), ha]

/-- Sufficient conditions on the rescaled vorticity before multiplying by the weight. -/
structure ProfileBounds (w : Velocity) (ℓ U ρ : ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) w (inputRegion ℓ U ρ)
  heat : ∀ z ∈ inputRegion ℓ U ρ, ‖backwardHeat (Icc 0 1) w z‖ ≤ ‖w z‖ + gradNorm w z
  small : ∀ z ∈ inputRegion ℓ U ρ, ‖w z‖ + gradNorm w z ≤ 1

theorem controls_of_profile {w : Velocity} {ℓ U ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (h : ProfileBounds w ℓ U ρ) : Controls (multiplier ρ • w) ℓ U ρ := by
  have hs := h.smooth
  unfold inputRegion at hs
  have hp := fun z (hz : z ∈ inputRegion ℓ U ρ) ↦
    weighted_product (isOpen_slab _ _) hρ h1 hs hz (h.heat z hz) (h.small z hz)
  refine ⟨(multiplier_smooth ρ).contDiffOn.smul h.smooth, ?_, ?_⟩
  · intro z hz
    refine (hp z hz).1.trans ?_
    linarith only [norm_nonneg ((multiplier ρ • w) z), gradNorm_nonneg (multiplier ρ • w) z]
  · intro z hz
    refine (energy_le_square _ _).trans ?_
    have hsq := (sq_le_sq₀ (add_nonneg (norm_nonneg _) (gradNorm_nonneg _ _))
      (by have := multiplier_pos hρ z; positivity)).mpr (hp z hz).2
    rw [mul_pow, multiplier_sq hρ] at hsq
    linarith only [hsq]

end DoubleExp.Restart
