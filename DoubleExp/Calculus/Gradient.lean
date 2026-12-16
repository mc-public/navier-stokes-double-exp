module

public import DoubleExp.Calculus.Cylinder
public import DoubleExp.Local
import Mathlib.Tactic.Linarith

/-! # Euclidean estimates for first derivatives and product terms -/

@[expose] public section
noncomputable section
namespace DoubleExp

open Real Set

abbrev Columns := PiLp 2 (fun _ : Fin 3 ↦ Space)

def gradientColumns (v : Velocity) (z : SpaceTime) : Columns :=
  WithLp.toLp 2 (fun i ↦ dx i v z)

def rankOne (a : SpaceTime → ℝ) (v : Velocity) (z : SpaceTime) : Columns :=
  WithLp.toLp 2 (fun i ↦ dx i a z • v z)

theorem gradSq_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) (z : SpaceTime) : 0 ≤ gradSq f z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem gradNorm_nonneg (v : Velocity) (z : SpaceTime) : 0 ≤ gradNorm v z := sqrt_nonneg _

theorem gradNorm_sq (v : Velocity) (z : SpaceTime) : gradNorm v z ^ 2 = gradSq v z :=
  sq_sqrt (gradSq_nonneg _ _)

theorem gradientColumns_norm (v : Velocity) (z : SpaceTime) :
    ‖gradientColumns v z‖ = gradNorm v z := PiLp.norm_eq_of_L2 _

theorem rankOne_norm (a : SpaceTime → ℝ) (v : Velocity) (z : SpaceTime) :
    ‖rankOne a v z‖ = √(gradSq a z) * ‖v z‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp only [rankOne, PiLp.toLp_apply, norm_smul, mul_pow, ← Finset.sum_mul]
  change √(gradSq a z * ‖v z‖ ^ 2) = _
  rw [sqrt_mul (gradSq_nonneg a z), sqrt_sq (norm_nonneg _)]

theorem mixed_norm (a : SpaceTime → ℝ) (v : Velocity) (z : SpaceTime) :
    ‖∑ i : Fin 3, dx i a z • dx i v z‖ ≤ √(gradSq a z) * gradNorm v z := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖dx i a z‖) (fun i ↦ ‖dx i v z‖)

theorem grad_smul_bounds {D : Set Space} {J : Set ℝ} {a : SpaceTime → ℝ} {v : Velocity}
    {z : SpaceTime} (hD : IsOpen D) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (D ×ˢ J))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J)) (hz : z ∈ D ×ˢ J) (ha0 : 0 ≤ a z) :
    gradNorm (a • v) z ≤ a z * gradNorm v z + √(gradSq a z) * ‖v z‖ ∧
    a z * gradNorm v z ≤ gradNorm (a • v) z + √(gradSq a z) * ‖v z‖ := by
  have hcol : gradientColumns (a • v) z = a z • gradientColumns v z + rankOne a v z :=
    PiLp.ext fun i ↦ dx_smul i hD ha hv hz
  rw [← gradientColumns_norm, ← gradientColumns_norm, ← rankOne_norm,
    ← norm_smul_of_nonneg ha0, hcol]
  refine ⟨norm_add_le _ _, ?_⟩
  simpa only [add_sub_cancel_right] using
    norm_sub_le (a z • gradientColumns v z + rankOne a v z) (rankOne a v z)

theorem energy_le_square (v : Velocity) (z : SpaceTime) :
    energy v z ≤ (‖v z‖ + gradNorm v z) ^ 2 := by
  rw [energy, ← gradNorm_sq]
  nlinarith only [mul_nonneg (norm_nonneg (v z)) (gradNorm_nonneg v z)]

end DoubleExp
