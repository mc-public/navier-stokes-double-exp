module

public import DoubleExp.Weights.Exhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative control of the cutoff commutator in space-time L²

Only the energy of the untruncated field occurs on the right. No second spatial
derivative or time derivative is required to be separately square-integrable.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {V : SpaceTime → E} {z : SpaceTime}

def error (J : Set ℝ) (n : ℕ) (V : SpaceTime → E) (z : SpaceTime) : E :=
  backwardHeat J (trunc n V) z - mask n z • backwardHeat J V z

theorem mixed_bound (n : ℕ) (V : SpaceTime → E) (z : SpaceTime) :
    ‖∑ i : Fin 3, dx i (mask n) z • dx i V z‖ ≤ √(gradSq (mask n) z) * √(gradSq V z) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖dx i (mask n) z‖) (fun i ↦ ‖dx i V z‖)

theorem error_bound (h : IntervalOK J) (hV : Smooth J V) (hz : z ∈ strip J) (n : ℕ)
    {C : ℝ} (hc : 0 < C) (hg : √(gradSq (mask n) z) ≤ C * factor n)
    (hl : |lap (mask n) z| ≤ C * factor n ^ 2) :
    ‖error J n V z‖ ≤ C * factor n * (‖V z‖ + 2 * √(gradSq V z)) := by
  have hn := factor_pos n
  have hn' := factor_le n
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (by nlinarith : factor n ^ 2 ≤ factor n) hc.le)
  have hm := (mixed_bound n V z).trans (mul_le_mul_of_nonneg_right hg (sqrt_nonneg _))
  rw [error, heat_product n h hV hz, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [mul_le_mul_of_nonneg_right hl' (norm_nonneg (V z)), hm]

theorem error_sq_bound (h : IntervalOK J) (hV : Smooth J V) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z ∈ strip J,
      ‖error J n V z‖ ^ 2 ≤ C * factor n ^ 2 * energy V z := by
  obtain ⟨C, hc, hder⟩ := derivative_bounds
  refine ⟨8 * C ^ 2, by positivity, ?_⟩
  intro n z hz
  have hn := factor_pos n
  have he := error_bound h hV hz n hc (hder n z).1 (hder n z).2
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
  have hu : (‖V z‖ + 2 * √(gradSq V z)) ^ 2 ≤ 8 * energy V z := by
    refine add_sq_le.trans ?_
    rw [mul_pow, sq_sqrt (gradSq_nonneg V z), energy]
    linarith only [sq_nonneg ‖V z‖]
  refine hsq.trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

/-- A bound for the true extended nonnegative space-time square integral. -/
theorem error_tendsto (h : IntervalOK J) (hm : MeasurableSet J) (hV : Smooth J V)
    (hi : (∫⁻ z in strip J, ENNReal.ofReal (energy V z)) < ⊤) :
    Tendsto (fun n ↦ ∫⁻ z in strip J, ENNReal.ofReal (‖error J n V z‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, hc, hbound⟩ := error_sq_bound h hV
  let M := ∫⁻ z in strip J, ENNReal.ofReal (energy V z)
  have ht : Tendsto (fun n ↦ C * factor n ^ 2 * M.toReal) atTop (𝓝 0) := by
    simpa using ((factor_limit.pow 2).const_mul C).mul_const M.toReal
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall fun n ↦ ?_)
  have hc' := mul_nonneg hc.le (sq_nonneg (factor n))
  rw [ENNReal.ofReal_mul hc', ENNReal.ofReal_toReal hi.ne, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (MeasurableSet.univ.prod hm)
  intro z hz
  rw [← ENNReal.ofReal_mul hc']
  exact ENNReal.ofReal_le_ofReal (hbound n z hz)

end DoubleExp.Conj.Cut
