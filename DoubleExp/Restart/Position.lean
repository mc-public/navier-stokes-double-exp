module

public import DoubleExp.Restart.Time
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving from physical space to the translated longitudinal and transverse coordinates -/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real Metric
open scoped ENNReal

def chart (P : Stop) (q : ℝ × Transverse) : Space := P.x + join (4 + q.1) q.2

/-- First split a Euclidean space into its coordinates, then insert the first coordinate.
This establishes the exact volume normalization, not just equivalence of null sets. -/
theorem join_preserving :
    MeasurePreserving (fun q : ℝ × Transverse ↦ join q.1 q.2) volume volume := by
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin 2))
  have hi := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have h := (PiLp.volume_preserving_toLp (Fin 3)).comp (hi.comp hp)
  convert h using 1
  funext q
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem chart_preserving (P : Stop) : MeasurePreserving (chart P) volume volume := by
  have ht := (measurePreserving_add_left volume (4 : ℝ)).prod
    (MeasurePreserving.id (volume : Measure Transverse))
  exact (measurePreserving_add_left volume P.x).comp (join_preserving.comp ht)

/-- No measurability hypothesis on a velocity slice is needed for this direction. -/
theorem chart_integral_le (P : Stop) (f : Space → ℝ≥0∞) :
    (∫⁻ x, f x) ≤ ∫⁻ z : ℝ, ∫⁻ ξ : Transverse, f (chart P (z, ξ)) := by
  have h := lintegral_map_le f (chart_preserving P).aemeasurable
  rw [(chart_preserving P).map_eq] at h
  exact h.trans (lintegral_prod_le (fun q ↦ f (chart P q)))

theorem distance_sq (P : Stop) (A z : ℝ) (ξ : Transverse) :
    dist (chart P (z, ξ)) (P.target A) ^ 2 =
      (4 + z - distanceScale A) ^ 2 + ‖ξ‖ ^ 2 := by
  rw [dist_eq_norm, chart, Stop.target, add_sub_add_left_eq_sub,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [join, Fin.sum_univ_succ, EuclideanSpace.single, PiLp.single_apply]

theorem distance_large {A : ℝ} (hA : 2 ≤ A) : 32 ≤ distanceScale A := by
  calc
    (32 : ℝ) = 2 ^ 5 := by norm_num
    _ ≤ A ^ 5 := pow_le_pow_left₀ (by norm_num) hA 5
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ A) (show 5 ≤ D₀ + 150 by decide)

theorem ball_position {P : Stop} {A z : ℝ} {ξ : Transverse} (hA : 2 ≤ A)
    (h : chart P (z, ξ) ∈ P.targetBall A) :
    distanceScale A / 3 < z ∧ z < 2 * distanceScale A ∧ ‖ξ‖ ≤ distanceScale A / 2 := by
  have hd := distance_large hA
  have hdist := mem_ball.mp h
  have hs := (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans hdist.le)).mpr hdist
  rw [distance_sq] at hs
  have hw : |4 + z - distanceScale A| < distanceScale A / 2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by linarith)).mp
    rw [sq_abs]
    linarith only [hs, sq_nonneg ‖ξ‖]
  obtain ⟨hl, hu⟩ := abs_lt.mp hw
  refine ⟨by linarith, by linarith, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg ξ) (by linarith)).mp
  linarith only [hs, sq_nonneg (4 + z - distanceScale A)]

theorem ball_inside {P : Stop} {A z : ℝ} {ξ : Transverse} {j : ℕ} (hA4 : 4 ≤ A)
    (hj : j ≤ maxSteps A) (h : chart P (z, ξ) ∈ P.targetBall A) :
    z ∈ Ioo (64 * lower j) (η * upper (slabWidth A) j / 4) := by
  have hA : 2 ≤ A := by linarith
  obtain ⟨hl, hu, _⟩ := ball_position hA h
  have ha : 0 < A := by linarith
  have hd : 0 < distanceScale A := by linarith [distance_large hA]
  constructor
  · have hnum : (192 : ℝ) ≤ A ^ 150 :=
      le_trans (by norm_num : (192 : ℝ) ≤ 2 ^ 150) (pow_le_pow_left₀ (by norm_num) hA 150)
    have hlarge : 192 * lower j ≤ distanceScale A := by
      unfold distanceScale
      rw [pow_add, mul_comm (A ^ D₀)]
      exact mul_le_mul hnum (lower_reserve hA hj) (lower_pos j).le (pow_pos ha _).le
    linarith only [hlarge, hl]
  · have hnum : 8 ≤ η * A ^ 25 := by
      exact le_trans (by norm_num [η] : (8 : ℝ) ≤ η * 4 ^ 25)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hA4 25) eta_pos.le)
    have hlarge := mul_le_mul_of_nonneg_right hnum hd.le
    rw [mul_assoc] at hlarge
    have hbound := hlarge.trans (mul_le_mul_of_nonneg_left (upper_reserve hA hj) eta_pos.le)
    linarith only [hu, hbound]

end DoubleExp.Restart
