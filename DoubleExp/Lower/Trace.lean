module

public import DoubleExp.Lower.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual initial trace split on the fixed target ball

On the complement of the target ball we use the Gaussian loss at d/2, including
equality at its boundary. On the ball the Gaussian is at most one. Only the former
piece incurs a volume cost, which is computed in physical variables.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open MeasureTheory Set Metric Real
open scoped ENNReal

def unitVolume : ℝ := (volume (ball (0 : Space) 1)).toReal
def tailFactor (A : ℝ) := exp (-(q A / (16 * σ)))
def tailCost (A C : ℝ) :=
  tailFactor A * amplitude A C ^ 2 * ((K * distanceScale A) ^ 3 * unitVolume)

variable {A c C t : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch} {X : Space}

theorem volume_nonneg : 0 ≤ unitVolume := ENNReal.toReal_nonneg

theorem tail_nonneg (hA : 2 ≤ A) (C : ℝ) : 0 ≤ tailCost A C := by
  have hd := d_pos hA
  have hv := volume_nonneg
  have hk := K_pos
  unfold tailCost tailFactor
  positivity

theorem scaled_volume (hA : 2 ≤ A) :
    ENNReal.ofReal (ρ A ^ 3) * volume (Geometry.radial.region (radius A)) =
    ENNReal.ofReal ((K * distanceScale A) ^ 3 * unitVolume) := by
  have hr : 0 < radius A := by linarith [radius_ge hA]
  have hp := ρ_pos hA
  have hv : ENNReal.ofReal unitVolume = volume (ball (0 : Space) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  rw [Gauss.radial_region, Measure.addHaar_ball_of_pos volume _ hr,
    show Module.finrank ℝ Space = 3 by simp [Space], ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_pos hp 3).le, ← mul_pow, radius, mul_left_comm (ρ A) K,
    ρ_q hA, ENNReal.ofReal_mul' volume_nonneg, hv]

theorem tail_weight (hA : 2 ≤ A) (hx : translate P A X ∉ P.targetBall A) :
    Geometry.radial.gauss σ X ≤ tailFactor A := by
  have hd : distanceScale A / 2 ≤ ρ A * ‖X‖ := by
    rw [← translate_dist P hA]
    exact le_of_not_gt fun h ↦ hx (mem_ball.mpr h)
  have he : √(q A) / 2 ≤ ‖X‖ := by
    apply (mul_le_mul_iff_right₀ (ρ_pos hA)).mp
    rwa [← mul_div_assoc, ρ_q hA]
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ √(q A) / 2) he 2
  rw [div_pow, sq_sqrt (q_pos hA).le] at hu
  have hp := σ_pos
  change exp (-(‖X‖ ^ 2) / (4 * σ)) ≤ exp (-(q A / (16 * σ)))
  rw [exp_le_exp, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu hp.le]

def targetPreimage (P : Stop) (A : ℝ) := translate P A ⁻¹' P.targetBall A

def originalTrace (P : Stop) (u : Velocity) (A t : ℝ) (X : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (‖curl u (translate P A X, t)‖ ^ 2)

theorem inside_mass (P : Stop) (u : Velocity) (hA : 2 ≤ A) (t : ℝ) :
    ENNReal.ofReal (ρ A ^ 3) *
        ∫⁻ X : Space, (targetPreimage P A).indicator (originalTrace P u A t) X =
      enstrophy u (P.targetBall A) t := by
  have hm : MeasurableSet (targetPreimage P A) :=
    measurableSet_ball.preimage (translate_continuous P A).measurable
  rw [lintegral_indicator hm, enstrophy, change_space P hA (P.targetBall A)]
  rfl

theorem Frame.trace_point (hf : Frame A c C u p P I) (ht : t ∈ I.latter) (X : Space) :
    ENNReal.ofReal (Geometry.radial.gauss σ X * ‖profile u P A t (X, 0)‖ ^ 2) ≤
      (targetPreimage P A).indicator (originalTrace P u A t) X +
      ENNReal.ofReal (tailFactor A * amplitude A C ^ 2) := by
  by_cases hx : X ∈ targetPreimage P A
  · rw [indicator_of_mem hx, profile_at, clock, mul_zero, sub_zero, originalTrace]
    exact le_add_right (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (sq_nonneg _) (Gauss.gauss_le .radial σ_pos X)))
  · rw [indicator_of_notMem hx, zero_add]
    have hv := hf.profile_energy (z := (X, 0)) ht Gauss.initial_time
    have hu := (le_add_of_nonneg_right (gradSq_nonneg _ _)).trans hv
    have hg := tail_weight (P := P) (X := X) hf.large.two hx
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hg hu (sq_nonneg _)
      (show 0 ≤ tailFactor A from (exp_pos _).le))

theorem Frame.trace_upper (hf : Frame A c C u p P I) (ht : t ∈ I.latter) :
    ENNReal.ofReal (ρ A ^ 3) * gaussianTrace .radial (radius A) σ (profile u P A t) ≤
      enstrophy u (P.targetBall A) t + ENNReal.ofReal (tailCost A C) := by
  have hA := hf.large.two
  have he := lintegral_mono (μ := volume.restrict (Geometry.radial.region (radius A)))
    (show (fun X ↦ ENNReal.ofReal (Geometry.radial.gauss σ X * ‖profile u P A t (X, 0)‖ ^ 2)) ≤
      (fun X ↦ (targetPreimage P A).indicator (originalTrace P u A t) X +
        ENNReal.ofReal (tailFactor A * amplitude A C ^ 2)) from hf.trace_point ht)
  refine (mul_le_mul_right he _).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_add,
    mul_left_comm (ENNReal.ofReal (ρ A ^ 3)) (ENNReal.ofReal (tailFactor A * _)),
    scaled_volume hA, ← ENNReal.ofReal_mul
      (mul_nonneg (show 0 ≤ tailFactor A from (exp_pos _).le) (sq_nonneg _))]
  exact add_le_add (le_trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    (inside_mass P u hA t).le) le_rfl

end DoubleExp.Lower
