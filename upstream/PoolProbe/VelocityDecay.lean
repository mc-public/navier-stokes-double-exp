module

public import DoubleExp.Smallness.VelocityBridge
public import PoolProbe.VelocityRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Close the first velocity estimate and activate the scale iteration -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Smallness
open scoped ENNReal

theorem conv_measurable {a b : ScalarField} (ha : Measurable a) (hb : Measurable b) :
    StronglyMeasurable (conv a b) := by
  have h : Measurable (fun w : SpaceTime × SpaceTime ↦ a w.1 * b (w.2 - w.1)) :=
    (ha.comp measurable_fst).mul (hb.comp (measurable_snd.sub measurable_fst))
  exact h.stronglyMeasurable.integral_prod_left'

theorem principal_measurable {u : Velocity} {p : Pressure} (h : Core u p) (i : Fin 3) :
    StronglyMeasurable (principal u p i) := by
  unfold principal
  exact Finset.stronglyMeasurable_sum _ fun j _ ↦ conv_measurable
    (lag_measurable (dKernel_continuous_pos j)) (window_measurable (principal_test h i j))

def principalVector (u : Velocity) (p : Pressure) : Velocity :=
  ∑ i : Fin 3, fun z ↦ principal u p i z • (EuclideanSpace.single i 1 : Space)

theorem principalVector_measurable {u : Velocity} {p : Pressure} (h : Core u p) :
    AEStronglyMeasurable (principalVector u p) volume := by
  unfold principalVector
  exact (Finset.stronglyMeasurable_sum _ fun i _ ↦
    (principal_measurable h i).smul_const (EuclideanSpace.single i 1 : Space)).aestronglyMeasurable

theorem principalVector_bound {u : Velocity} {p : Pressure} (h : Core u p) {A : ℝ}
    (hb : ∀ i, eLpNorm (principal u p i) (3 / 2) volume ≤ ENNReal.ofReal A) :
    eLpNorm (principalVector u p) (3 / 2) volume ≤ ENNReal.ofReal (3 * A) := by
  unfold principalVector
  refine (eLpNorm_sum_le q_ge_one).trans
    ((Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal A) fun i _ ↦ ?_).trans_eq ?_)
  · refine (eLpNorm_mono ((principal_measurable h i).smul_const
      (EuclideanSpace.single i 1 : Space)).aestronglyMeasurable fun z ↦ ?_).trans (hb i)
    rw [norm_smul, show ‖(EuclideanSpace.single i 1 : Space)‖ = 1 by simp [EuclideanSpace.single],
      mul_one]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]

theorem vector_error {u : Velocity} {p : Pressure} (z : SpaceTime) {B : ℝ}
    (h : ∀ i, ‖u z i - principal u p i z‖ ≤ B) :
    ‖u z - principalVector u p z‖ ≤ 3 * B := by
  have he : u z - principalVector u p z =
      ∑ i, (u z i - principal u p i z) • (EuclideanSpace.single i 1 : Space) := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Spatial.expand, principalVector,
      Finset.sum_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ ?_).trans_eq ?_)
  · rw [norm_smul, show ‖(EuclideanSpace.single i 1 : Space)‖ = 1 by simp [EuclideanSpace.single],
      mul_one]
    exact h i
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

theorem heat_velocity_pieces : VelocityPieces := by
  obtain ⟨A, hA, hP⟩ := principal_quadratic
  obtain ⟨D, hD, hR⟩ := first_remainder
  refine ⟨3 * A, 3 * D, by positivity, by positivity, ?_⟩
  intro u p E h
  refine ⟨principalVector u p, principalVector_measurable h.toCore, ?_, ?_⟩
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((principalVector_bound h.toCore (hP h)).trans_eq
        (congrArg ENNReal.ofReal (mul_assoc _ _ _).symm))
  · intro z hz
    have hx : z.1 ∈ closedBall 0 (1 / 2) := ball_subset_closedBall hz.1
    have ht : z.2 ∈ Icc (-(1 / 4) : ℝ) 0 :=
      ⟨by linarith [hz.2.1], hz.2.2.le⟩
    exact (vector_error z fun i ↦ hR h i hx ht).trans_eq (mul_assoc _ _ _).symm

theorem velocity_decay : VelocityDecay := velocity_decay_from_pieces heat_velocity_pieces

theorem heat_scale_decay : ScaleDecay := iterate_of_velocity velocity_decay

end DoubleExp.Pool.HeatKernel
