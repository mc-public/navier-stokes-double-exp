module

public import PoolProbe.HeatConvolve
public import PoolProbe.VelocityCutoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quadratic norm of the principal heat term -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Smallness Conj Energy Elliptic
open scoped ENNReal

def principalFlux (u : Velocity) (p : Pressure) (i j : Fin 3) : ScalarField :=
  -(velocityCut * stress u p i j)

def principal (u : Velocity) (p : Pressure) (i : Fin 3) : ScalarField :=
  ∑ j : Fin 3, conv (lag (dKernel j)) (timeWindow (principalFlux u p i j))

theorem principal_test {u : Velocity} {p : Pressure} (h : Core u p) (i j : Fin 3) :
    Test univ (principalFlux u p i j) :=
  (test_mul velocityCut_test.toTest (stress_smooth h i j)).neg

theorem velocityCut_support {z : SpaceTime} (hz : z.1 ∉ Radial.region) : velocityCut z = 0 := by
  exact velocityCut_outer z.1 (fun hx ↦ hz
    (closedBall_subset_ball (by norm_num : (11 / 16 : ℝ) < 3 / 4) hx)) z.2

theorem principal_cut_norm {u : Velocity} {p : Pressure} (h : Core u p) (i j : Fin 3) :
    eLpNorm (timeWindow (principalFlux u p i j)) (3 / 2) volume ≤
      eLpNorm (stress u p i j) (3 / 2) (volume.restrict interiorDomain) := by
  have hm : MeasurableSet interiorDomain := measurableSet_ball.prod measurableSet_Ioo
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  apply eLpNorm_mono (window_measurable (principal_test h i j)).aestronglyMeasurable
  intro z
  by_cases hz : z ∈ univ ×ˢ times 1
  · rw [timeWindow, indicator_of_mem hz, principalFlux, Pi.neg_apply, norm_neg, Pi.mul_apply,
      norm_mul, Real.norm_of_nonneg (velocityCut_range z).1]
    by_cases hw : z ∈ interiorDomain
    · rw [indicator_of_mem hw]
      exact mul_le_of_le_one_left (norm_nonneg _) (velocityCut_range z).2
    · rw [velocityCut_support (fun h ↦ hw ⟨h, hz.2⟩), zero_mul, indicator_of_notMem hw, norm_zero]
  · rw [timeWindow, indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

theorem tensor_bound {u : Velocity} (hu : Continuous u) (i j : Fin 3) :
    eLpNorm (tensor u i j) (3 / 2) (volume.restrict interiorDomain) ≤ unitNorm u 3 ^ 2 := by
  have he := eLpNorm_norm_rpow (p := 3 / 2) u
    (hu.aestronglyMeasurable (μ := volume.restrict (Q 1))) (by norm_num : (0 : ℝ) < 2)
  have heq : (3 / 2 : ℝ≥0∞) * 2 = 3 := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((2 : ℝ≥0∞)⁻¹),
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  simp only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, heq, ENNReal.rpow_ofNat] at he
  have hs : interiorDomain ⊆ Q 1 := fun _ hz ↦ ⟨ball_subset_ball (by norm_num) hz.1, hz.2⟩
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hs)).trans ?_
  rw [unitNorm, ← he]
  have hc (k : Fin 3) : Continuous (component u k) := (EuclideanSpace.proj k).continuous.comp hu
  apply eLpNorm_mono ((hc i).mul (hc j)).aestronglyMeasurable
  intro z
  change ‖u z i * u z j‖ ≤ ‖‖u z‖ ^ 2‖
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

theorem principal_flux_bound {u : Velocity} {p : Pressure} {C E : ℝ}
    (h : Controlled E u p) (hs : SplitAt p E C) (hc : 0 ≤ C) (i j : Fin 3) :
    eLpNorm (timeWindow (principalFlux u p i j)) (3 / 2) volume ≤
      ENNReal.ofReal ((1 + C) * E ^ 2) := by
  have he : eLpNorm (if j = i then quadraticPart p else 0 : ScalarField)
      (3 / 2) (volume.restrict interiorDomain) ≤ ENNReal.ofReal (C * E ^ 2) := by
    split
    · exact hs.quadratic
    · rw [eLpNorm_zero]; exact zero_le
  have hb := (tensor_bound h.velocity.continuous i j).trans (ENNReal.pow_le_pow_left h.speed_bound)
  rw [← ENNReal.ofReal_pow h.nonneg] at hb
  refine (principal_cut_norm h.toCore i j).trans ((eLpNorm_add_le q_ge_one).trans ?_)
  rw [add_mul, one_mul, ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hc (sq_nonneg _))]
  exact add_le_add hb he

def lagCost : ℝ≥0∞ := ∑ j : Fin 3, eLpNorm (lag (dKernel j)) 1 volume

theorem lagCost_finite : lagCost < ⊤ := by
  exact ENNReal.sum_lt_top.mpr fun i _ ↦
    ((memLp_one_iff_integrable.mpr (causal_derivative_integrable i)).eLpNorm_ne_top).lt_top

theorem principal_bound {u : Velocity} {p : Pressure} {C E : ℝ}
    (h : Controlled E u p) (hs : SplitAt p E C) (hc : 0 ≤ C) (i : Fin 3) :
    eLpNorm (principal u p i) (3 / 2) volume ≤ lagCost * ENNReal.ofReal ((1 + C) * E ^ 2) := by
  unfold principal lagCost
  rw [Finset.sum_mul]
  refine (eLpNorm_sum_le q_ge_one).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (flux_young (principal_test h.toCore i j) j).trans
    (mul_le_mul_right (principal_flux_bound h hs hc i j) _)

theorem principal_quadratic : ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i,
      eLpNorm (principal u p i) (3 / 2) volume ≤ ENNReal.ofReal (D * E ^ 2) := by
  obtain ⟨C, hc, hC⟩ := local_pressure
  let D := (1 + lagCost.toReal) * (1 + C)
  have hL := ENNReal.toReal_nonneg (a := lagCost)
  refine ⟨D, by unfold D; positivity, fun {_ _ _} h i ↦ (principal_bound h (hC h) hc.le i).trans ?_⟩
  have hn := lagCost_finite.ne
  have hk : lagCost ≤ ENNReal.ofReal (1 + lagCost.toReal) := calc
    lagCost = ENNReal.ofReal lagCost.toReal := (ENNReal.ofReal_toReal hn).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_left hk _).trans_eq (by
    dsimp only [D]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc])

end DoubleExp.Pool.HeatKernel
