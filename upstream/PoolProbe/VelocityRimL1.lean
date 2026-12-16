module

public import PoolProbe.VelocityRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # L¹ sizes of the compact cutoff errors, with constants independent of the solution -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Smallness Conj
open scoped ENNReal

def innerVolume := (volume : Measure SpaceTime).restrict interiorDomain
def volumeCost (q : ℝ≥0∞) := (innerVolume univ ^ (1 - 1 / q.toReal : ℝ)).toReal
def commonCost := 1 + volumeCost 3 + volumeCost (3 / 2)

theorem innerVolume_finite : IsFiniteMeasure innerVolume := by
  have hc := (isCompact_closedBall (0 : Space) (3 / 4)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
  have hs : interiorDomain ⊆ closedBall 0 (3 / 4) ×ˢ Icc (-1 : ℝ) 0 := by
    intro z hz
    have ht : z.2 ∈ Ioo (-1 : ℝ) 0 := by simpa only [unit_times] using hz.2
    exact ⟨ball_subset_closedBall hz.1, ht.1.le, ht.2.le⟩
  exact isFiniteMeasure_restrict.mpr
    ((measure_mono hs).trans_lt (hc.measure_lt_top (μ := volume))).ne

theorem inner_lone {V : Type} [NormedAddCommGroup V] {f : SpaceTime → V} {q : ℝ≥0∞} {A : ℝ}
    (hq : 1 ≤ q) (ha : 0 ≤ A) (he : 0 ≤ 1 - 1 / q.toReal) (hf : MemLp f q innerVolume)
    (hb : eLpNorm f q innerVolume ≤ ENNReal.ofReal A) :
    (∫ z, ‖f z‖ ∂innerVolume) ≤ volumeCost q * A := by
  have := innerVolume_finite
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf.aestronglyMeasurable
  have hh := hi.trans (mul_le_mul_left hb _)
  have ht : innerVolume univ ^ (1 - 1 / q.toReal : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top _ _)
  rw [ENNReal.toReal_one, one_div_one, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable hq), mul_comm (ENNReal.ofReal A),
    ← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ha)] at hh
  exact hh

theorem velocity_inner_norm {u : Velocity} {p : Pressure} {E : ℝ} (h : Controlled E u p) :
    eLpNorm u 3 innerVolume ≤ ENNReal.ofReal E := by
  have hs : interiorDomain ⊆ Q 1 := fun _ hz ↦ ⟨ball_subset_ball (by norm_num) hz.1, hz.2⟩
  exact (eLpNorm_mono_measure u (Measure.restrict_mono_set _ hs)).trans h.speed_bound

theorem stress_inner_norm {u : Velocity} {p : Pressure} {C E : ℝ}
    (h : Controlled E u p) (hs : SplitAt p E C) (hc : 0 ≤ C) (i j : Fin 3) :
    eLpNorm (stress u p i j) (3 / 2) innerVolume ≤ ENNReal.ofReal ((1 + C) * E) := by
  have he : eLpNorm (if j = i then quadraticPart p else 0 : ScalarField) (3 / 2) innerVolume ≤
      ENNReal.ofReal (C * E ^ 2) := by
    split
    · exact hs.quadratic
    · rw [eLpNorm_zero]; exact zero_le
  have hb := (tensor_bound h.velocity.continuous i j).trans (ENNReal.pow_le_pow_left h.speed_bound)
  rw [← ENNReal.ofReal_pow h.nonneg] at hb
  have hE := h.nonneg
  have h₁ := h.small
  have hg : E ^ 2 ≤ E := by rw [pow_two]; exact mul_le_of_le_one_right hE h₁
  refine (eLpNorm_add_le q_ge_one).trans ((add_le_add hb he).trans ?_)
  rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hc (sq_nonneg _)), ← one_add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg (by positivity))

theorem stressSize_lone {u : Velocity} {p : Pressure} {C E : ℝ} (h : Controlled E u p)
    (hs : SplitAt p E C) (hc : 0 ≤ C) (i : Fin 3) :
    Integrable (interiorDomain.indicator (stressSize u p i)) volume ∧
      (∫ z, interiorDomain.indicator (stressSize u p i) z) ≤
        commonCost * (3 * (1 + C) + 1) * E := by
  have := innerVolume_finite
  have hv := velocity_inner_norm h
  have hu : MemLp u 3 innerVolume := hv.trans_lt ENNReal.ofReal_lt_top
  have hp (j : Fin 3) := stress_inner_norm h hs hc i j
  have hm (j : Fin 3) : MemLp (stress u p i j) (3 / 2) innerVolume :=
    (hp j).trans_lt ENNReal.ofReal_lt_top
  have hi := (hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 3)).norm
  have hi' (j : Fin 3) := ((hm j).integrable q_ge_one).norm
  have hsum := integrable_finsetSum Finset.univ (fun j _ ↦ hi' j)
  have hd : MeasurableSet interiorDomain := measurableSet_ball.prod measurableSet_Ioo
  refine ⟨(integrable_indicator_iff hd).mpr (hsum.add hi), ?_⟩
  rw [integral_indicator hd]
  change (∫ z, stressSize u p i z ∂innerVolume) ≤ _
  unfold stressSize
  rw [integral_add hsum hi, integral_finsetSum _ (fun j _ ↦ hi' j)]
  have hA := h.nonneg
  have hB : 0 ≤ (1 + C) * E := by positivity
  have hv' := inner_lone (by norm_num : (1 : ℝ≥0∞) ≤ 3) hA (by norm_num) hu hv
  have hp' (j : Fin 3) := inner_lone q_ge_one hB (by norm_num [ENNReal.toReal_div]) (hm j) (hp j)
  refine (add_le_add (Finset.sum_le_sum fun j _ ↦ hp' j) hv').trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold commonCost volumeCost
  have h₁ : 0 ≤ (innerVolume univ ^ (1 - 1 / (3 : ℝ≥0∞).toReal : ℝ)).toReal := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ (innerVolume univ ^ (1 - 1 / (3 / 2 : ℝ≥0∞).toReal : ℝ)).toReal :=
    ENNReal.toReal_nonneg
  nlinarith only [hA, hB, h₁, h₂, mul_nonneg h₁ hB, mul_nonneg h₂ hA]

theorem rim_lone : ∃ L : ℝ, 0 < L ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i,
    (∀ j, Integrable (timeWindow (rimFlux u i j)) volume ∧
      (∫ w, ‖timeWindow (rimFlux u i j) w‖) ≤ L * E) ∧
    (Integrable (timeWindow (rimSource u p i)) volume ∧
      (∫ w, ‖timeWindow (rimSource u p i) w‖) ≤ L * E) := by
  obtain ⟨C, hc, hC⟩ := local_pressure
  obtain ⟨K, hK, hk⟩ := cutSize_bound
  have hV : 0 < commonCost := by unfold commonCost volumeCost; positivity
  let L := 2 * K * commonCost * (3 * (1 + C) + 1)
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro u p E h i
  obtain ⟨hi, he⟩ := stressSize_lone h (hC h) hc.le i
  have hgi := hi.const_mul (2 * K)
  have hnon (z : SpaceTime) : 0 ≤ 2 * K * interiorDomain.indicator (stressSize u p i) z :=
    mul_nonneg (by positivity) (indicator_nonneg (fun z _ ↦ stressSize_nonneg u p i z) z)
  have haux {F : ScalarField} (hF : Test univ F)
      (hF' : ∀ z, ‖timeWindow F z‖ ≤ 2 * K * interiorDomain.indicator (stressSize u p i) z) :
      Integrable (timeWindow F) volume ∧ (∫ w, ‖timeWindow F w‖) ≤ L * E := by
    have hb := hgi.mono' (window_measurable hF).aestronglyMeasurable (ae_of_all _ hF')
    refine ⟨hb, (integral_mono hb.norm hgi hF').trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by dsimp [L]; ring)
  exact ⟨fun j ↦ haux (rimFlux_test h.toCore i j) fun z ↦ (rim_pointwise hK.le hk i z).1 j,
    haux (rimSource_test h.toCore i) fun z ↦ (rim_pointwise hK.le hk i z).2⟩

end DoubleExp.Pool.HeatKernel
