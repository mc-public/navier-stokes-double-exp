module

public import DoubleExp.Smallness.Gradient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable time envelope and the cubic spatial gain

Control the spatial L¹ norm of the pressure in L^(3/2) of time. On the smaller
cylinder its lift to a spatially constant function gains a factor r². The
pointwise increment adds another r. The pressure mean is changed only later.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Real Metric Set MeasureTheory Spatial Radial
open scoped ENNReal

def unitNorm {V : Type} [NormedAddCommGroup V] (f : SpaceTime → V) (q : ℝ≥0∞) :=
  eLpNorm f q (volume.restrict (Q 1))

def timeNorm (g : ℝ → ℝ) := eLpNorm g (3 / 2) (volume.restrict (times 1))
def regularCost (K : ℝ) := K * volumeFactor ^ 2 * volumeFactor

variable {p : Pressure} {r K : ℝ}

theorem regularCost_pos (h : KernelBound K) : 0 < regularCost K :=
  mul_pos (mul_pos h.pos (pow_pos volumeFactor_pos 2)) volumeFactor_pos

theorem magnitude_slice (hp : Continuous p) (t : ℝ) :
    ‖magnitude p t‖ₑ ≤ ENNReal.ofReal volumeFactor * spatialNorm p (3 / 2) 1 t := by
  have hc : Continuous (slice p t) := hp.comp (continuous_id.prodMk continuous_const)
  have hm := hc.aestronglyMeasurable (μ := volume.restrict (B 1))
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ q_ge_one hm
  rw [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 / 1 - 1 / (3 / 2) : ℝ) = 1 / 3 by norm_num, B, ball_volume 0 zero_lt_one,
    one_mul, mul_comm] at hh
  rw [Real.eNorm_eq_ofReal (magnitude_nonneg _ _), magnitude,
    ofReal_integral_eq_lintegral_ofReal (magnitude_integrable hp t)
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
  simp only [ofReal_norm]
  exact hh

theorem magnitude_time (hp : Continuous p) :
    timeNorm (magnitude p) ≤ ENNReal.ofReal volumeFactor * unitNorm p (3 / 2) := by
  have hm := magnitude_measurable hp
  rw [timeNorm, unitNorm, ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 3 / 2),
    ← Stopping.pressure_power hm.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← Stopping.pressure_power hp.aestronglyMeasurable]
  change _ ≤ _ * ∫⁻ z in B 1 ×ˢ times 1, ‖p z‖ₑ ^ (3 / 2 : ℝ) ∂volume.prod volume
  rw [setLIntegral_prod_symm _ (hp.aestronglyMeasurable.eNorm.pow_const _),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro t
  have hc : Continuous (slice p t) := hp.comp (continuous_id.prodMk continuous_const)
  have he := Stopping.pressure_power (hc.aestronglyMeasurable (μ := volume.restrict (B 1)))
  have hh := ENNReal.rpow_le_rpow (magnitude_slice hp t) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), spatialNorm, ← he] at hh
  exact hh

theorem time_subset (hr : 0 < r) (hl : r ≤ 1) : times r ⊆ times 1 := by
  intro t ht
  exact ⟨by linarith [ht.1, pow_le_pow_left₀ hr.le hl 2], ht.2⟩

theorem lift_norm {g : ℝ → ℝ} (hg : StronglyMeasurable g) (hr : 0 < r) (J : Set ℝ) :
    eLpNorm (g ∘ Prod.snd) (3 / 2) (volume.restrict (B r ×ˢ J)) =
      ENNReal.ofReal ((r * volumeFactor) ^ 2) * eLpNorm g (3 / 2) (volume.restrict J) := by
  rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl, ← Measure.prod_restrict,
    ← eLpNorm_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable,
    Measure.map_snd_prod, Measure.restrict_apply_univ,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by finiteness), smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofNat, show (1 / (3 / 2) : ℝ) = 1 / 3 * 2 by norm_num,
    ENNReal.rpow_mul, ENNReal.rpow_ofNat, B, ball_volume 0 hr,
    ENNReal.ofReal_pow (mul_pos hr volumeFactor_pos).le]

theorem KernelBound.variation_norm (h : KernelBound K) (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hr : 0 < r) (hl : r ≤ 1 / 2) :
    eLpNorm (Smallness.variation p) (3 / 2) (volume.restrict (Q r)) ≤
      ENNReal.ofReal (regularCost K * r ^ 3) * unitNorm p (3 / 2) := by
  have hm : MeasurableSet (Q r) := measurableSet_ball.prod measurableSet_Ioo
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := magnitude p ∘ Prod.snd) (c := K * r)
    (variation_continuous hp).aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) hm).mono fun _ hz ↦ h.variation hp.continuous hl hz) (3 / 2)
  refine he.trans ?_
  have hz : Q r = B r ×ˢ times r := rfl
  have ht := time_subset hr (by linarith)
  have hu := (eLpNorm_mono_measure (magnitude p) (p := 3 / 2)
    (Measure.restrict_mono_set volume ht)).trans (magnitude_time hp.continuous)
  rw [hz, lift_norm (magnitude_measurable hp.continuous) hr]
  refine (mul_le_mul_right (mul_le_mul_right hu _) _).trans_eq ?_
  have hk := h.pos
  rw [← mul_assoc _ (ENNReal.ofReal volumeFactor), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold regularCost
  ring

theorem KernelBound.envelope (h : KernelBound K) (hp : Continuous p) :
    ∃ g : ℝ → ℝ, StronglyMeasurable g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, ∀ x ∈ region, ∀ i, |dx i (regularPart p) (x, t)| ≤ g t) ∧
      timeNorm g ≤ ENNReal.ofReal (K * volumeFactor) * unitNorm p (3 / 2) := by
  refine ⟨K • magnitude p, (magnitude_measurable hp).const_smul K,
    fun t ↦ mul_nonneg h.pos.le (magnitude_nonneg _ t), fun t _ hx i ↦ h.partial hp hx t i, ?_⟩
  rw [timeNorm, eLpNorm_const_smul, Real.eNorm_eq_ofReal h.pos.le,
    ENNReal.ofReal_mul h.pos.le, mul_assoc]
  exact mul_le_mul_right (magnitude_time hp) _

end DoubleExp.Smallness
