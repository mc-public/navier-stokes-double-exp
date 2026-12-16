module

public import DoubleExp.Stopping.Small
public import DoubleExp.Count.Slabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The L¹ density budget on [-2,0]

The pressure multiplier estimate is a named proposition, not a new assumption on
classical solutions. Only the exponent 3/2 is used for the stopping rule.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set Real MeasureTheory
open scoped ENNReal

/-- The pressure estimate to prove in Appendix A, in the a.e. form sufficient for
time integration. The constant does not depend on any classical solution norm. -/
def PressureBound (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (u : Velocity) (p : Pressure), a < b →
    ClassicalOn u p (Icc a b) → ∀ᵐ t ∂volume.restrict (Icc a b),
      eLpNorm (fun x ↦ p (x, t)) q volume ≤ ENNReal.ofReal C * (sliceNorm u (2 * q) t) ^ 2

namespace Stopping

variable {A C : ℝ} {u : Velocity} {p : Pressure} {s : ℝ}

def cost (C : ℝ) := 1 + C ^ (3 / 2 : ℝ)

theorem cost_pos (hc : 0 < C) : 0 < cost C := by unfold cost; positivity

theorem twice_half : (2 : ℝ≥0∞) * (3 / 2) = 3 := by
  rw [mul_comm]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

theorem pressure_slice (ha : 0 ≤ A) (hc : 0 < C)
    (hp : AEStronglyMeasurable (fun x ↦ p (x, s)) volume)
    (hu : sliceNorm u 3 s ≤ ENNReal.ofReal A)
    (h : eLpNorm (fun x ↦ p (x, s)) (3 / 2) volume ≤
      ENNReal.ofReal C * sliceNorm u (2 * (3 / 2)) s ^ 2) :
    (∫⁻ x, ‖p (x, s)‖ₑ ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (C ^ (3 / 2 : ℝ) * A ^ 3) := by
  rw [twice_half] at h
  have hh := h.trans (mul_le_mul_right (ENNReal.pow_le_pow_left hu) _)
  rw [pressure_power hp]
  refine (ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num,
    ENNReal.rpow_ofNat, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ha,
    ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num)]

theorem density_bound {J : Set ℝ} (ha : 2 ≤ A) (hc : 0 < C)
    (hv : Conj.Smooth J u) (hp : Conj.Smooth J p) (hs : s ∈ J)
    (hu : sliceNorm u 3 s ≤ ENNReal.ofReal A)
    (h : eLpNorm (fun x ↦ p (x, s)) (3 / 2) volume ≤
      ENNReal.ofReal C * sliceNorm u (2 * (3 / 2)) s ^ 2) :
    (∫⁻ x, amount u p (x, s)) ≤ ENNReal.ofReal (cost C * A ^ 3) := by
  have hm := (Conj.slice_continuous hv hs).aestronglyMeasurable (μ := volume)
  have hh := (Conj.slice_continuous hp hs).aestronglyMeasurable (μ := volume)
  have h₁ := Count.total_le ha hm hu
  have h₂ := pressure_slice (p := p) (by linarith : 0 ≤ A) hc hh hu h
  simp only [amount_split]
  rw [lintegral_add_left' (hm.eNorm.pow_const (3 : ℕ))]
  have he : (∫⁻ x, ‖u (x, s)‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal (A ^ 3) := by
    simpa only [Count.cube, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h₁
  have hA : 0 < A := by linarith
  rw [cost, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add he h₂

theorem density_slice (ha : 2 ≤ A) (hc : 0 < C) (data : OneScale A u p)
    (hs : s ∈ Icc (-2 : ℝ) 0)
    (h : eLpNorm (fun x ↦ p (x, s)) (3 / 2) volume ≤
      ENNReal.ofReal C * sliceNorm u (2 * (3 / 2)) s ^ 2) :
    (∫⁻ x, amount u p (x, s)) ≤ ENNReal.ofReal (cost C * A ^ 3) := by
  obtain ⟨hv, hp, _⟩ := data.1 (-2) 0 (by norm_num) Subset.rfl
  exact density_bound ha hc hv.1 hp.1 hs (data.2.1 s hs) h

theorem amount_measurable (data : OneScale A u p) :
    AEMeasurable (amount u p) (volume.restrict full) := by
  obtain ⟨hu, hp, _⟩ := data.1 (-2) 0 (by norm_num) Subset.rfl
  have hm : MeasurableSet full := MeasurableSet.prod MeasurableSet.univ measurableSet_Icc
  have hv := hu.1.continuousOn.aestronglyMeasurable (μ := volume) hm
  have hh := hp.1.continuousOn.aestronglyMeasurable (μ := volume) hm
  simp_rw [show amount u p = fun z ↦ ‖u z‖ₑ ^ (3 : ℕ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) from
    funext (amount_split u p)]
  exact (hv.eNorm.pow_const _).add (hh.eNorm.pow_const _)

theorem total_mass (pressure : PressureBound (3 / 2)) : ∃ D : ℝ, 0 < D ∧
    ∀ {A : ℝ} {u : Velocity} {p : Pressure}, 2 ≤ A → OneScale A u p → TotalMass A D u p := by
  obtain ⟨C, hc, h⟩ := pressure
  have hp := cost_pos hc
  refine ⟨2 * cost C, by positivity, ?_⟩
  intro A u p ha data
  have ht := h (-2) 0 u p (by norm_num) data.1
  have hm := amount_measurable data
  unfold TotalMass full strip
  unfold full strip at hm
  rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl, ← Measure.prod_restrict,
    Measure.restrict_univ] at hm ⊢
  rw [lintegral_prod_symm _ hm]
  have he : ∀ᵐ s ∂volume.restrict (Icc (-2 : ℝ) 0),
      (∫⁻ x, amount u p (x, s)) ≤ ENNReal.ofReal (cost C * A ^ 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ht] with s hs hh
    exact density_slice ha hc data hs hh
  refine (lintegral_mono_ae he).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 0 - -2)]
  congr 1
  ring

end Stopping

/-- The stopping lemma with the two remaining analytic inputs explicit. -/
theorem stopping_of_pressure (small : LocalSmallness) (pressure : PressureBound (3 / 2)) :
    StoppingPoint := by
  obtain ⟨ε, he, hb⟩ := Stopping.bad_mass small
  obtain ⟨D, hd, ht⟩ := Stopping.total_mass pressure
  refine ⟨D / ε, max 4 (D / ε), div_pos hd he, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro A u p hA data
  obtain ⟨ha, hc⟩ := max_le_iff.mp hA
  exact Stopping.stop_of_bounds ha hd he hc data (hb data) (ht (by linarith) data)

end DoubleExp
