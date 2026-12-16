module

public import DoubleExp.Smallness.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The pressure inputs to the first heat representation

On the normalized data, the local rough part has quadratic cost, and a single
time function of linear cost controls each derivative of the regular part on
the entire inner ball. The estimate also covers zero unit size.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Radial Spatial
open scoped ENNReal

structure SplitAt (p : Pressure) (E C : ℝ) : Prop where
  quadratic : eLpNorm (quadraticPart p) (3 / 2) (volume.restrict interiorDomain) ≤
    ENNReal.ofReal (C * E ^ 2)
  envelope : ∃ g : ℝ → ℝ, StronglyMeasurable g ∧ (∀ t, 0 ≤ g t) ∧
    (∀ t, ∀ x ∈ region, ∀ i, |dx i (regularPart p) (x, t)| ≤ g t) ∧
    timeNorm g ≤ ENNReal.ofReal (C * E) ∧ IntegrableOn g (times 1) volume ∧
    (∫ t in times 1, g t) ≤ C * E

def SplitBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
  Controlled E u p → SplitAt p E C

theorem time_integral {g : ℝ → ℝ} {A : ℝ} (ha : 0 ≤ A) (hm : StronglyMeasurable g)
    (hb : timeNorm g ≤ ENNReal.ofReal A) :
    IntegrableOn g (times 1) volume ∧ (∫ t in times 1, g t) ≤ A := by
  have hv : volume (times 1) = 1 := by rw [unit_times, Real.volume_Ioo]; norm_num
  have : IsFiniteMeasure (volume.restrict (times 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [hv]; norm_num)
  have hf : MemLp g (3 / 2) (volume.restrict (times 1)) := hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf.integrable q_ge_one, ?_⟩
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ q_ge_one
    (hm.aestronglyMeasurable (μ := volume.restrict (times 1)))
  rw [Measure.restrict_apply_univ, hv, ENNReal.one_rpow, mul_one,
    eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable] at he
  have hi := (eNorm_integral_le_lintegral_eNorm g).trans (he.trans hb)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ha] at hi
  exact (le_abs_self _).trans hi

theorem split_bound (hq : QuadraticPressure) : SplitBound := by
  obtain ⟨L, hl, H⟩ := hq
  obtain ⟨K, hk⟩ := kernel_bound
  have hp := hk.pos
  have hv := volumeFactor_pos
  let C := max L (K * volumeFactor)
  have hc : 0 < C := hl.trans_le (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro u p E h
  have hn := h.nonneg
  constructor
  · refine (H h.toCore).trans ?_
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hn]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (ENNReal.pow_le_pow_left h.speed_bound) zero_le zero_le
  · obtain ⟨g, hm, hg, hd, hn'⟩ := hk.envelope h.pressure.continuous
    have hb : timeNorm g ≤ ENNReal.ofReal (C * E) := by
      rw [ENNReal.ofReal_mul hc.le]
      exact hn'.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _)) h.pressure_bound
        zero_le zero_le)
    exact ⟨g, hm, hg, hd, hb, time_integral (mul_nonneg hc.le hn) hm hb⟩

end DoubleExp.Smallness
