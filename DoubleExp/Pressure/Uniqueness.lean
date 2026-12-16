module

public import DoubleExp.Pressure.Localize
public import DoubleExp.Analysis.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixing the pressure gauge by the original spatial L² hypothesis

The only elliptic input here is a local, scale-invariant interior bound for weakly
harmonic scalar functions. We prove global uniqueness by exhausting space with a
countable family of balls. In particular the exceptional set is independent of radius.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open Set MeasureTheory Real Metric Spatial Filter
open scoped ENNReal

def InteriorAt (H : ℝ) : Prop :=
  ∀ (R : ℝ) (f : Space → ℝ), 0 < R → Harmonic (ball 0 R) f →
    MemLp f (3 / 2) (volume.restrict (ball 0 R)) →
    eLpNorm f ⊤ (volume.restrict (ball 0 (R / 2))) ≤
      ENNReal.ofReal (H / R ^ 2) * eLpNorm f (3 / 2) (volume.restrict (ball 0 R))

def Interior : Prop := ∃ H : ℝ, 0 < H ∧ InteriorAt H

variable {f g : Space → ℝ} {v : Space → Space} {R H : ℝ}

theorem half_le_two : (3 / 2 : ℝ≥0∞) ≤ 2 := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  norm_num

theorem half_mem (hf : MemLp f 2 volume) (R : ℝ) :
    MemLp f (3 / 2) (volume.restrict (ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hf.restrict _).mono_exponent half_le_two

def linearFactor (f : Space → ℝ) := (eLpNorm f 2 volume).toReal * (1 + volumeFactor)

theorem linear_nonneg (f : Space → ℝ) : 0 ≤ linearFactor f := by
  have := volumeFactor_pos
  unfold linearFactor
  positivity

theorem volume_sixth (hr : 1 ≤ R) :
    volume (ball (0 : Space) R) ^ (1 / 6 : ℝ) ≤ ENNReal.ofReal ((1 + volumeFactor) * R) := by
  have hR := zero_lt_one.trans_le hr
  have hv := volumeFactor_pos
  rcases le_total (volume (ball (0 : Space) R)) 1 with h | h
  · refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
    rw [ENNReal.one_rpow, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (by linarith) hr)
  · refine (ENNReal.rpow_le_rpow_of_exponent_le h
      (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)).trans ?_
    rw [ball_volume _ hR]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem linear_growth (hf : MemLp f 2 volume) (hr : 1 ≤ R) :
    eLpNorm f (3 / 2) (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal (linearFactor f * R) := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ half_le_two
    (hf.restrict (ball 0 R)).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofNat, show (1 / (3 / 2) - 1 / 2 : ℝ) = 1 / 6 by norm_num] at he
  rw [linearFactor, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact he.trans (mul_le_mul (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (volume_sixth hr) zero_le zero_le)

theorem interior_decay (h : InteriorAt H) (hh : 0 < H) (hf : MemLp f 2 volume)
    (he : Harmonic univ f) (hr : 1 ≤ R) :
    ∀ᵐ x ∂(volume : Measure Space), x ∈ ball 0 (R / 2) → ‖f x‖ ≤ H * linearFactor f / R := by
  have hR := zero_lt_one.trans_le hr
  have hi := h R f hR (harmonic_restrict he (subset_univ _)) (half_mem hf R)
  have hu := hi.trans (mul_le_mul_right (linear_growth hf hr) _)
  have ha := linear_nonneg f
  rw [eLpNorm_exponent_top (hf.restrict _).aestronglyMeasurable,
    ← ENNReal.ofReal_mul (by positivity),
    show H / R ^ 2 * (linearFactor f * R) = H * linearFactor f / R by field_simp] at hu
  apply (ae_restrict_iff' measurableSet_ball).mp
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ H * linearFactor f / R)).mp
  rw [ofReal_norm]
  exact hx.trans hu

theorem harmonic_zero (input : Interior) (hf : MemLp f 2 volume) (he : Harmonic univ f) :
    f =ᵐ[volume] 0 := by
  obtain ⟨H, hh, h⟩ := input
  have hu := ae_all_iff.mpr fun n : ℕ ↦ interior_decay h hh hf he
    (show (1 : ℝ) ≤ (n : ℝ) + 1 by simp)
  filter_upwards [hu] with x hx
  change f x = 0
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (max (2 * ‖x‖) (H * linearFactor f / ‖f x‖))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn'
  have hl := hx n (mem_ball_zero_iff.mpr (by linarith))
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ hp] at h₂
  linarith only [hl, h₂, hp]

theorem poisson_unique (input : Interior) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : Poisson v f) (h' : Poisson v g) : f =ᵐ[volume] g := by
  have he := harmonic_zero input (hf.sub hg) (harmonic_sub hf hg h h' (Set.eqOn_refl _ _))
  exact he.mono fun _ hx ↦ sub_eq_zero.mp hx

end DoubleExp.Elliptic
