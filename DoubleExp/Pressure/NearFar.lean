module

public import DoubleExp.Pressure.Estimate
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local pressure from near data and a harmonic remainder

Instead of passing an improper far-field kernel integral to the limit we use the
interior estimate for the difference of the global and truncated pressures. Its
norm on the unit ball has the same R⁻² gain. All statements in this file are
spatial: no measurable choice of a family of auxiliary pressures is necessary.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open MeasureTheory Metric Set Spatial
open scoped ENNReal

def onBall {E : Type} [NormedAddCommGroup E] (f : Space → E) (q : ℝ≥0∞) (R : ℝ) :=
  eLpNorm f q (volume.restrict (ball 0 R))

def NearFar : Prop :=
  ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ {v : Space → Space} {f : Space → ℝ} {R B : ℝ},
    2 ≤ R → 0 < B → MemLp f 2 volume → Poisson v f → MemLp v (2 * 2) volume →
    eLpNorm v 3 volume ≤ ENNReal.ofReal B →
    onBall f (3 / 2) 1 ≤ ENNReal.ofReal C * onBall v 3 R ^ 2 + ENNReal.ofReal (L * (B / R) ^ 2)

variable {f g : Space → ℝ} {v : Space → Space} {B H R C : ℝ}

theorem unit_from_sup (hf : MemLp f 2 volume) :
    onBall f (3 / 2) 1 ≤ onBall f ⊤ 1 * ENNReal.ofReal (volumeFactor ^ 2) := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : (3 / 2 : ℝ≥0∞) ≤ ⊤)
    (hf.restrict (ball 0 1)).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    ENNReal.toReal_top, div_zero, sub_zero, show (1 / (3 / 2) : ℝ) = 1 / 3 * 2 by norm_num,
    ENNReal.rpow_mul, ENNReal.rpow_ofNat, ball_volume _ zero_lt_one, one_mul,
    ← ENNReal.ofReal_pow volumeFactor_pos.le] at he
  exact he

theorem harmonic_bound (h : InteriorAt H) (hh : 0 < H) (hr : 2 ≤ R)
    (hf : MemLp f 2 volume) (he : Harmonic (ball 0 R) f)
    (hbig : onBall f (3 / 2) R ≤ ENNReal.ofReal (C * B ^ 2)) :
    onBall f (3 / 2) 1 ≤ ENNReal.ofReal ((H * C * volumeFactor ^ 2) * (B / R) ^ 2) := by
  have hp : 0 < R := by linarith
  have hi := (h R f hp he (half_mem hf R)).trans (mul_le_mul_right hbig _)
  have hs : ball (0 : Space) 1 ⊆ ball 0 (R / 2) := ball_subset_ball (by linarith)
  have hu : onBall f ⊤ 1 ≤ _ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hs)).trans hi
  refine (unit_from_sup hf).trans ((mul_le_mul_left hu _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' (sq_nonneg _)]
  congr 1
  ring

theorem remainder_size (hc : 0 < C) (hf : eLpNorm f (3 / 2) volume ≤ ENNReal.ofReal (C * B ^ 2))
    (hg : eLpNorm g (3 / 2) volume ≤ ENNReal.ofReal (C * B ^ 2)) (R : ℝ) :
    onBall (f - g) (3 / 2) R ≤ ENNReal.ofReal (2 * C * B ^ 2) := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((eLpNorm_sub_le half_ge_one).trans ((add_le_add hf hg).trans_eq ?_))
  rw [mul_assoc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]

theorem near_far (interior : Interior) (solve : Solver (3 / 2)) : NearFar := by
  obtain ⟨H, hh, h⟩ := interior
  obtain ⟨C, hc, hC⟩ := solve
  have hv := volumeFactor_pos
  refine ⟨C, H * (2 * C) * volumeFactor ^ 2, hc, by positivity, ?_⟩
  intro v f R B hr hb hf he h₄ hB
  have h₃ : MemLp v 3 volume := hB.trans_lt ENNReal.ofReal_lt_top
  rw [Stopping.twice_half] at hC
  obtain ⟨g, hg, hg', hge⟩ := hC v h₄ h₃
  have hfg := poisson_unique ⟨H, hh, h⟩ hf hg he hge
  have hbound : eLpNorm f (3 / 2) volume ≤ ENNReal.ofReal (C * B ^ 2) := by
    rw [eLpNorm_congr_ae hfg, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hb.le]
    exact hg'.trans (mul_le_mul_right (ENNReal.pow_le_pow_left hB) _)
  have hm : NullMeasurableSet (ball (0 : Space) R) volume := measurableSet_ball.nullMeasurableSet
  obtain ⟨n, hn, hn', hne⟩ := hC _ (h₄.indicator hm) (h₃.indicator hm)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm] at hn'
  have hnB : eLpNorm n (3 / 2) volume ≤ ENNReal.ofReal (C * B ^ 2) := by
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hb.le]
    exact hn'.trans (mul_le_mul_right (ENNReal.pow_le_pow_left
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hB)) _)
  have hu := harmonic_bound h hh hr (hf.sub hn) (harmonic_indicator hf hn he hne)
    (remainder_size hc hbound hnB R)
  have hi : onBall f (3 / 2) 1 ≤ onBall n (3 / 2) 1 + onBall (f - n) (3 / 2) 1 := by
    simpa only [onBall, add_sub_cancel] using eLpNorm_add_le (f := n) (g := f - n)
      (μ := volume.restrict (ball 0 1)) half_ge_one
  exact hi.trans (add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn') hu)

end DoubleExp.Elliptic
