module

public import DoubleExp.Smallness.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A quadratic local remainder without joint selection of Riesz representatives

Let P be the actual smooth pressure. If P-f is weakly harmonic on B₇/₈, then
the difference of two radial averages of P equals that of f on B₃/₄. Shrink
one averaging radius only on the smooth side, and use Young and Fatou on the
other side. This gives a fixed, time-compatible remainder P-A₁P.
-/

public section
noncomputable section
namespace DoubleExp.Smallness.Radial

open MeasureTheory Set Metric Real Filter Elliptic Scale
open scoped Topology ENNReal

variable {f p : Space → ℝ} {a : ℝ}

theorem avg_blend (ha : 0 < a) (p : Space → ℝ) (x : Space) :
    avg a p x = Heat.blend k p (x, a⁻¹) := by
  have hl := inv_pos.mpr ha
  have hi := place_measurable x hl
  have he := hi.integral_map (μ := volume) (fun y ↦ density x a y * p y)
  rw [volume_map x hl, abs_of_pos (by positivity), integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), inv_pow, inv_inv, smul_eq_mul] at he
  have hs (y : Space) : zoom x a (place x a⁻¹ y) = y := by
    rw [zoom, place, add_sub_cancel_left, smul_inv_smul₀ ha.ne']
  have he' (y : Space) : density x a (place x a⁻¹ y) * p (place x a⁻¹ y) =
      a ^ 3 * (k y * p (place x a⁻¹ y)) := by rw [density, hs, mul_assoc]
  simp_rw [he'] at he
  rw [integral_const_mul _ (fun y ↦ k y * p (place x a⁻¹ y))] at he
  exact mul_left_cancel₀ (pow_pos ha 3).ne' he

theorem avg_continuous (hp : ContDiff ℝ (⊤ : ℕ∞) p) (ha : 0 < a) : Continuous (avg a p) := by
  have hs := Heat.smooth k_smooth k_compact hp
  rw [show avg a p = (fun x ↦ Heat.blend k p (x, a⁻¹)) from funext (avg_blend ha p)]
  exact hs.continuous.comp (continuous_id.prodMk continuous_const)

theorem avg_limit (hp : ContDiff ℝ (⊤ : ℕ∞) p) (x : Space) :
    Tendsto (fun n : ℕ ↦ avg (n + 1) p x) atTop (𝓝 (p x)) := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have he := Conj.Cut.factor_limit
    unfold Conj.Cut.factor at he
    simpa only [one_div] using he
  have hi := (Heat.smooth k_smooth k_compact hp).continuous.continuousAt
    (x := (x, (0 : ℝ)))
  have he := hi.tendsto.comp ((tendsto_const_nhds (x := x)).prodMk_nhds ht)
  rw [Heat.initial probability] at he
  exact he.congr' (Eventually.of_forall fun n ↦ (avg_blend (by positivity) p x).symm)

theorem difference_bound (hy : Young) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (hh : Harmonic (B inner) (p - f)) (ha : 1 / 2 < a) :
    eLpNorm (avg a p - avg 1 p) (3 / 2) (volume.restrict region) ≤
      2 * eLpNorm f (3 / 2) volume := by
  have hr : MeasurableSet region := measurableSet_ball
  have he := avg_difference hp.continuous h₂ hh ha
  rw [eLpNorm_congr_ae (he.aeEq_restrict hr), two_mul]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((eLpNorm_sub_le q_ge_one).trans ?_)
  exact add_le_add (contraction hy (by linarith) hf) (contraction hy zero_lt_one hf)

theorem small_remainder (hy : Young) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (hh : Harmonic (B inner) (p - f)) :
    eLpNorm (p - avg 1 p) (3 / 2) (volume.restrict region) ≤ 2 * eLpNorm f (3 / 2) volume := by
  let F := fun n : ℕ ↦ avg (n + 1) p - avg 1 p
  have hc := avg_continuous hp zero_lt_one
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict region) :=
    ((avg_continuous hp (by positivity : 0 < (n : ℝ) + 1)).sub hc).aestronglyMeasurable
  have he (n : ℕ) : eLpNorm (F n) (3 / 2) (volume.restrict region) ≤
      2 * eLpNorm f (3 / 2) volume :=
    difference_bound hy hp hf h₂ hh (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht (x : Space) : Tendsto (fun n ↦ F n x) atTop (𝓝 ((p - avg 1 p) x)) :=
    (avg_limit hp x).sub tendsto_const_nhds
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ (hp.continuous.sub hc).aestronglyMeasurable
    (ae_of_all _ ht)).trans ?_
  exact (liminf_le_limsup_of_frequently_le (Eventually.of_forall he).frequently).trans_eq
    tendsto_const_nhds.limsup_eq

end DoubleExp.Smallness.Radial
