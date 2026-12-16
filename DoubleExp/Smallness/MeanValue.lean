module

public import DoubleExp.Smallness.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A mean-value identity that does not choose a representative in time

For each fixed inner point, differentiate the radial average in inverse radius.
The derivative is zero by the distributional harmonic identity, with domination
on a single compact ball. Only the smooth pressure, not the rough harmonic
difference, will be evaluated by shrinking the radius to zero.
-/

public section
noncomputable section
namespace DoubleExp.Smallness.Radial

open MeasureTheory Set Metric Real Filter Elliptic
open scoped Topology ENNReal

variable {f : Space → ℝ} {x : Space} {a : ℝ}

theorem density_cont (x : Space) (a : ℝ) : Continuous (density x a) :=
  continuous_const.mul (k_smooth.continuous.comp (by unfold zoom; fun_prop))

theorem change_cont (x : Space) : Continuous (Function.uncurry (change x)) := by
  have hk := k_smooth.continuous
  have hd := k_smooth.continuous_fderiv (by simp)
  unfold Function.uncurry change zoom
  fun_prop

theorem weighted_integrable (hf : LocallyIntegrable f volume) (x : Space) (ha : 1 / 2 < a) :
    Integrable (fun y ↦ density x a y * f y) volume :=
  hf.integrable_smul_left_of_hasCompactSupport (density_cont x a)
    (HasCompactSupport.intro (isCompact_closedBall x (1 / 16)) fun _ hy ↦ density_outside ha hy)

theorem avg_deriv (hf : LocallyIntegrable f volume) (x : Space) (ha : 1 / 2 < a) :
    HasDerivAt (fun b ↦ avg b f x) (∫ y, change x a y * f y) a := by
  let D := closedBall x (1 / 16)
  let I := Icc ((1 / 2 + a) / 2) (a + 1)
  have hI : I ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hm : MeasurableSet D := hD.measurableSet
  have hi := (hf.integrableOn_isCompact hD).norm
  obtain ⟨K, hk⟩ := (isCompact_Icc.prod hD).exists_bound_of_continuousOn
    ((change_cont x).continuousOn (s := I ×ˢ D))
  have hb : Integrable (D.indicator (fun y ↦ K * ‖f y‖)) volume :=
    (integrable_indicator_iff hm).mpr (hi.const_mul K)
  have he : Continuous (change x a) := (change_cont x).comp (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (fun y ↦ density x b y * f y) volume :=
    Eventually.of_forall fun b ↦ (density_cont x b).aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b y ↦ density x b y * f y) (F' := fun b y ↦ change x b y * f y) hI hmeas
    (weighted_integrable hf x ha) (he.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    ?_ hb (ae_of_all _ fun y b _ ↦ (density_deriv x y b).mul_const (f y))).2
  refine ae_of_all _ fun y b hb' ↦ ?_
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hk (b, y) ⟨hb', hy⟩) (norm_nonneg _)
  · have hp : 1 / 2 < b := by linarith [hb'.1]
    rw [indicator_of_notMem hy, change_outside hp hy, zero_mul, norm_zero]

theorem mean_value (hf : LocallyIntegrable f volume) (hh : Harmonic (B inner) f)
    (hx : x ∈ region) (ha : 1 / 2 < a) : avg a f x = avg 1 f x := by
  have he (b : ℝ) (hb : b ∈ Ioi (1 / 2 : ℝ)) : HasDerivAt (fun c ↦ avg c f x) 0 b := by
    have hd := avg_deriv hf x hb
    have hz := hh (probe x b) (probe_smooth x b) (probe_compact x hb)
      ((probe_support x hb).trans (inside hx))
    have heq : (∫ y, change x b y * f y) = 0 := by
      simp_rw [change_eq, neg_mul, mul_comm _ (f _)]
      rw [integral_neg, hz, neg_zero]
    rwa [heq] at hd
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun b hb ↦ (he b hb).differentiableAt.differentiableWithinAt)
    (fun b hb ↦ (he b hb).deriv) ha (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2 : ℝ))

theorem avg_difference {p : Space → ℝ} (hp : Continuous p) (hf : MemLp f 2 volume)
    (hh : Harmonic (B inner) (p - f)) (ha : 1 / 2 < a) :
    EqOn (avg a p - avg 1 p) (avg a f - avg 1 f) region := by
  have hi := hf.locallyIntegrable (by norm_num)
  intro x hx
  have hs (b : ℝ) (hb : 1 / 2 < b) : avg b (p - f) x = avg b p x - avg b f x := by
    simp only [avg, Pi.sub_apply, mul_sub]
    exact integral_sub (weighted_integrable hp.locallyIntegrable x hb)
      (weighted_integrable hi x hb)
  have he := mean_value (hp.locallyIntegrable.sub hi) hh hx ha
  rw [hs a ha, hs 1 (by norm_num)] at he
  rw [Pi.sub_apply, Pi.sub_apply]
  linarith only [he]

end DoubleExp.Smallness.Radial
