module

public import DoubleExp.Smallness.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior L² in time, L⁶ in space bound

Use a second spatial cutoff supported in the 15/16 ball and equal to one on
the 7/8 ball. Only the two quantities already bounded by the local energy
estimate occur, with absolute constants independent of the auxiliary fields.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Spatial Energy
open scoped ENNReal Topology

def inner : ℝ := 7 / 8
def χ : ContDiffBump (0 : Space) := ⟨inner, 29 / 32, by norm_num [inner], by norm_num [inner]⟩
def sixFactor : ℝ := (sobolevConstant : ℝ) ^ 2 * 4
def sixCost (M K : ℝ) := 1 + sixFactor * (1 + K ^ 2) * M

variable {u : Velocity} {p : Pressure} {E M K t : ℝ}

theorem inner_lt : inner < radius := by norm_num [inner, radius]
theorem inner_pos : 0 < inner := by norm_num [inner]
theorem sixFactor_nonneg : 0 ≤ sixFactor := by unfold sixFactor; positivity
theorem sixCost_pos (hm : 0 < M) (K : ℝ) : 0 < sixCost M K := by
  have := sixFactor_nonneg
  unfold sixCost
  positivity

theorem χ_outer {x : Space} (hx : x ∉ B radius) : (χ : Space → ℝ) =ᶠ[𝓝 x] 0 := by
  have h : x ∉ tsupport (χ : Space → ℝ) := by
    rw [χ.tsupport_eq]
    exact fun he ↦ hx (closedBall_subset_ball (by norm_num [χ, radius] : χ.rOut < radius) he)
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

theorem χ_test : Test univ (static χ) := by
  refine ⟨(χ.contDiff.comp contDiff_fst).contDiffOn, closedBall 0 radius,
    isCompact_closedBall _ _, ?_⟩
  exact fun _ _ _ hx ↦ (χ_outer fun h ↦ hx (ball_subset_closedBall h)).eq_of_nhds

theorem χ_bound : ∃ K : ℝ, 0 < K ∧ ∀ z, √(gradSq (static χ) z) ≤ K := by
  have hg := χ_test.grad_sq univ_interval
  obtain ⟨L, hl⟩ := (hg.supp.slice (mem_univ 0)).exists_bound_of_continuous
    (slice_continuous hg.smooth (mem_univ 0))
  refine ⟨1 + √L, by positivity, fun z ↦ ?_⟩
  have he : gradSq (static χ) z ≤ L := (le_abs_self _).trans (hl z.1)
  exact (sqrt_le_sqrt he).trans (le_add_of_nonneg_left zero_le_one)

theorem Core.truncated (h : Core u p) : Test univ (localize χ u) := by
  refine ⟨χ_test.smooth.smul h.vel, closedBall 0 radius, isCompact_closedBall _ _, ?_⟩
  intro s _ x hx
  exact (local_zero (z := (x, s)) u (χ_outer fun h ↦ hx (ball_subset_closedBall h))).1

theorem Core.local_six (h : Core u p) (hk : 0 < K) (hb : ∀ z, √(gradSq (static χ) z) ≤ K)
    (t : ℝ) : six u (B inner) t ≤ (sobolevConstant : ℝ≥0∞) *
      (eLpNorm (fun y ↦ gradNorm u (y, t)) 2 (volume.restrict (B radius)) +
        ENNReal.ofReal K * eLpNorm (fun y ↦ u (y, t)) 2 (volume.restrict (B radius))) := by
  have he : (fun y ↦ u (y, t)) =ᵐ[volume.restrict (B inner)] (fun y ↦ localize χ u (y, t)) := by
    have hm : MeasurableSet (B inner) := measurableSet_ball
    filter_upwards [ae_restrict_mem hm] with y hy
    exact (localize_same (z := (y, t)) u (χ.eventuallyEq_one_of_mem_ball hy)).1.symm
  rw [six, eLpNorm_congr_ae he]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((test_sobolev h.truncated (mem_univ t)).trans (mul_le_mul_right ?_ _))
  have hm : MeasurableSet (B radius) := measurableSet_ball
  have hu := slice_continuous h.vel (mem_univ t)
  have hi := (aestronglyMeasurable_indicator_iff hm).mpr (hu.aestronglyMeasurable (μ :=
    volume.restrict (B radius)))
  have hw := continuous_grad univ_interval h.truncated.smooth (mem_univ t)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  apply grad_sum_bound hw.aestronglyMeasurable hi hk.le
  intro y
  rw [abs_of_nonneg (gradNorm_nonneg _ _)]
  by_cases hy : y ∈ B radius
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    have hh := grad_smul_bounds (z := (y, t)) isOpen_univ χ_test.smooth h.vel (whole _)
      (show 0 ≤ static χ (y, t) from χ.nonneg)
    exact hh.1.trans (add_le_add (mul_le_of_le_one_left (gradNorm_nonneg _ _) χ.le_one)
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  · have hh := (local_zero (z := (y, t)) u (χ_outer hy)).2.1
    simp [gradNorm, gradSq, hh, hy]

theorem Core.six_square (h : Core u p) (hk : 0 < K) (hb : ∀ z, √(gradSq (static χ) z) ≤ K)
    (hu : Budget u E M) (ht : t ∈ innerTimes) :
    six u (B inner) t ^ 2 ≤ ENNReal.ofReal sixFactor * (dissipation u (B radius) t +
      ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (M * E ^ 2)) := by
  refine (ENNReal.pow_le_pow_left (h.local_six hk hb t)).trans ?_
  rw [mul_pow, sixFactor, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc]
  apply mul_le_mul_right
  refine (sq_add _ _).trans ?_
  rw [mul_pow, dissipation_sq univ_interval h.vel (mem_univ t),
    ← kinetic_sq h.vel (mem_univ t), ENNReal.ofReal_pow hk.le]
  exact mul_le_mul_right (add_le_add_right (mul_le_mul_right (hu.kinetic t ht) _) _) _

theorem Core.six_time (h : Core u p) (hk : 0 < K) (hb : ∀ z, √(gradSq (static χ) z) ≤ K)
    (hm : 0 < M) (hu : Budget u E M) : (∫⁻ t in innerTimes, six u (B inner) t ^ 2) ≤
      ENNReal.ofReal (sixCost M K * E ^ 2) := by
  have hv : volume innerTimes ≤ 1 := by norm_num [innerTimes, Real.volume_Icc, radius]
  refine (setLIntegral_mono' (show MeasurableSet innerTimes from measurableSet_Icc)
    (fun _ ht ↦ h.six_square hk hb hu ht)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    setLIntegral_const]
  refine (mul_le_mul_right (add_le_add hu.loss (mul_le_of_le_one_right' hv)) _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul sixFactor_nonneg]
  apply ENNReal.ofReal_le_ofReal
  unfold sixCost
  linarith only [sq_nonneg E]

end DoubleExp.Smallness
