module

public import DoubleExp.Analysis.Sobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Whole-space homogeneous Sobolev inequality on smooth H¹ slices

We remove compact support by exhausting space with cutoffs. The only error is
bounded by C/(n+1) times the L² norm of the original field. The final constant
coincides with the compact-support one; there is no L² term on the right.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open Real Set Filter MeasureTheory Conj Conj.Cut
open scoped ENNReal Topology

variable {J : Set ℝ} {s : ℝ} {v : Velocity} {K : ℝ}

theorem grad_sum_bound {w : Space → ℝ} {f : Space → Space} {g : Space → ℝ}
    (hw : AEStronglyMeasurable w volume) (hf : AEStronglyMeasurable f volume)
    (hk : 0 ≤ K) (he : ∀ y, |w y| ≤ g y + K * ‖f y‖) :
    eLpNorm w 2 volume ≤ eLpNorm g 2 volume + ENNReal.ofReal K * eLpNorm f 2 volume := by
  have hm : ∀ y, ‖w y‖ ≤ ‖(g + K • (fun x ↦ ‖f x‖)) y‖ := fun y ↦
    (he y).trans (le_abs_self _)
  refine (eLpNorm_mono hw hm).trans ((eLpNorm_add_le (by norm_num)).trans_eq ?_)
  rw [eLpNorm_const_smul, eLpNorm_norm f hf, ← ofReal_norm, Real.norm_of_nonneg hk]

theorem trunc_gradient (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J)
    (n : ℕ) (hk : 0 ≤ K) (hb : ∀ y : Space, √(gradSq (mask n) (y, s)) ≤ K) :
    gradL2 (trunc n v) s ≤ gradL2 v s + ENNReal.ofReal K * sliceNorm v 2 s := by
  have hw := continuous_grad h (trunc_test n hv).smooth hs
  apply grad_sum_bound hw.aestronglyMeasurable (slice_continuous hv hs).aestronglyMeasurable hk
  intro y
  rw [abs_of_nonneg (gradNorm_nonneg _ _)]
  obtain ⟨h₀, h₁⟩ := bounds n (y, s)
  have hu := grad_smul_bounds (z := (y, s)) isOpen_univ (mask_smooth n).contDiffOn hv
    ⟨mem_univ _, hs⟩ h₀
  exact hu.1.trans (add_le_add (mul_le_of_le_one_left (gradNorm_nonneg _ _) h₁)
    (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))

theorem trunc_fatou (hv : Smooth J v) (hs : s ∈ J) :
    sliceNorm v 6 s ≤ liminf (fun n ↦ sliceNorm (trunc n v) 6 s) atTop := by
  let w := fun (n : ℕ) (x : Space) ↦ trunc n v (x, s)
  have hm (n : ℕ) : AEStronglyMeasurable (w n) volume :=
    (slice_continuous (trunc_test n hv).smooth hs).aestronglyMeasurable
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ (slice_continuous hv hs).aestronglyMeasurable ?_
  apply ae_of_all
  intro y
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_one y] with n hn
  change v (y, s) = cutoff n y • v (y, s)
  rw [show cutoff n y = 1 from hn.eq_of_nhds, one_smul]

theorem error_limit (K : ℝ) {W : ℝ≥0∞} (hw : W ≠ ⊤) :
    Tendsto (fun n ↦ ENNReal.ofReal (K * factor n) * W) atTop (𝓝 0) := by
  have ht : Tendsto (fun n ↦ K * factor n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul factor_limit
  simpa only [ENNReal.ofReal_zero, zero_mul] using
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht) (b := W) (.inr hw)

theorem sobolev (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) (hl : sliceNorm v 2 s ≠ ⊤) :
    sliceNorm v 6 s ≤ (sobolevConstant : ℝ≥0∞) * gradL2 v s := by
  obtain ⟨K, hk, hb⟩ := derivative_bounds
  let rhs := fun n ↦ (sobolevConstant : ℝ≥0∞) *
    (gradL2 v s + ENNReal.ofReal (K * factor n) * sliceNorm v 2 s)
  have hu (n : ℕ) : sliceNorm (trunc n v) 6 s ≤ rhs n := by
    have ht := trunc_gradient h hv hs n (mul_pos hk (factor_pos n)).le (fun y ↦ (hb n (y, s)).1)
    exact (test_sobolev (trunc_test n hv) hs).trans (mul_le_mul_right ht _)
  have ht : Tendsto rhs atTop (𝓝 ((sobolevConstant : ℝ≥0∞) * gradL2 v s)) := by
    have he := (tendsto_const_nhds (x := gradL2 v s)).add (error_limit K hl)
    rw [add_zero] at he
    exact ENNReal.Tendsto.const_mul he (.inr ENNReal.coe_ne_top)
  exact (trunc_fatou hv hs).trans ((liminf_le_limsup_of_frequently_le
    (Eventually.of_forall hu).frequently).trans_eq ht.limsup_eq)

end DoubleExp.Spatial
