module

public import DoubleExp.Analysis.Whole
public import DoubleExp.Gauss.Cutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local Sobolev estimates on arbitrary balls

The field need only be smooth on the open spatial ball, including no values of
its derivatives on the lateral boundary. Only first derivatives of the cutoff
are used; their bound is an absolute constant divided by the radius.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open MeasureTheory Metric Set Real Filter Conj Conj.Cut
open scoped ENNReal Topology

def ballCut (x : Space) (r : ℝ) (y : Space) := Gauss.cutoff .radial r (y - x)

variable {x y : Space} {r s K : ℝ} {v : Velocity} {J : Set ℝ}

theorem ballCut_smooth (x : Space) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ballCut x r) :=
  Gauss.source_smooth.comp ((Gauss.shrink .radial r).contDiff.comp
    (contDiff_id.sub contDiff_const))

theorem ballCut_bounds (x y : Space) (r : ℝ) : 0 ≤ ballCut x r y ∧ ballCut x r y ≤ 1 :=
  Gauss.cutoff_mem .radial r (y - x)

theorem ballCut_inner (hr : 0 < r) (hy : y ∈ ball x (r / 2)) : ballCut x r =ᶠ[𝓝 y] 1 := by
  have he : y - x ∈ Geometry.radial.region (r / 2) := by
    rwa [mem_ball, dist_eq_norm] at hy
  exact (Gauss.cutoff_inner .radial hr he).comp_tendsto (continuousAt_id.sub continuousAt_const)

theorem ballCut_outer (hr : 0 < r) (hy : y ∉ ball x r) : ballCut x r =ᶠ[𝓝 y] 0 := by
  have he : y - x ∉ Geometry.radial.region r := by
    rwa [mem_ball, dist_eq_norm] at hy
  exact (Gauss.cutoff_outer .radial hr he).comp_tendsto (continuousAt_id.sub continuousAt_const)

theorem ballCut_grad : ∃ K : ℝ, 0 < K ∧ ∀ (x : Space) {r : ℝ}, 0 < r →
    ∀ z, √(gradSq (static (ballCut x r)) z) ≤ K / r := by
  obtain ⟨A, ha, hb⟩ := Gauss.source_bounds
  have hp : 0 < A := zero_lt_one.trans_le ha
  refine ⟨2 * A, by positivity, fun x r hr z ↦ ?_⟩
  have h₁ (i : Fin 3) : ‖dx i (static (ballCut x r)) z‖ ≤ A / r := by
    let L := Gauss.shrink .radial r
    let B := fderiv ℝ Gauss.source (L (z.1 - x))
    have hd : dx i (static (ballCut x r)) z = B (L (EuclideanSpace.single i 1)) := by
      have ht : dx i (static (ballCut x r)) z =
          dx i (static (Gauss.cutoff .radial r)) (z.1 - x, z.2) := by
        have he := fderiv_comp_sub (𝕜 := ℝ) (f := Gauss.cutoff .radial r) (x := z.1) x
        exact congrArg (fun M : Space →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) he
      rw [ht]
      exact congrFun (Gauss.pull_dx L i) (z.1 - x, z.2)
    rw [hd]
    refine (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hb _).1 (norm_nonneg _)).trans_eq ?_)
    rw [show ‖L (EuclideanSpace.single i 1)‖ = 1 / r by
      rw [Gauss.shrink_norm .radial hr]; simp [Geometry.radius, EuclideanSpace.single]]
    ring
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine le_trans (b := ∑ _i : Fin 3, (A / r) ^ 2)
    (Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h₁ i) 2)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  norm_num
  nlinarith [sq_nonneg (A / r)]

theorem ball_test (hr : 0 < r) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball x r ×ˢ J)) :
    Test J (localize (ballCut x r) v) := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro z _
    by_cases hz : z.1 ∈ ball x r
    · refine ⟨ball x r ×ˢ univ, isOpen_ball.prod isOpen_univ, ⟨hz, mem_univ _⟩, ?_⟩
      exact ((ballCut_smooth x r).comp contDiff_fst).contDiffOn.smul
        (hv.mono fun _ h ↦ ⟨h.2.1, h.1.2⟩)
    · have he : localize (ballCut x r) v =ᶠ[𝓝 z] 0 := by
        filter_upwards [(ballCut_outer hr hz).comp_tendsto (continuousAt_fst (p := z))] with w hw
        change ballCut x r w.1 • v w = 0
        rw [show ballCut x r w.1 = 0 from hw, zero_smul]
      obtain ⟨U, hu, ho, hU⟩ := _root_.mem_nhds_iff.mp he
      exact ⟨U, ho, hU, contDiffOn_const.congr (fun _ h ↦ hu h.2)⟩
  · refine ⟨closedBall x r, isCompact_closedBall _ _, fun t _ y hy ↦ ?_⟩
    have h : y ∉ ball x r := fun hx ↦ hy (ball_subset_closedBall hx)
    exact (local_zero (z := (y, t)) v (ballCut_outer hr h)).1

theorem ball_gradient (h : IntervalOK J) (hs : s ∈ J) (hr : 0 < r)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball x r ×ˢ J)) (hk : 0 < K)
    (hb : ∀ z, √(gradSq (static (ballCut x r)) z) ≤ K / r) :
    gradL2 (localize (ballCut x r) v) s ≤
      eLpNorm (fun y ↦ gradNorm v (y, s)) 2 (volume.restrict (ball x r)) +
        ENNReal.ofReal (K / r) * eLpNorm (fun y ↦ v (y, s)) 2 (volume.restrict (ball x r)) := by
  let D := ball x r
  have hw := continuous_grad h (ball_test hr hv).smooth hs
  have hc : ContinuousOn (fun y ↦ v (y, s)) D :=
    hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨hy, hs⟩
  have hm := hc.aestronglyMeasurable (μ := volume) measurableSet_ball
  have hi := (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hm
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  apply grad_sum_bound hw.aestronglyMeasurable hi (by positivity)
  intro y
  rw [abs_of_nonneg (gradNorm_nonneg _ _)]
  by_cases hy : y ∈ ball x r
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    obtain ⟨h₀, h₁⟩ := ballCut_bounds x y r
    have he := grad_smul_bounds (z := (y, s)) isOpen_ball
      ((ballCut_smooth x r).comp contDiff_fst).contDiffOn hv ⟨hy, hs⟩ h₀
    exact he.1.trans (add_le_add (mul_le_of_le_one_left (gradNorm_nonneg _ _) h₁)
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  · have he := (local_zero (z := (y, s)) v (ballCut_outer hr hy)).2.1
    simp [gradNorm, gradSq, he, hy]

theorem local_sobolev : ∃ K : ℝ, 0 < K ∧ ∀ {x : Space} {r s : ℝ} {J : Set ℝ} {v : Velocity},
    IntervalOK J → s ∈ J → 0 < r → ContDiffOn ℝ (⊤ : ℕ∞) v (ball x r ×ˢ J) →
    eLpNorm (fun y ↦ v (y, s)) 6 (volume.restrict (ball x (r / 2))) ≤
      (sobolevConstant : ℝ≥0∞) * (eLpNorm (fun y ↦ gradNorm v (y, s)) 2
        (volume.restrict (ball x r)) + ENNReal.ofReal (K / r) *
          eLpNorm (fun y ↦ v (y, s)) 2 (volume.restrict (ball x r))) := by
  obtain ⟨K, hk, hb⟩ := ballCut_grad
  refine ⟨K, hk, ?_⟩
  intro x r s J v h hs hr hv
  have he : (fun y ↦ v (y, s)) =ᵐ[volume.restrict (ball x (r / 2))]
      (fun y ↦ localize (ballCut x r) v (y, s)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (localize_same (z := (y, s)) v (ballCut_inner hr hy)).1.symm
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((test_sobolev (ball_test hr hv) hs).trans (mul_le_mul_right
      (ball_gradient h hs hr hv hk (hb x hr)) _))

end DoubleExp.Spatial
