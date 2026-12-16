module

public import DoubleExp.Smallness.Poisson
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The auxiliary pressure is needed one slice at a time

Apply the signed scalar solver to the tensor of χu, so its effective cutoff
is χ² and equals one throughout the 7/8 ball. The measurable representative on
each slice is not assumed to be a measurable function of time.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open MeasureTheory Set Metric Conj Conj.Cut Elliptic
open scoped ENNReal

def slice {V : Type} (u : SpaceTime → V) (t : ℝ) (x : Space) := u (x, t)

def spatialNorm {V : Type} [NormedAddCommGroup V] (u : SpaceTime → V) (q : ℝ≥0∞) (r t : ℝ) :=
  eLpNorm (slice u t) q (volume.restrict (B r))

def SliceSplit : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure}, Core u p →
  ∀ t ∈ times 1, ∃ f : Space → ℝ, Measurable f ∧ MemLp f 2 volume ∧
    eLpNorm f (3 / 2) volume ≤ ENNReal.ofReal C * spatialNorm u 3 1 t ^ 2 ∧
      Harmonic (B inner) (slice p t - f)

variable {u : Velocity} {p : Pressure} {f g : Space → ℝ}

theorem smooth_ball_mem {V : Type} [NormedAddCommGroup V] {v : Space → V} (hv : Continuous v)
    (r : ℝ) (q : ℝ≥0∞) : MemLp v q (volume.restrict (B r)) := by
  have : IsFiniteMeasure (volume.restrict (B r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : Space) r).exists_bound_of_continuousOn
    hv.continuousOn
  apply MemLp.of_bound hv.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (show MeasurableSet (B r) from measurableSet_ball)] with y hy
  exact hc y (ball_subset_closedBall hy)

theorem Core.cut_norm (h : Core u p) (t : ℝ) :
    eLpNorm (slice (localize χ u) t) 3 volume ≤ spatialNorm u 3 1 t := by
  have hc := slice_continuous h.truncated.smooth (mem_univ t)
  rw [spatialNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict
    (show MeasurableSet (B 1) from measurableSet_ball).nullMeasurableSet]
  apply eLpNorm_mono hc.aestronglyMeasurable
  intro y
  by_cases hy : y ∈ B 1
  · rw [indicator_of_mem hy]
    change ‖χ y • u (y, t)‖ ≤ ‖u (y, t)‖
    rw [norm_smul_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · have he : y ∉ B radius := fun hy' ↦ hy (ball_subset_ball radius_lt.le hy')
    rw [indicator_of_notMem hy, (local_zero (z := (y, t)) u (χ_outer he)).1]

theorem measurable_poisson {v : Space → Space} (hf : MemLp f 2 volume) (he : Poisson v f) :
    ∃ g : Space → ℝ, Measurable g ∧ MemLp g 2 volume ∧
      eLpNorm g (3 / 2) volume = eLpNorm f (3 / 2) volume ∧ Poisson v g := by
  have hm := hf.aestronglyMeasurable
  have ha := hm.ae_eq_mk
  refine ⟨hm.mk f, hm.stronglyMeasurable_mk.measurable, (memLp_congr_ae ha).mp hf,
    eLpNorm_congr_ae ha.symm, ?_⟩
  intro φ hφ hk
  rw [← he φ hφ hk]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  rw [hy]

theorem slice_split (input : ScalarEstimate (3 / 2)) : SliceSplit := by
  obtain ⟨C, hc, solve⟩ := solver q_ge_one input
  rw [Stopping.twice_half] at solve
  refine ⟨C, hc, ?_⟩
  intro u p h t ht
  let v := slice (localize χ u) t
  have hv : Continuous v := slice_continuous h.truncated.smooth (mem_univ t)
  have hK : HasCompactSupport v := h.truncated.supp.slice (mem_univ t)
  obtain ⟨f, hf, hb, he⟩ := solve v (hv.memLp_of_hasCompactSupport hK)
    (hv.memLp_of_hasCompactSupport hK)
  obtain ⟨g, hg, hg₂, hn, hq⟩ := measurable_poisson hf he
  refine ⟨g, hg, hg₂, hn.trans_le (hb.trans (mul_le_mul_right
    (ENNReal.pow_le_pow_left (h.cut_norm t)) _)), ?_⟩
  have hp : PoissonOn (B inner) (slice u t) (slice p t) := fun φ hφ hk hi ↦
    h.poisson ht φ hφ hk (hi.trans (ball_subset_ball (inner_lt.trans radius_lt).le))
  apply harmonic_difference (slice_continuous h.pres (mem_univ t)) hg₂ hp hq
  exact fun x hx ↦ (localize_same (z := (x, t)) u (χ.eventuallyEq_one_of_mem_ball hx)).1.symm

end DoubleExp.Smallness
