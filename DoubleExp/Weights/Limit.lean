module

public import DoubleExp.Weights.Control
public import DoubleExp.Weights.Stable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing the spatial cutoff in both integrated inequalities

We first take spatial limits at each prescribed time, then take a separate limit in
time using the uniform slice bound. In particular no almost-everywhere choice of times
is used to recover either endpoint. We also record integrability of the limiting terms.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Filter MeasureTheory
open scoped Topology

variable {J : Set ℝ} {W f : Scalar} {F : ℕ → Scalar} {s a b : ℝ}

def Slices (J : Set ℝ) (W : Scalar) : Prop :=
  ∃ M : ℝ, ∀ s ∈ J, Integrable (fun y : Space ↦ W (y, s)) volume ∧ total W s ≤ M

theorem dominated_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {v : ℕ → α → ℝ} {u B : α → ℝ} (hm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hi : Integrable B μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ B x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ Tendsto (fun n ↦ ∫ x, v n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) :=
  ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm ht,
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hb ht⟩,
    tendsto_integral_of_dominated_convergence B hm hi hb ht⟩

theorem Majorized.slice_limit (hb : Majorized J W F) (hw : Slices J W) (hs : s ∈ J)
    (hm : ∀ n, Continuous (fun x : Space ↦ F n (x, s)))
    (ht : ∀ z : SpaceTime, ∀ᶠ n in atTop, F n z = f z) :
    Integrable (fun x : Space ↦ f (x, s)) volume ∧
    Tendsto (fun n ↦ total (F n) s) atTop (𝓝 (total f s)) := by
  obtain ⟨C, _, hc⟩ := hb
  obtain ⟨M, hM⟩ := hw
  exact dominated_limit (v := fun n x ↦ F n (x, s)) (fun n ↦ (hm n).aestronglyMeasurable)
    ((hM s hs).1.const_mul C) (fun n ↦ ae_of_all _ fun x ↦ hc n (x, s) ⟨mem_univ _, hs⟩)
    (ae_of_all _ fun x ↦ EventuallyEq.tendsto (ht (x, s)))

theorem Majorized.time_limit (hb : Majorized (Icc a b) W F) (hw : Slices (Icc a b) W)
    (hm : ∀ n, ContinuousOn (total (F n)) (Icc a b))
    (ht : ∀ s ∈ Icc a b, Tendsto (fun n ↦ total (F n) s) atTop (𝓝 (total f s))) :
    IntegrableOn (total f) (Icc a b) volume ∧
      Tendsto (fun n ↦ ∫ s in Icc a b, total (F n) s) atTop (𝓝 (∫ s in Icc a b, total f s)) := by
  obtain ⟨C, hc, h⟩ := hb
  obtain ⟨M, hM⟩ := hw
  have hi : IntegrableOn (fun _ ↦ C * M) (Icc a b) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine dominated_limit (v := fun n ↦ total (F n))
    (fun n ↦ (hm n).aestronglyMeasurable measurableSet_Icc) hi ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have he := norm_integral_le_of_norm_le (f := fun x : Space ↦ F n (x, s))
      ((hM s hs).1.const_mul C) (ae_of_all _ fun x ↦ h n (x, s) ⟨mem_univ _, hs⟩)
    rw [integral_const_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hM s hs).2 hc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using ht s hs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : SpaceTime → E} {g : Scalar} {k k' : ℝ → ℝ}

/-- These are conditions on the original field, never on the sequence of cutoffs. -/
structure Admissible (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) : Prop where
  smooth : Smooth J V
  phase : PhaseBounds J (envelope J V) g
  slices : Slices J (envelope J V)

theorem density_limit (m : Mode) (h : IntervalOK J) (hg : Quadratic J g)
    (hv : Admissible J g V) (hs : s ∈ J) :
    Integrable (fun y : Space ↦ m.density J g V (y, s)) volume ∧
    Tendsto (fun n ↦ total (m.density J g (trunc n V)) s) atTop (𝓝 (total (m.density J g V) s)) :=
  (density_bound m hv.smooth hg.smooth hv.phase).slice_limit hv.slices hs
    (fun n ↦ slice_continuous (test_density m h hg.smooth (trunc_test n hv.smooth)).smooth hs)
    (density_stable m J g V)

theorem bulk_slice_continuous (m : Mode) (h : IntervalOK J) (hg : Smooth J g) (hv : Test J V)
    (hs : s ∈ J) (k k' : ℝ → ℝ) : Continuous (fun y : Space ↦ m.bulk J g V k k' (y, s)) := by
  have he := slice_continuous (test_density m h hg hv).smooth hs
  have hc := slice_continuous (test_exchange m h hg hv).smooth hs
  have ht := slice_continuous (test_heatCost h hg hv).smooth hs
  exact ((continuous_const (y := k' s)).mul he).add
    ((continuous_const (y := k s)).mul (hc.sub (ht.div_const 2)))

theorem bulk_slice_limit (m : Mode) (h : IntervalOK J) (hc : IsCompact J) (hg : Quadratic J g)
    (hv : Admissible J g V) (hk : TimeWeight J k k') (hs : s ∈ J) :
    Integrable (fun y : Space ↦ m.bulk J g V k k' (y, s)) volume ∧
    Tendsto (fun n ↦ total (m.bulk J g (trunc n V) k k') s) atTop
      (𝓝 (total (m.bulk J g V k k') s)) :=
  (bulk_bound m h hc hv.smooth hg.smooth hv.phase hk).slice_limit hv.slices hs
    (fun n ↦ bulk_slice_continuous m h hg.smooth (trunc_test n hv.smooth) hs k k')
    (bulk_stable m J g V k k')

theorem bulk_limit (m : Mode) (hab : a < b) (hg : Quadratic (Icc a b) g)
    (hv : Admissible (Icc a b) g V) (hk : TimeWeight (Icc a b) k k') :
    let J := Icc a b
    IntegrableOn (total (m.bulk J g V k k')) J volume ∧
    Tendsto (fun n ↦ ∫ s in J, total (m.bulk J g (trunc n V) k k') s) atTop
      (𝓝 (∫ s in J, total (m.bulk J g V k k') s)) := by
  have h := interval_closed hab
  exact (bulk_bound m h isCompact_Icc hv.smooth hg.smooth hv.phase hk).time_limit hv.slices
    (fun n ↦ bulk_continuous m h hg (trunc_test n hv.smooth) hk)
    (fun _ hs ↦ (bulk_slice_limit m h isCompact_Icc hg hv hk hs).2)

/-- Passage from compact spatial support to uniformly integrable spatial slices.
The estimates are unchanged, with the same multiplier at both ends. -/
theorem integrated (m : Mode) (hab : a < b) (hg : Quadratic (Icc a b) g)
    (hv : Admissible (Icc a b) g V) (hk : TimeWeight (Icc a b) k k') :
    Integrated m a b g V k k' := by
  have h := interval_closed hab
  have ha := (density_limit m h hg hv (left_mem_Icc.mpr hab.le)).2
  have hb := (density_limit m h hg hv (right_mem_Icc.mpr hab.le)).2
  exact le_of_tendsto_of_tendsto' (bulk_limit m hab hg hv hk).2
    ((hb.const_mul (k b)).sub (ha.const_mul (k a)))
    (fun n ↦ integrated_compact m hab hg (trunc_test n hv.smooth) hk)

end DoubleExp.Conj.Cut
