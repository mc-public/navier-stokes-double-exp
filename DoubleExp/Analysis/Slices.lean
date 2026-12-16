module

public import DoubleExp.Analysis.Whole
public import DoubleExp.Scale.Jets
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # From essential bounds to the actual closed time slices

At a fixed time (also an endpoint), approach it from times satisfying the essential
estimate. Pointwise continuity of the full jet within the strip and lower semicontinuity
of the L² norm give the same bound, without postulating time continuity in a Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open MeasureTheory Set Filter Real Conj
open scoped ENNReal Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
  {a b t : ℝ} {v : Velocity}

theorem dense_times (hab : a < b) {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Icc a b), p s)
    (ht : t ∈ Icc a b) : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Icc a b ∧ p (s n)) ∧ Tendsto s atTop (𝓝 t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp
  let D := {s | s ∈ Icc a b → p s}
  have hd : Dense D := Measure.dense_of_ae hp
  have hi : Ioo a b ⊆ closure (Ioo a b ∩ D) := fun x hx ↦
    isOpen_Ioo.inter_closure ⟨hx, hd x⟩
  have hc : t ∈ closure (Ioo a b ∩ D) := by
    apply closure_minimal hi isClosed_closure
    rwa [closure_Ioo hab.ne]
  obtain ⟨s, hs, he⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨s, fun n ↦ ⟨Ioo_subset_Icc_self (hs n).1,
    (hs n).2 (Ioo_subset_Icc_self (hs n).1)⟩, he⟩

theorem closed_slice_bound {F : Type} [NormedAddCommGroup F] {w : SpaceTime → F} {K q : ℝ≥0∞}
    (hab : a < b) (hw : ContinuousOn w (strip (Icc a b)))
    (he : ∀ᵐ s ∂volume.restrict (Icc a b), eLpNorm (fun x ↦ w (x, s)) q volume ≤ K)
    (ht : t ∈ Icc a b) : eLpNorm (fun x ↦ w (x, t)) q volume ≤ K := by
  obtain ⟨s, hs, hlim⟩ := dense_times hab he ht
  have hc (z : ℝ) (hz : z ∈ Icc a b) : Continuous (fun x ↦ w (x, z)) :=
    hw.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hz⟩
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n x ↦ w (x, s n))
    (Eventually.of_forall fun n ↦ (hs n).2) (fun n ↦ (hc _ (hs n).1).aestronglyMeasurable)
    (hc t ht).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hpoint : Tendsto (fun n ↦ (x, s n)) atTop (𝓝[strip (Icc a b)] (x, t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hlim,
      Eventually.of_forall fun n ↦ ⟨mem_univ _, (hs n).1⟩⟩
  exact (hw (x, t) ⟨mem_univ _, ht⟩).tendsto.comp hpoint

theorem jet_uniform (hab : a < b) (hf : SmoothL2 f (Icc a b)) (n : ℕ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Icc a b,
      eLpNorm (fun x ↦ iteratedFDerivWithin ℝ n f (strip (Icc a b)) (x, t)) 2 volume ≤ K := by
  obtain ⟨K, hk, he⟩ := hf.2 n
  have hc := hf.1.continuousOn_iteratedFDerivWithin (m := n) (by simp)
    (interval_closed hab).strip_unique
  exact ⟨K, hk, fun _ ht ↦ closed_slice_bound hab hc he ht⟩

theorem value_uniform (hab : a < b) (hf : SmoothL2 f (Icc a b)) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Icc a b, eLpNorm (fun x ↦ f (x, t)) 2 volume ≤ K := by
  obtain ⟨K, hk, he⟩ := jet_uniform hab hf 0
  refine ⟨K, hk, fun s hs ↦ le_trans ?_ (he s hs)⟩
  have hc : Continuous (fun x ↦ f (x, s)) :=
    hf.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨mem_univ _, hs⟩
  exact eLpNorm_mono hc.aestronglyMeasurable fun _ ↦ le_of_eq norm_iteratedFDerivWithin_zero.symm

theorem value_mem (hab : a < b) (hf : SmoothL2 f (Icc a b)) (ht : t ∈ Icc a b) :
    MemLp (fun x ↦ f (x, t)) 2 volume := by
  obtain ⟨K, hk, h⟩ := value_uniform hab hf
  exact (h t ht).trans_lt hk

theorem partial_le_jet (hab : a < b) (hf : Smooth (Icc a b) f) (ht : t ∈ Icc a b)
    (i : Fin 3) (x : Space) :
    ‖dx i f (x, t)‖ ≤ ‖iteratedFDerivWithin ℝ 1 f (strip (Icc a b)) (x, t)‖ := by
  have hx : (x, t) ∈ strip (Icc a b) := ⟨mem_univ _, ht⟩
  rw [norm_iteratedFDerivWithin_one _ ((interval_closed hab).strip_unique _ hx),
    dx_within i isOpen_univ hf hx]
  exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_of_le_one_right (norm_nonneg _)
    (by simp [Prod.norm_def, EuclideanSpace.single]))

theorem gradient_le_jet (hab : a < b) (hv : Smooth (Icc a b) v) (ht : t ∈ Icc a b)
    (x : Space) :
    gradNorm v (x, t) ≤ 2 * ‖iteratedFDerivWithin ℝ 1 v (strip (Icc a b)) (x, t)‖ := by
  let R := ‖iteratedFDerivWithin ℝ 1 v (strip (Icc a b)) (x, t)‖
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, le_trans (b := ∑ _i : Fin 3, R ^ 2) ?_ ?_⟩
  · exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (partial_le_jet hab hv ht i x) 2
  · change (∑ _i : Fin 3, R ^ 2) ≤ (2 * R) ^ 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    nlinarith [sq_nonneg R]

theorem gradient_uniform (hab : a < b) (hv : SmoothL2 v (Icc a b)) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Icc a b, gradL2 v t ≤ K := by
  obtain ⟨K, hk, h⟩ := jet_uniform hab hv 1
  refine ⟨ENNReal.ofReal 2 * K, (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.ne).lt_top, ?_⟩
  intro s hs
  have hc := continuous_grad (interval_closed hab) hv.1 hs
  refine le_trans ?_ (mul_le_mul_right (h s hs) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_) _
  rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
  exact gradient_le_jet hab hv.1 hs y

theorem six_mem (hab : a < b) (hv : SmoothL2 v (Icc a b)) (ht : t ∈ Icc a b) :
    MemLp (fun x ↦ v (x, t)) 6 volume := by
  obtain ⟨K, hk, h⟩ := gradient_uniform hab hv
  have h₂ := value_mem hab hv ht
  have h₆ := sobolev (interval_closed hab) hv.1 ht h₂.eLpNorm_ne_top
  exact h₆.trans_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top ((h _ ht).trans_lt hk).ne).lt_top

end DoubleExp.Spatial
