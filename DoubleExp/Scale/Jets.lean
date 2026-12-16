module

public import DoubleExp.Scale.Volume
public import DoubleExp.Weights.Integrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # All space-time derivatives on the scaled closed cylinder

The space-time map is the linear dilation (r, r²) followed by a translation. Both
the intermediate and the final time domains are tracked explicitly. Only derivatives
within the original closed strip occur on the right, including at the two endpoints.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Scale

open MeasureTheory Set Real Conj
open scoped Pointwise ENNReal

def dilation (r : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (r • ContinuousLinearMap.id ℝ Space).prodMap (r ^ 2 • ContinuousLinearMap.id ℝ ℝ)

def mid (r a b : ℝ) := strip (Icc (r ^ 2 * a) (r ^ 2 * b))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : SpaceTime → E} {a b T r : ℝ} {z : SpaceTime}

def scaled (x : Space) (T r k : ℝ) (f : SpaceTime → E) :=
  k • Parabolic.pull x r (clock T r) f

theorem scaled_apply (x : Space) (T r k : ℝ) (f : SpaceTime → E) (z : SpaceTime) :
    scaled x T r k f z = k • f (place x r z.1, clock T r z.2) := rfl

theorem mid_preimage (hr : 0 < r) (a b : ℝ) : dilation r ⁻¹' mid r a b = strip (Icc a b) := by
  ext y
  change (_ ∧ r ^ 2 * a ≤ r ^ 2 * y.2 ∧ r ^ 2 * y.2 ≤ r ^ 2 * b) ↔ (_ ∧ a ≤ y.2 ∧ y.2 ≤ b)
  simp only [mem_univ, mul_le_mul_iff_right₀ (pow_pos hr 2)]

theorem mid_unique (hr : 0 < r) (hab : a < b) : UniqueDiffOn ℝ (mid r a b) :=
  (interval_closed (mul_lt_mul_of_pos_left hab (pow_pos hr 2))).strip_unique

theorem mid_shift (x : Space) (T r a b : ℝ) :
    (x, T) +ᵥ mid r a b = strip (interval T r a b) := by
  ext y
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp only [strip, interval, mid, clock, mem_prod, mem_univ, true_and, Prod.snd_add, Prod.snd_neg,
    mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem clock_smooth (T r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (clock T r) := by unfold clock; fun_prop

theorem pull_smooth (x : Space) (hr : 0 < r) (hf : Smooth (interval T r a b) f) :
    Smooth (Icc a b) (Parabolic.pull x r (clock T r) f) :=
  Parabolic.smooth x r (clock_smooth _ _) (clock_maps T hr a b) hf

theorem pull_jet (x : Space) (hr : 0 < r) (hab : a < b) (hf : Smooth (interval T r a b) f)
    (hz : z ∈ strip (Icc a b)) (n : ℕ) :
    iteratedFDerivWithin ℝ n (Parabolic.pull x r (clock T r) f) (strip (Icc a b)) z =
      (iteratedFDerivWithin ℝ n f (strip (interval T r a b))
        (place x r z.1, clock T r z.2)).compContinuousLinearMap (fun _ ↦ dilation r) := by
  have he : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : SpaceTime ↦ f ((x, T) + y)) (mid r a b) := by
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun y : SpaceTime ↦ (x, T) + y) := by fun_prop
    refine hf.comp hu.contDiffOn ?_
    intro y hy
    rw [← mid_shift x]
    exact vadd_mem_vadd_set hy
  have hm : dilation r z ∈ mid r a b :=
    show z ∈ dilation r ⁻¹' mid r a b from by rwa [mid_preimage hr]
  have hpre : UniqueDiffOn ℝ (dilation r ⁻¹' mid r a b) := by
    rw [mid_preimage hr]
    exact (interval_closed hab).strip_unique
  have hi := (dilation r).iteratedFDerivWithin_comp_right he (mid_unique hr hab) hpre hm
    (i := n) (by simp)
  rw [mid_preimage hr, iteratedFDerivWithin_comp_add_left, mid_shift] at hi
  exact hi

theorem jet_bound (x : Space) (k : ℝ) (hr : 0 < r) (hab : a < b)
    (hf : Smooth (interval T r a b) f) (hz : z ∈ strip (Icc a b)) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (scaled x T r k f) (strip (Icc a b)) z‖ ≤
      (‖k‖ * ‖dilation r‖ ^ n) *
      ‖iteratedFDerivWithin ℝ n f (strip (interval T r a b)) (place x r z.1, clock T r z.2)‖ := by
  have hs := (pull_smooth x hr hf).of_le (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  rw [scaled, iteratedFDerivWithin_const_smul_apply (hs z hz) (interval_closed hab).strip_unique hz,
    norm_smul, pull_jet x hr hab hf hz, mul_assoc, mul_comm (‖dilation r‖ ^ n)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

theorem jet_continuous {J : Set ℝ} (hj : IntervalOK J) (hf : Smooth J f) {s : ℝ} (hs : s ∈ J)
    (n : ℕ) : Continuous (fun y ↦ iteratedFDerivWithin ℝ n f (strip J) (y, s)) := by
  have hc := hf.continuousOn_iteratedFDerivWithin (m := n) (by simp) hj.strip_unique
  exact hc.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, hs⟩

theorem scaled_L2 (x : Space) (k : ℝ) (hr : 0 < r) (hab : a < b)
    (hf : SmoothL2 f (interval T r a b)) : SmoothL2 (scaled x T r k f) (Icc a b) := by
  have hs : Smooth (Icc a b) (scaled x T r k f) := (pull_smooth x hr hf.1).const_smul k
  refine ⟨hs, fun n ↦ ?_⟩
  obtain ⟨K, hk, he⟩ := hf.2 n
  let B := ‖k‖ * ‖dilation r‖ ^ n
  refine ⟨ENNReal.ofReal B * (spaceFactor r * K), ?_, ?_⟩
  · exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (factor_finite r) hk.ne)).lt_top
  filter_upwards [ae_restrict_mem measurableSet_Icc, clock_ae T hr he] with s hs' hK
  let g := fun y ↦ iteratedFDerivWithin ℝ n f (strip (interval T r a b)) (y, clock T r s)
  have hc := jet_continuous (interval_closed hab) hs hs' n
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := g ∘ place x r) (c := B)
    hc.aestronglyMeasurable (ae_of_all _ fun y ↦ jet_bound x k hr hab hf.1
      (show (y, s) ∈ strip (Icc a b) from ⟨mem_univ _, hs'⟩) n) 2).trans ?_
  rw [place_norm x hr]
  exact mul_le_mul_right (mul_le_mul_right hK _) _

end DoubleExp.Scale
