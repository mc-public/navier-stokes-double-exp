module

public import DoubleExp.Epoch.Common
public import DoubleExp.Energy.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The closed, simultaneous normalized epoch

The open cylinder in Lemma 2.1 omits its lower edge. We first bound the entire
open inner interval at the fixed spatial center, then pass to the closure by
continuity within the original strip. This retains the full r²/16 length.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.GoodTime

open Set Metric MeasureTheory Conj Stopping

def Normalized : Prop := ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
  ∀ {A : ℝ} {u : Velocity} {p : Pressure}, 2 ≤ A → ClassicalOn u p interval →
    CriticalBound u interval A → ∃ b : ℝ, -1 / 4 ≤ b - radius c A ^ 2 ∧ b ≤ -1 / 8 ∧
      ∀ z ∈ strip (Icc (b - radius c A ^ 2 / 16) b), scaledSize u (radius c A) z ≤ 1

variable {u : Velocity} {p : Pressure} {r b : ℝ}

theorem interval_ok : IntervalOK interval := interval_closed (by norm_num)

theorem scaled_continuous (hu : Smooth interval u) (x : Space) (r : ℝ) :
    ContinuousOn (fun t ↦ scaledSize u r (x, t)) interval := by
  have hw := smooth_curl interval_ok.unique hu
  have hg : ContinuousOn (gradNorm u) (strip interval) :=
    (Energy.smooth_dissipation interval_ok hu).continuousOn.sqrt
  have hv : ContinuousOn (gradNorm (curl u)) (strip interval) :=
    (Energy.smooth_dissipation interval_ok hw).continuousOn.sqrt
  have hh : ContinuousOn (scaledSize u r) (strip interval) :=
    ((continuousOn_const.mul hu.continuousOn.norm).add
      (continuousOn_const.mul (hg.add hw.continuousOn.norm))).add (continuousOn_const.mul hv)
  exact hh.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨mem_univ _, hs⟩

theorem closed_center (hu : Smooth interval u) (hr : 0 < r) (hl : -1 / 4 ≤ b - r ^ 2)
    (hh : b ≤ -1 / 8) (x : Space)
    (he : ∀ z ∈ cylinder x b (r / 4), scaledSize u r z ≤ 1) :
    ∀ t ∈ Icc (b - r ^ 2 / 16) b, scaledSize u r (x, t) ≤ 1 := by
  have h₀ : b - r ^ 2 / 16 < b := sub_lt_self _ (by positivity)
  have hc := closure_Ioo h₀.ne
  have hi : closure (Ioo (b - r ^ 2 / 16) b) ⊆ interval := by
    rw [hc]
    exact Icc_subset_Icc (by linarith [sq_nonneg r]) (by linarith)
  have hb : ∀ t ∈ Ioo (b - r ^ 2 / 16) b, scaledSize u r (x, t) ≤ 1 := by
    intro t ht
    apply he (x, t)
    exact ⟨mem_ball_self (by positivity), by linarith [ht.1], ht.2⟩
  intro t ht
  rw [← hc] at ht
  exact le_on_closure hb ((scaled_continuous hu x r).mono hi) continuousOn_const ht

theorem normalized (small : LocalSmallness) (budget : DensityBudget) : Normalized := by
  obtain ⟨δ, C, hd, hc, h⟩ := small
  have hε : 0 < min δ (1 / C) := by positivity
  obtain ⟨c, hp, hc', he⟩ := simultaneous budget (threshold_pos hε)
  refine ⟨c, hp, hc', ?_⟩
  intro A u p ha data hb
  have hA : 0 < A := by linarith
  have hr : 0 < radius c A := by unfold radius; positivity
  obtain ⟨b, hl, hu, hball⟩ := he ha data hb
  refine ⟨b, hl, hu, ?_⟩
  rintro ⟨x, t⟩ ht
  obtain ⟨hv, hq, hns⟩ := data (-2) 0 (by norm_num) Subset.rfl
  have hl' : -2 ≤ b - radius c A ^ 2 := by linarith
  have hu' : b ≤ 0 := by linarith
  have hy := (cylinder_control hr hl' hu' hv.1 hq.1 x).trans (small_power hε (hball x))
  have hs := (cylinder_solution (by norm_num) hl' hu' hv.1 hq.1 hns x).1
  have hd' := h u p x b _ hr hs (hy.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  refine closed_center hv.1 hr hl hu x ?_ t ht.2
  intro z hz
  have hw := (hd'.1 z hz).trans (mul_le_mul_right
    (hy.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (ENNReal.ofReal C))
  rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne',
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hw
  exact hw

end DoubleExp.GoodTime
