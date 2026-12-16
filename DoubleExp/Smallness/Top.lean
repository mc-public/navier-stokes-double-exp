module

public import DoubleExp.Local
public import DoubleExp.Calculus.Components
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The top face in Lemma 2.1

The derivatives in the four-term test are spatial. Joint smoothness on the
half-open cylinder therefore gives continuity of the test within its top face.
The upper bound is the *original* open-cylinder quantity; velocity and pressure
are never extended across a lateral or time boundary.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric MeasureTheory
open scoped ENNReal

variable {D : Set Space} {J : Set ℝ} {u : Velocity} {p : Pressure} {x y : Space} {b r : ℝ}

theorem curl_smooth (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (D ×ˢ J)) : ContDiffOn ℝ (⊤ : ℕ∞) (curl u) (D ×ˢ J) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  have hd (j k : Fin 3) := (contDiffOn_piLp 2).mp (smooth_dx j hD hJ hu) k
  have he := (hd (i + 1) (i + 2)).sub (hd (i + 2) (i + 1))
  apply he.congr
  intro z _
  fin_cases i <;> rfl

theorem grad_continuous (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (D ×ˢ J)) : ContinuousOn (gradNorm u) (D ×ˢ J) := by
  have hg : ContinuousOn (gradSq u) (D ×ˢ J) :=
    continuousOn_finsetSum _ fun i _ ↦ (smooth_dx i hD hJ hu).continuousOn.norm.pow 2
  exact hg.sqrt

theorem test_continuous (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (D ×ˢ J)) (r : ℝ) :
    ContinuousOn (scaledSize u r) (D ×ˢ J) := by
  have hw := curl_smooth hD hJ hu
  exact ((continuousOn_const.mul hu.continuousOn.norm).add
    (continuousOn_const.mul ((grad_continuous hD hJ hu).add hw.continuousOn.norm))).add
      (continuousOn_const.mul (grad_continuous hD hJ hw))

theorem top (hr : 0 < r) (ht : SmoothToTop u p y b r) {B : ℝ≥0∞}
    (h : ∀ z ∈ cylinder y b (r / 4), ENNReal.ofReal (scaledSize u r z) ≤ B)
    (hx : x ∈ ball y (r / 4)) : ENNReal.ofReal (scaledSize u r (x, b)) ≤ B := by
  have hx' : x ∈ ball y r := ball_subset_ball (by linarith : r / 4 ≤ r) hx
  have hc : ContinuousOn (fun t ↦ ENNReal.ofReal (scaledSize u r (x, t))) (Ioc (b - r ^ 2) b) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((test_continuous isOpen_ball (uniqueDiffOn_Ioc _ _) ht.1 r).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hx', hs⟩)
  have hb : b - (r / 4) ^ 2 < b := sub_lt_self _ (by positivity)
  have hi : Ioo (b - (r / 4) ^ 2) b ⊆ Ioc (b - r ^ 2) b := by
    intro t ht'
    exact ⟨by linarith [sq_nonneg r, ht'.1], ht'.2.le⟩
  have hm : b ∈ closure (Ioo (b - (r / 4) ^ 2) b) := by
    rw [closure_Ioo hb.ne]
    exact right_mem_Icc.mpr hb.le
  have htop := hc b (right_mem_Ioc.mpr (sub_lt_self _ (by positivity)))
  exact (htop.mono hi).closure_le hm (continuousWithinAt_const (b := B))
    (fun t hs ↦ h (x, t) ⟨hx, hs⟩)

def OpenEstimate : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ), 0 < r →
      LocalSolution u p y b r → localSize u p y b r ≤ ENNReal.ofReal ε →
      ∀ z ∈ cylinder y b (r / 4),
        ENNReal.ofReal (scaledSize u r z) ≤ ENNReal.ofReal C * localSize u p y b r

theorem of_open (ho : OpenEstimate) : LocalSmallness := by
  obtain ⟨ε, C, he, hc, h⟩ := ho
  refine ⟨ε, C, he, hc, ?_⟩
  intro v q y b r hr hs hy
  have hv := h v q y b r hr hs hy
  exact ⟨hv, fun ht _ hx ↦ top hr ht hv hx⟩

theorem open_iff : OpenEstimate ↔ LocalSmallness := by
  refine ⟨of_open, ?_⟩
  rintro ⟨ε, C, he, hc, h⟩
  exact ⟨ε, C, he, hc, fun v q y b r hr hs hy ↦ (h v q y b r hr hs hy).1⟩

end DoubleExp.Smallness
