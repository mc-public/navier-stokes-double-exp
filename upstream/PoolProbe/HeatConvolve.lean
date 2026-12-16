module

public import PoolProbe.HeatLag
import Mathlib.Tactic.Linarith

/-! # From the time orbit to the original spacetime convolution -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Conj Smallness
open scoped ENNReal

def timeWindow (F : ScalarField) : ScalarField := (univ ×ˢ times 1).indicator F
def conv (a b : ScalarField) : ScalarField := fun z ↦ ∫ w, a w * b (z - w)

theorem window_measurable {F : ScalarField} (hF : Test univ F) : Measurable (timeWindow F) := by
  have hs := hF.smooth
  rw [Smooth, strip, univ_prod_univ] at hs
  have hc := (contDiffOn_univ.mp hs).continuous
  exact hc.measurable.indicator (MeasurableSet.univ.prod measurableSet_Ioo)

theorem window_bounded {F : ScalarField} (hF : Test univ F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖timeWindow F z‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := slab_bound hF (-1) 0
  refine ⟨M, hM, fun z ↦ ?_⟩
  by_cases hz : z ∈ univ ×ˢ times 1
  · rw [timeWindow, indicator_of_mem hz]
    apply hb z.2 _ z.1
    have he := hz.2
    rw [unit_times] at he
    exact ⟨he.1.le, he.2.le⟩
  · rw [timeWindow, indicator_of_notMem hz, norm_zero]
    exact hM

theorem lag_window_integrand {F : ScalarField} (hF : Test univ F) {k : ℝ → Space → ℝ}
    (hk : Integrable (lag k) volume) (z : SpaceTime) :
    Integrable (fun w ↦ lag k w * timeWindow F (z - w)) volume := by
  obtain ⟨M, hM, hb⟩ := window_bounded hF
  refine (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.mul
    ((window_measurable hF).comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun w ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb (z - w)) (norm_nonneg _)

theorem window_product {k : ℝ → Space → ℝ} (F : ScalarField) {t : ℝ} (ht : t ≤ 0)
    (x y : Space) (s : ℝ) :
    lag k (y, t - s) * timeWindow F (x - y, s) =
      (Ioo (-1 : ℝ) t).indicator (fun r ↦ k (t - r) y * F (x - y, r)) s := by
  by_cases hs : s ∈ Ioo (-1 : ℝ) t
  · have h₁ : t - s ∈ lagTime := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    have h₂ : (x - y, s) ∈ (univ : Set Space) ×ˢ times 1 := by
      rw [unit_times]
      exact ⟨mem_univ _, hs.1, hs.2.trans_le ht⟩
    rw [lag_apply, indicator_of_mem h₁, timeWindow, indicator_of_mem h₂, indicator_of_mem hs]
  · rw [indicator_of_notMem hs]
    by_cases h₁ : t - s ∈ lagTime
    · have h₂ : (x - y, s) ∉ (univ : Set Space) ×ˢ times 1 := by
        rw [unit_times]
        exact fun he ↦ hs ⟨he.2.1, sub_pos.mp h₁.1⟩
      rw [timeWindow, indicator_of_notMem h₂, mul_zero]
    · rw [lag_apply, indicator_of_notMem h₁, zero_mul]

theorem lag_convolution {F : ScalarField} (hF : Test univ F) {k : ℝ → Space → ℝ}
    (hk : Integrable (lag k) volume) {t : ℝ} (ha : -1 ≤ t) (ht : t ≤ 0) (x : Space) :
    conv (lag k) (timeWindow F) (x, t) = ∫ s in (-1 : ℝ)..t, ∫ y, k (t - s) y * F (x - y, s) := by
  unfold conv
  have hi := lag_window_integrand hF hk (x, t)
  change Integrable _ (volume.prod volume) at hi
  change (∫ w, lag k w * timeWindow F ((x, t) - w) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi, ← integral_sub_left_eq_self _ volume t]
  have he : (fun s ↦ ∫ y, lag k (y, t - s) * timeWindow F (x - y, t - (t - s))) =
      (Ioo (-1 : ℝ) t).indicator (fun s ↦ ∫ y, k (t - s) y * F (x - y, s)) := by
    funext s
    rw [sub_sub_cancel]
    by_cases hs : s ∈ Ioo (-1 : ℝ) t
    · rw [indicator_of_mem hs]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (window_product F ht x y s).trans
        (indicator_of_mem hs _))
    · rw [indicator_of_notMem hs, ← integral_zero Space ℝ (μ := volume)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (window_product F ht x y s).trans
        (indicator_of_notMem hs _))
  change (∫ s, ∫ y, lag k (y, t - s) * timeWindow F (x - y, t - (t - s))) = _
  rw [he, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le ha]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

theorem flux_convolution {F : ScalarField} (hF : Test univ F) (i : Fin 3) {t : ℝ}
    (ha : -1 ≤ t) (ht : t ≤ 0) (x : Space) :
    conv (lag (dKernel i)) (timeWindow F) (x, t) = ∫ s in (-1 : ℝ)..t, fluxOrbit F i t x s :=
  lag_convolution hF (causal_derivative_integrable i) ha ht x

theorem source_convolution {F : ScalarField} (hF : Test univ F) {t : ℝ}
    (ha : -1 ≤ t) (ht : t ≤ 0) (x : Space) :
    conv (lag kernel) (timeWindow F) (x, t) = ∫ s in (-1 : ℝ)..t, moving F t x s :=
  lag_convolution hF causal_integrable ha ht x

theorem flux_young {F : ScalarField} (hF : Test univ F) (i : Fin 3) :
    eLpNorm (conv (lag (dKernel i)) (timeWindow F)) (3 / 2) volume ≤
      eLpNorm (lag (dKernel i)) 1 volume * eLpNorm (timeWindow F) (3 / 2) volume :=
  first_convolution (causal_derivative_integrable i).aestronglyMeasurable
    (window_measurable hF).aestronglyMeasurable

end DoubleExp.Pool.HeatKernel
