module

public import PoolProbe.HeatFlux
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Positivity

/-! # The parabolic kernels truncated in lag

The time variable of the whole-space convolution is restricted to a lag in
`(0,1)`. Integrability here refers to the actual product volume, including the
singularity near lag zero, not to a pointwise definition of the kernel at zero.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Elliptic Real Filter
open scoped ENNReal

def lagTime := Ioo (0 : ℝ) 1
def lag (k : ℝ → Space → ℝ) : ScalarField :=
  (univ ×ˢ lagTime).indicator fun z ↦ k z.2 z.1
def dKernel (i : Fin 3) (s : ℝ) := partialAt i (kernel s)

theorem kernel_smooth_pos :
    ContDiffOn ℝ 1 (Function.uncurry kernel) (Ioi 0 ×ˢ (univ : Set Space)) := by
  let a := fun q : ℝ × Space ↦ (1 - q.1, -q.2)
  have ha : ContDiff ℝ 1 a := by unfold a; fun_prop
  have hm : MapsTo a (Ioi 0 ×ˢ (univ : Set Space)) (Iio 1 ×ˢ (univ : Set Space)) := by
    intro q hq
    exact ⟨by simpa [a] using sub_lt_self (1 : ℝ) hq.1, mem_univ _⟩
  have he := (shifted_kernel_smooth 1 0 univ).comp ha.contDiffOn hm
  refine he.congr (fun q _ ↦ ?_)
  change kernel q.1 q.2 = kernel (1 - (1 - q.1)) (0 - -q.2)
  rw [sub_sub_cancel, zero_sub, neg_neg]

theorem dKernel_continuous_pos (i : Fin 3) :
    ContinuousOn (Function.uncurry (dKernel i)) (Ioi 0 ×ˢ (univ : Set Space)) := by
  have h := (kernel_smooth_pos.fderiv_right isOpen_univ (n := 0)).continuousOn
  exact h.clm_apply continuousOn_const

theorem lag_apply (k : ℝ → Space → ℝ) (y : Space) (s : ℝ) :
    lag k (y, s) = (lagTime.indicator (fun r ↦ k r y)) s := by
  by_cases hs : s ∈ lagTime <;> simp [lag, hs]

theorem lag_measurable {k : ℝ → Space → ℝ}
    (hk : ContinuousOn k.uncurry (Ioi 0 ×ˢ (univ : Set Space))) : Measurable (lag k) := by
  classical
  have h := hk.comp (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z (hz : z ∈ (univ : Set Space) ×ˢ lagTime) ↦
      show (z.2, z.1) ∈ Ioi 0 ×ˢ (univ : Set Space) from ⟨hz.2.1, mem_univ _⟩)
  have he := h.measurable_piecewise (g := 0) continuousOn_const
    (MeasurableSet.univ.prod measurableSet_Ioo)
  convert he using 1
  funext z
  by_cases hz : z ∈ (univ : Set Space) ×ˢ lagTime <;> simp [lag, piecewise, hz]

theorem lag_integrable {k : ℝ → Space → ℝ} {b : ℝ → ℝ} (hm : Measurable (lag k))
    (h : ∀ s ∈ lagTime, Integrable (k s) volume)
    (hb : IntervalIntegrable b volume 0 1) (hbound : ∀ s ∈ lagTime, (∫ y, ‖k s y‖) ≤ b s) :
    Integrable (lag k) volume := by
  change Integrable (lag k) (volume.prod volume)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  have he (s : ℝ) (hs : s ∉ lagTime) : (fun y ↦ lag k (y, s)) = 0 := by
    funext y
    rw [lag_apply, indicator_of_notMem hs, Pi.zero_apply]
  have he' (s : ℝ) (hs : s ∈ lagTime) : (fun y ↦ lag k (y, s)) = k s := by
    funext y
    rw [lag_apply, indicator_of_mem hs]
  refine ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
  · by_cases hs : s ∈ lagTime
    · rw [he' s hs]
      exact h s hs
    · rw [he s hs]
      exact integrable_zero _ _ _
  · have hi : Integrable (lagTime.indicator b) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hb)
    refine hi.mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hs : s ∈ lagTime
    · rw [indicator_of_mem hs, show (fun y ↦ ‖lag k (y, s)‖) = (fun y ↦ ‖k s y‖) from
        congrArg (fun f : Space → ℝ ↦ fun y ↦ ‖f y‖) (he' s hs)]
      exact hbound s hs
    · rw [indicator_of_notMem hs]
      have hz (y : Space) : lag k (y, s) = 0 := congrFun (he s hs) y
      simp only [hz, norm_zero, integral_zero, le_rfl]

theorem causal_integrable : Integrable (lag kernel) volume := by
  refine lag_integrable (lag_measurable kernel_smooth_pos.continuousOn)
    (fun s hs ↦ TauCeti.integrable_heatKernel hs.1)
    (b := fun _ ↦ 1) intervalIntegrable_const ?_
  intro s hs
  simp_rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hs.1 _).le]
  exact (mass hs.1).le

theorem dKernel_norm (i : Fin 3) (s : ℝ) (y : Space) :
    ‖dKernel i s y‖ ≤ ‖iteratedFDeriv ℝ 1 (kernel s) y‖ := by
  rw [norm_iteratedFDeriv_one]
  exact ((fderiv ℝ (kernel s) y).le_opNorm (EuclideanSpace.single i 1)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simp [EuclideanSpace.single]))

theorem causal_derivative_integrable (i : Fin 3) : Integrable (lag (dKernel i)) volume := by
  obtain ⟨C, _, hb⟩ := derivative_integral 1
  refine lag_integrable (lag_measurable (dKernel_continuous_pos i)) ?_
    (b := fun s ↦ C * s ^ (-(1 / 2 : ℝ)))
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul C) ?_
  · intro s hs
    refine ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := Space) hs.1 1).norm).mono'
      (partial_smooth (TauCeti.contDiff_heatKernel _) i).continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ dKernel_norm i s y)
  · intro s hs
    have hi := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := Space) hs.1 1).norm
    have hh := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hi
      (ae_of_all _ fun y ↦ dKernel_norm i s y)
    exact hh.trans (by simpa only [Nat.cast_one, neg_div] using hb s hs.1)

end DoubleExp.Pool.HeatKernel
