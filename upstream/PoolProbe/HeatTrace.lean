module

public import PoolProbe.HeatMoving
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Recovery of the real upper trace and the heat representation -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Real Filter Conj Conj.Cut Smallness
open scoped Convolution Topology

theorem slab_bound {f : ScalarField} (hf : Test univ f) (a t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc a t, ∀ y, ‖f (y, r)‖ ≤ M := by
  obtain ⟨K, hK, hv⟩ := hf.supp
  have hs : ContinuousOn f (K ×ˢ Icc a t) := hf.smooth.continuousOn.mono (fun z _ ↦ whole z)
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hs
  refine ⟨max 0 M, le_max_left .., fun r hr y ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact (hM (y, r) ⟨hy, hr⟩).trans (le_max_right ..)
  · rw [hv r (mem_univ _) y hy, norm_zero]
    exact le_max_left ..

theorem time_increment {f : ScalarField} (hf : Test univ f) (a t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a t, ∀ y, ‖f (y, s) - f (y, t)‖ ≤ M * (t - s) := by
  obtain ⟨M, hM, hb⟩ := slab_bound (hf.dt univ_interval) a t
  refine ⟨M, hM, fun s hs y ↦ ?_⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r ↦ f (y, r)) (f' := fun r ↦ dt univ f (y, r)) (a := s) (b := t)
    (fun r _ ↦ ((has_dt univ_interval.unique hf.smooth (whole (y, r))).hasDerivAt
      univ_mem).hasDerivWithinAt)
    (fun r hr ↦ hb r ⟨hs.1.trans hr.1, hr.2.le⟩ y) t ⟨hs.2, le_rfl⟩
  rwa [norm_sub_rev] at he

theorem orbit_bound {f : Space → ℝ} {M t : ℝ} (ht : 0 < t) (hb : ∀ y, ‖f y‖ ≤ M)
    (x : Space) : ‖orbit f t x‖ ≤ M := by
  simpa only [orbit, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    TauCeti.norm_heatKernel_convolution_le ht (ae_of_all volume hb) x

theorem moving_trace {f : ScalarField} (hf : Test univ f) {a t : ℝ} (hat : a < t) (x : Space) :
    Tendsto (moving f t x) (𝓝[<] t) (𝓝 (f (x, t))) := by
  obtain ⟨M, _, hb⟩ := time_increment hf a t
  obtain ⟨N, _, hN⟩ := slab_bound hf a t
  have hc := slice_continuous hf.smooth (mem_univ t)
  have href := TauCeti.tendsto_heatKernel_convolution hc.aestronglyMeasurable
    (ae_of_all volume (hN t ⟨hat.le, le_rfl⟩)) (x₀ := x) hc.continuousAt
  have hlag : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝 0) := by
    have he : ContinuousAt (fun s : ℝ ↦ t - s) t :=
      (continuous_const.sub continuous_id).continuousAt
    have ht := he.continuousWithinAt (s := Iio t).tendsto
    simpa only [sub_self] using ht
  have hside : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlag,
      (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).mono
        (fun _ h ↦ sub_pos.mpr h)⟩
  have hfixed : Tendsto (fun s ↦ orbit (slice f t) (t - s) x) (𝓝[<] t) (𝓝 (f (x, t))) := by
    have he := href.comp (hside.prodMk (tendsto_const_nhds (x := x)))
    change Tendsto (fun s ↦ convolution (TauCeti.heatKernel (t - s)) (fun y ↦ f (y, t))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume x) (𝓝[<] t) (𝓝 (f (x, t))) at he
    simpa only [orbit, slice, kernel, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] using he
  have hnorm : Tendsto (fun s ↦ ‖moving f t x s - orbit (slice f t) (t - s) x‖)
      (𝓝[<] t) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun s ↦ M * (t - s)) (𝓝[<] t) (𝓝 0) by
        simpa only [mul_zero] using hlag.const_mul M)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsLT hat] with s hs
      have hst := sub_pos.mpr hs.2
      have hi (r : ℝ) := continuous_mul_compact
        (shift_smooth (TauCeti.contDiff_heatKernel (t - s)) x).continuous
        (slice_continuous hf.smooth (mem_univ r)) (hf.supp.slice (mem_univ r))
      have heq : moving f t x s - orbit (slice f t) (t - s) x =
          orbit (slice f s - slice f t) (t - s) x := by
        rw [moving, orbit_shift, orbit_shift, orbit_shift]
        simp only [Pi.sub_apply, slice, mul_sub]
        simp only [shifted] at hi
        rw [kernel, integral_sub (hi s) (hi t)]
      rw [heq]
      apply orbit_bound hst
      exact hb s ⟨hs.1.le, hs.2.le⟩
  have hdiff : Tendsto (fun s ↦ moving f t x s - orbit (slice f t) (t - s) x)
      (𝓝[<] t) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [sub_add_cancel, zero_add] using hdiff.add hfixed

theorem moving_integrable {f : ScalarField} (hf : Test univ f) {a t : ℝ} (ha : a ≤ t)
    (x : Space) : IntervalIntegrable (moving f t x) volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha]
  obtain ⟨M, _, hb⟩ := slab_bound hf a t
  have hc : ContinuousOn (moving f t x) (Ioo a t) :=
    fun _ h ↦ (moving_derivative hf h.2 x).continuousAt.continuousWithinAt
  refine (integrableOn_const (C := M) measure_Ioo_lt_top.ne).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact orbit_bound (sub_pos.mpr hs.2) (hb s ⟨hs.1.le, hs.2.le⟩) x

theorem representation {f : ScalarField} (hf : Test univ f) {a t : ℝ} (ha : a < t)
    (x : Space) (hzero : ∀ y, f (y, a) = 0) : f (x, t) =
      ∫ s in a..t, moving (forward f) t x s := by
  have h₀ : moving f t x a = 0 := by simp [moving, orbit, slice, hzero]
  have hlow := (moving_derivative hf ha x).continuousAt.continuousWithinAt (s := Ioi a) |>.tendsto
  rw [h₀] at hlow
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
    (fun _ hs ↦ moving_derivative hf hs.2 x) (moving_integrable (forward_test hf) ha.le x)
    hlow (moving_trace hf ha x)
  simpa only [sub_zero] using he.symm

end DoubleExp.Pool.HeatKernel
