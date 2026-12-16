module

public import PoolProbe.HeatTransfer
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity

/-! # Differentiation of a backward heat orbit of a moving test function -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Filter Real Elliptic Conj Conj.Cut Smallness
open scoped Topology

def forward (f : ScalarField) := dt univ f - lap f
def moving (f : ScalarField) (t : ℝ) (x : Space) (s : ℝ) := orbit (slice f s) (t - s) x

theorem forward_test {f : ScalarField} (hf : Test univ f) : Test univ (forward f) :=
  (hf.dt univ_interval).sub (hf.lap univ_interval)

theorem shifted_kernel_smooth (t : ℝ) (x : Space) (K : Set Space) :
    ContDiffOn ℝ 1 (fun q : ℝ × Space ↦ kernel (t - q.1) (x - q.2)) (Iio t ×ˢ K) := by
  simp only [formula]
  have hc : ContDiff ℝ 1 (fun q : ℝ × Space ↦ t - q.1) := contDiff_const.sub contDiff_fst
  have h₁ := ((contDiff_const (c := 4 * π)).mul hc).contDiffOn.rpow_const_of_ne
    (fun q (hq : q ∈ Iio t ×ˢ K) ↦ (mul_pos (by positivity) (sub_pos.mpr hq.1)).ne')
    (p := -(3 : ℝ) / 2)
  have h₂ := ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd :
    ContDiff ℝ 1 (fun q : ℝ × Space ↦ x - q.2))).neg.contDiffOn.div
    ((contDiff_const (c := 4)).mul hc).contDiffOn
      (fun q (hq : q ∈ Iio t ×ˢ K) ↦ (mul_pos (by norm_num) (sub_pos.mpr hq.1)).ne')
  exact h₁.mul h₂.exp

theorem moving_derivative {f : ScalarField} (hf : Test univ f) {s t : ℝ} (hst : s < t)
    (x : Space) : HasDerivAt (moving f t x) (moving (forward f) t x s) s := by
  obtain ⟨K, hK, hv⟩ := hf.supp
  let F := fun (r : ℝ) (y : Space) ↦ kernel (t - r) (x - y) * f (y, r)
  have hF : ContDiffOn ℝ 1 F.uncurry (Iio t ×ˢ K) := by
    exact (shifted_kernel_smooth t x K).mul (((hf.smooth.of_le (by simp)).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ _ ↦ whole _)))
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := s) (f := F)
    (Iio_mem_nhds hst) hK hK.measure_lt_top.ne Subset.rfl hF
  have hi : IntegrableOn (fun y ↦ fderiv ℝ (fun r ↦ F r y) s) K volume := by
    have hc := (ContDiffOn.fderiv_left (f := F) isOpen_Iio (n := 0) hF).continuousOn
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨hst, hy⟩)).integrableOn_compact hK
  have hg (y : Space) : HasDerivAt (fun r ↦ F r y)
      (-(laplace (kernel (t - s)) (x - y)) * f (y, s) +
        kernel (t - s) (x - y) * dt univ f (y, s)) s := by
    have h₁ := (equation (sub_pos.mpr hst) (x - y)).comp s
      ((hasDerivAt_id' s).const_sub t)
    have h₂ := (has_dt univ_interval.unique hf.smooth (whole (y, s))).hasDerivAt univ_mem
    have h₁' : HasDerivAt (fun r ↦ kernel (t - r) (x - y))
        (-(laplace (kernel (t - s)) (x - y))) s := by
      change HasDerivAt ((fun r ↦ kernel r (x - y)) ∘ (fun r ↦ t - r)) _ s
      rwa [mul_neg, mul_one] at h₁
    exact h₁'.mul h₂
  have hzero (y : Space) (hy : y ∉ K) : dt univ f (y, s) = 0 := by
    have hv' : (fun r ↦ f (y, r)) = 0 := funext fun r ↦ hv r (mem_univ _) y hy
    simp [dt, hv']
  have he : (fun r ↦ ∫ y in K, F r y) = moving f t x := by
    funext r
    rw [moving, orbit_shift]
    change (∫ y in K, F r y) = ∫ y, F r y
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun y hy ↦ mul_eq_zero_of_right _ (hv r (mem_univ _) y hy)
  have hdiff := hd.hasDerivAt
  rw [he, ContinuousLinearMap.integral_apply hi] at hdiff
  have hI : (∫ y in K, (fderiv ℝ (fun r ↦ F r y) s) 1) =
      ∫ y, (-(laplace (kernel (t - s)) (x - y)) * f (y, s) +
        kernel (t - s) (x - y) * dt univ f (y, s)) := by
    change (∫ y in K, deriv (fun r ↦ F r y) s) = _
    simp_rw [(hg _).deriv]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hv s (mem_univ _) y hy, hzero y hy, mul_zero, mul_zero, zero_add]
  rw [hI] at hdiff
  have hk : ContDiff ℝ (⊤ : ℕ∞) (kernel (t - s)) := TauCeti.contDiff_heatKernel _
  have hsf := Spatial.smooth_slice hf.smooth (mem_univ s)
  have hi₁ := continuous_mul_compact
    (shift_smooth (laplace_smooth hk) x).continuous.neg hsf.continuous (hf.supp.slice (mem_univ s))
  have hi₂ := continuous_mul_compact (shift_smooth hk x).continuous
    (slice_continuous (hf.dt univ_interval).smooth (mem_univ s))
    ((hf.dt univ_interval).supp.slice (mem_univ s))
  have hi₃ := continuous_mul_compact (shift_smooth hk x).continuous
    (slice_continuous (hf.lap univ_interval).smooth (mem_univ s))
    ((hf.lap univ_interval).supp.slice (mem_univ s))
  simp only [shifted, Pi.neg_apply] at hi₁ hi₂ hi₃
  rw [integral_add hi₁ hi₂] at hdiff
  simp_rw [neg_mul, integral_neg] at hdiff
  rw [← transfer_laplace hsf (hf.supp.slice (mem_univ s)) hk] at hdiff
  rw [moving, orbit_shift]
  change HasDerivAt (moving f t x)
    (∫ y, kernel (t - s) (x - y) * (dt univ f (y, s) - lap f (y, s))) s
  simp_rw [mul_sub]
  rw [integral_sub hi₂ hi₃, sub_eq_neg_add]
  exact hdiff

end DoubleExp.Pool.HeatKernel
