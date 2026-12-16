module

public import PoolProbe.HeatTrace

/-! # Duhamel representation with a divergence source

Time integrability after transferring the derivative follows from equality with
the heat orbit of the differentiated smooth source. The equation is used only
at strictly interior times, even when the answer is evaluated at the top.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Conj Conj.Cut Elliptic Smallness

def fluxOrbit (F : ScalarField) (i : Fin 3) (t : ℝ) (x : Space) (s : ℝ) :=
  ∫ y, partialAt i (kernel (t - s)) y * F (x - y, s)

theorem moving_integrand {f : ScalarField} (hf : Test univ f) (s t : ℝ) (x : Space) :
    Integrable (fun y ↦ kernel (t - s) (x - y) * f (y, s)) volume :=
  continuous_mul_compact (shift_smooth (TauCeti.contDiff_heatKernel (t - s)) x).continuous
    (slice_continuous hf.smooth (mem_univ s)) (hf.supp.slice (mem_univ s))

theorem moving_flux {F : ScalarField} (hF : Test univ F) (i : Fin 3) (s t : ℝ) (x : Space) :
    moving (dx i F) t x s = fluxOrbit F i t x s :=
  orbit_partial (Spatial.smooth_slice hF.smooth (mem_univ s))
    (hF.supp.slice (mem_univ s)) _ _ _

theorem flux_intervalIntegrable {F : ScalarField} (hF : Test univ F) (i : Fin 3) {a t : ℝ}
    (hat : a ≤ t) (x : Space) : IntervalIntegrable (fluxOrbit F i t x) volume a t := by
  rw [← funext (fun s ↦ moving_flux hF i s t x)]
  exact moving_integrable (hF.dx univ_interval i) hat x

theorem flux_representation {f G : ScalarField} {F : Fin 3 → ScalarField}
    (hf : Test univ f) (hF : ∀ i, Test univ (F i)) (hG : Test univ G)
    {a t : ℝ} (hat : a < t) (x : Space) (hzero : ∀ y, f (y, a) = 0)
    (he : ∀ s ∈ Ioo a t, ∀ y, forward f (y, s) = (∑ i, dx i (F i) (y, s)) + G (y, s)) :
    f (x, t) = (∑ i, ∫ s in a..t, fluxOrbit (F i) i t x s) + ∫ s in a..t, moving G t x s := by
  have hi (i : Fin 3) := flux_intervalIntegrable (hF i) i hat.le x
  have hj : IntervalIntegrable (fun s ↦ ∑ i, fluxOrbit (F i) i t x s) volume a t := by
    have hsum : (∑ i, fluxOrbit (F i) i t x) = (fun s ↦ ∑ i, fluxOrbit (F i) i t x s) := by
      funext s
      rw [Finset.sum_apply]
    exact hsum ▸ IntervalIntegrable.sum Finset.univ (fun i _ ↦ hi i)
  rw [representation hf hat x hzero, ← intervalIntegral.integral_finsetSum (fun i _ ↦ hi i),
    ← intervalIntegral.integral_add hj (moving_integrable hG hat.le x)]
  apply intervalIntegral.integral_congr_Ioo_of_le hat.le
  intro s hs
  have hd (i : Fin 3) := moving_integrand ((hF i).dx univ_interval i) s t x
  have hsum : Integrable (fun y : Space ↦ ∑ i, kernel (t - s) (x - y) * dx i (F i) (y, s)) volume :=
    integrable_finsetSum _ fun i _ ↦ hd i
  simp_rw [← moving_flux (hF _) _ s t x]
  simp only [moving, orbit_shift, slice]
  simp_rw [he s hs, mul_add, Finset.mul_sum]
  rw [integral_add hsum (moving_integrand hG s t x), integral_finsetSum _ (fun i _ ↦ hd i)]

end DoubleExp.Pool.HeatKernel
