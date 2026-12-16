module

public import DoubleExp.Energy.Parts
public import DoubleExp.Weights.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local energy equality with both time endpoints retained

The test may vary in time. A fixed spatial cutoff gives the identity used in
the normalized backward test. The integrated form is valid on every closed
subinterval, without any extension of the solution beyond its time domain.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Energy

open Set MeasureTheory Conj

def stored (φ : ScalarField) (u : Velocity) := φ * speed u
def loss (φ : ScalarField) (u : Velocity) := φ * gradSq u
def flux (φ : ScalarField) (u : Velocity) (p : Pressure) :=
  lap φ * speed u + advect u φ * head u p
def work (J : Set ℝ) (φ : ScalarField) (u : Velocity) (p : Pressure) :=
  dt J φ * speed u + flux φ u p

variable {J : Set ℝ} {s a b : ℝ} {u : Velocity} {p : Pressure} {φ : ScalarField}

theorem test_stored (hφ : Test J φ) (hu : Smooth J u) : Test J (stored φ u) :=
  test_mul hφ (smooth_speed hu)

theorem test_loss (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) : Test J (loss φ u) :=
  test_mul hφ (smooth_dissipation h hu)

theorem test_flux (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hp : Smooth J p) :
    Test J (flux φ u p) :=
  (test_mul (hφ.lap h) (smooth_speed hu)).add (test_mul (test_advect h hu hφ) (smooth_head hu hp))

theorem test_work (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hp : Smooth J p) :
    Test J (work J φ u p) :=
  (test_mul (hφ.dt h) (smooth_speed hu)).add (test_flux h hφ hu hp)

theorem balance (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hp : Smooth J p)
    (hns : SolvesOn u p J) (hs : s ∈ J) :
    total (dt J (stored φ u)) s + 2 * total (loss φ u) s = total (work J φ u p) s := by
  have he : EqOn (dt J (stored φ u) + (2 : ℝ) • loss φ u)
      (dt J φ * speed u + (φ * lap (speed u) - φ * advect u (head u p))) (strip J) := by
    intro z hz
    have ht : dt J (stored φ u) z = φ z * dt J (speed u) z + dt J φ z * speed u z :=
      time_smul h hφ.smooth (smooth_speed hu) hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht, loss]
    linarith only [congrArg (fun r ↦ φ z * r) (pointwise h hu hp hns hz)]
  have ht := test_mul (hφ.dt h) (smooth_speed hu)
  have hl := test_mul hφ (h.laplacian (smooth_speed hu))
  have ha := test_mul hφ (smooth_advect h.unique hu (smooth_head hu hp))
  have hd := total_eq he hs
  have hw : total ((2 : ℝ) • loss φ u) s = 2 * total (loss φ u) s :=
    integral_const_mul _ (fun y : Space ↦ loss φ u (y, s))
  rw [total_add ((test_stored hφ hu).dt h) ((test_loss h hφ hu).const_smul _) hs, hw,
    total_add ht (hl.sub ha) hs, total_sub hl ha hs, lap_parts h hφ (smooth_speed hu) hs,
    advect_parts h hφ hu (smooth_head hu hp) hns hs, sub_neg_eq_add] at hd
  rw [hd, work, total_add ht (test_flux h hφ hu hp) hs, flux,
    total_add (test_mul (hφ.lap h) (smooth_speed hu))
      (test_mul (test_advect h hu hφ) (smooth_head hu hp)) hs]

theorem derivative (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hp : Smooth J p)
    (hns : SolvesOn u p J) (hs : s ∈ J) :
    HasDerivWithinAt (total (stored φ u))
      (total (work J φ u p) s - 2 * total (loss φ u) s) J s := by
  rw [← balance h hφ hu hp hns hs, add_sub_cancel_right]
  exact integral_time_derivative h (test_stored hφ hu) hs

theorem integrated (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hp : Smooth J p)
    (hns : SolvesOn u p J) (hab : a ≤ b) (hi : Icc a b ⊆ J) :
    total (stored φ u) b + 2 * (∫ t in Icc a b, total (loss φ u) t) =
      total (stored φ u) a + ∫ t in Icc a b, total (work J φ u p) t := by
  let g := fun t ↦ total (work J φ u p) t - 2 * total (loss φ u) t
  have hw := (total_continuous h (test_work h hφ hu hp)).mono hi
  have hl := (total_continuous h (test_loss h hφ hu)).mono hi
  have hg : ContinuousOn g (Icc a b) := hw.sub (continuousOn_const.mul hl)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (total (stored φ u)) (g t) t :=
    (derivative h hφ hu hp hns (hi (Ioo_subset_Icc_self ht))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hi)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((total_continuous h (test_stored hφ hu)).mono hi) hd
    (hg.intervalIntegrable_of_Icc hab)
  unfold g at hh
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_sub hw.integrableOn_Icc (hl.integrableOn_Icc.const_mul 2), integral_const_mul] at hh
  linarith only [hh]

theorem static_work (J : Set ℝ) (ψ : Space → ℝ) (u : Velocity) (p : Pressure) :
    work J (Cut.static ψ) u p = flux (Cut.static ψ) u p := by
  funext z
  have he : dt J (Cut.static ψ) z = 0 := by simp [dt, Cut.static]
  simp only [work, Pi.add_apply, Pi.mul_apply, he, zero_mul, zero_add]

theorem static_balance {ψ : Space → ℝ} (h : IntervalOK J) (hφ : Test J (Cut.static ψ))
    (hu : Smooth J u) (hp : Smooth J p) (hns : SolvesOn u p J) (hab : a ≤ b) (hi : Icc a b ⊆ J) :
    total (stored (Cut.static ψ) u) b + 2 * (∫ t in Icc a b, total (loss (Cut.static ψ) u) t) =
      total (stored (Cut.static ψ) u) a + ∫ t in Icc a b, total (flux (Cut.static ψ) u p) t := by
  rw [integrated h hφ hu hp hns hab hi, static_work]

end DoubleExp.Energy
