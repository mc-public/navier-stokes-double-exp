module

public import DoubleExp.Smallness.Normalize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Energy balance using the equations only inside the open cylinder

The factor multiplying the equation is zero off the ball. Incompressibility
is needed only for the same factor times div u. The endpoint energy identity
uses the interior equation and continuity of the smooth test integrals.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Energy Filter

structure LocalTest (φ : ScalarField) : Prop extends Test univ φ where
  vanishes : ∀ z, z.1 ∉ B 1 → φ z = 0

variable {u : Velocity} {p : Pressure} {g φ : ScalarField} {s : ℝ}

theorem whole (z : SpaceTime) : z ∈ strip univ := ⟨mem_univ _, mem_univ _⟩

theorem Core.divergence (h : Core u p) (ht : LocalTest φ) (hs : s ∈ times 1) (x : Space) :
    (∑ i, dx i (φ * component u i) (x, s)) = advect u φ (x, s) := by
  have hd : φ (x, s) * (∑ i, dx i (component u i) (x, s)) = 0 := by
    by_cases hx : x ∈ B 1
    · exact mul_eq_zero_of_right _ (h.solves.2.2 (x, s) ⟨hx, hs⟩).1
    · exact mul_eq_zero_of_left (ht.vanishes (x, s) hx) _
  simp only [dx_mul _ ht.smooth (smooth_component _ h.vel) (whole (x, s)),
    Finset.sum_add_distrib, ← Finset.mul_sum, hd, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem Core.parts (h : Core u p) (ht : LocalTest φ) (hs : s ∈ times 1) (hg : Smooth univ g) :
    total (φ * advect u g) s = -total (advect u φ * g) s := by
  have hi (i) := test_mul ht.toTest (smooth_component i h.vel)
  have he : φ * advect u g = fun z ↦ ∑ i, (φ * component u i * dx i g) z := by
    funext z
    simp only [advect, Pi.mul_apply, Finset.mul_sum, mul_assoc]
  have hw : total (advect u φ * g) s = total (fun z ↦ ∑ i, (dx i (φ * component u i) * g) z) s := by
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    simp only [Pi.mul_apply, ← Finset.sum_mul, h.divergence ht hs x]
  rw [he, hw, total_sum _ (fun i ↦ test_mul (hi i) (univ_interval.spatial hg i)) (mem_univ _),
    total_sum _ (fun i ↦ test_mul ((hi i).dx univ_interval i) hg) (mem_univ _),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Energy.parts univ_interval (hi i) hg (mem_univ s) i

theorem Core.balance (h : Core u p) (ht : LocalTest φ) (hs : s ∈ times 1) :
    total (dt univ (stored φ u)) s + 2 * total (loss φ u) s = total (work univ φ u p) s := by
  have he : total (dt univ (stored φ u) + (2 : ℝ) • loss φ u) s =
      total (dt univ φ * speed u + (φ * lap (speed u) - φ * advect u (Energy.head u p))) s := by
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    have hd : dt univ (stored φ u) (x, s) = φ (x, s) * dt univ (speed u) (x, s) +
        dt univ φ (x, s) * speed u (x, s) :=
      time_smul univ_interval ht.smooth (smooth_speed h.vel) (whole _)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd, loss]
    by_cases hx : x ∈ B 1
    · have hh := h.pointwise (z := (x, s)) ⟨hx, hs⟩
      linarith only [congrArg (fun v ↦ φ (x, s) * v) hh]
    · simp [ht.vanishes (x, s) hx]
  have hφ := ht.toTest
  have hd := test_mul (hφ.dt univ_interval) (smooth_speed h.vel)
  have hl := test_mul hφ (univ_interval.laplacian (smooth_speed h.vel))
  have ha := test_mul hφ (smooth_advect univ_interval.unique h.vel (smooth_head h.vel h.pres))
  have hw : total ((2 : ℝ) • loss φ u) s = 2 * total (loss φ u) s :=
    integral_const_mul _ (fun y : Space ↦ loss φ u (y, s))
  have hm := mem_univ s
  rw [total_add ((test_stored hφ h.vel).dt univ_interval)
      ((test_loss univ_interval hφ h.vel).const_smul _) hm, hw, total_add hd (hl.sub ha) hm,
    total_sub hl ha hm, lap_parts univ_interval hφ (smooth_speed h.vel) hm,
    h.parts ht hs (smooth_head h.vel h.pres), sub_neg_eq_add] at he
  rw [he, work, total_add hd (test_flux univ_interval hφ h.vel h.pres) hm, flux,
    total_add (test_mul (hφ.lap univ_interval) (smooth_speed h.vel))
      (test_mul (test_advect univ_interval h.vel hφ) (smooth_head h.vel h.pres)) hm]

theorem Core.integrated (h : Core u p) (ht : LocalTest φ) (hs : s ∈ Icc (-1 : ℝ) 0) :
    total (stored φ u) s + 2 * (∫ t in Icc (-1 : ℝ) s, total (loss φ u) t) =
      total (stored φ u) (-1) + ∫ t in Icc (-1 : ℝ) s, total (work univ φ u p) t := by
  let G := fun t ↦ total (work univ φ u p) t - 2 * total (loss φ u) t
  have hφ := ht.toTest
  have hi := subset_univ (Icc (-1 : ℝ) s)
  have hw := (total_continuous univ_interval (test_work univ_interval hφ h.vel h.pres)).mono hi
  have hl := (total_continuous univ_interval (test_loss univ_interval hφ h.vel)).mono hi
  have hg : ContinuousOn G (Icc (-1 : ℝ) s) := hw.sub (continuousOn_const.mul hl)
  have hd (t : ℝ) (ht' : t ∈ Ioo (-1) s) : HasDerivAt (total (stored φ u)) (G t) t := by
    have hm : t ∈ times 1 := ⟨by linarith [ht'.1], ht'.2.trans_le hs.2⟩
    rw [show G t = total (dt univ (stored φ u)) t by
      unfold G; rw [← h.balance ht hm, add_sub_cancel_right]]
    exact (integral_time_derivative univ_interval (test_stored hφ h.vel) (mem_univ t)).hasDerivAt
      univ_mem
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((total_continuous univ_interval (test_stored hφ h.vel)).mono hi) hd
    (hg.intervalIntegrable_of_Icc hs.1)
  unfold G at he
  rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
    integral_sub hw.integrableOn_Icc (hl.integrableOn_Icc.const_mul 2), integral_const_mul] at he
  linarith only [he]

end DoubleExp.Smallness
