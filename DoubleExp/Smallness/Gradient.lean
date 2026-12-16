module

public import DoubleExp.Smallness.Decomposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Spatial gradient of the smooth pressure component

The fixed compact kernel has a bounded first derivative. Comparing its two
translates bounds every spatial derivative by the same measurable function
of time, without taking a supremum over a moving family of representatives.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Real Set Metric MeasureTheory Radial Filter
open scoped ENNReal Topology

def magnitude (p : Pressure) (t : ℝ) := ∫ y in B 1, ‖p (y, t)‖

structure KernelBound (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ y : Space, ‖fderiv ℝ k y‖ ≤ K

variable {p : Pressure} {x y : Space} {K r : ℝ}

theorem magnitude_nonneg (p : Pressure) (t : ℝ) : 0 ≤ magnitude p t :=
  integral_nonneg fun _ ↦ norm_nonneg _

theorem magnitude_measurable (hp : Continuous p) : StronglyMeasurable (magnitude p) :=
  hp.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (B 1))

theorem magnitude_integrable (hp : Continuous p) (t : ℝ) :
    IntegrableOn (fun y ↦ ‖p (y, t)‖) (B 1) volume := by
  have hc : Continuous (slice p t) := hp.comp (continuous_id.prodMk continuous_const)
  exact (hc.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem kernel_bound : ∃ K, KernelBound K := by
  obtain ⟨L, hl⟩ := (k_compact.fderiv ℝ).exists_bound_of_continuous
    (k_smooth.continuous_fderiv (by simp))
  exact ⟨1 + |L|, by positivity, fun y ↦ (hl y).trans (by linarith [le_abs_self L])⟩

theorem KernelBound.translate (h : KernelBound K) (x y z : Space) :
    ‖Radial.density x 1 z - Radial.density y 1 z‖ ≤ K * ‖x - y‖ := by
  have he := (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ k_smooth.differentiable (by simp) w) (fun w _ ↦ h.bound w)
    (mem_univ (z - y)) (mem_univ (z - x))
  simpa only [Radial.density, zoom, one_pow, one_mul, one_smul, sub_sub_sub_cancel_left,
    norm_sub_rev y x] using he

theorem density_zero (hx : x ∈ region) (hy : y ∉ B 1) : Radial.density x 1 y = 0 := by
  have hs : B inner ⊆ B 1 := ball_subset_ball (inner_lt.trans radius_lt).le
  exact density_outside (by norm_num) fun he ↦ hy (hs (inside hx he))

theorem regular_ball (p : Pressure) (hx : x ∈ region) (t : ℝ) :
    regularPart p (x, t) = ∫ y in B 1, Radial.density x 1 y * p (y, t) := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    mul_eq_zero_of_left (density_zero hx hy) (p (y, t))).symm

theorem KernelBound.regular_sub (h : KernelBound K) (hp : Continuous p)
    (hx : x ∈ region) (hy : y ∈ region) (t : ℝ) :
    ‖regularPart p (x, t) - regularPart p (y, t)‖ ≤ K * magnitude p t * ‖x - y‖ := by
  have hc : Continuous (slice p t) := hp.comp (continuous_id.prodMk continuous_const)
  have hi (w : Space) : IntegrableOn (fun z ↦ Radial.density w 1 z * p (z, t)) (B 1) volume :=
    (weighted_integrable hc.locallyIntegrable w (by norm_num : (1 / 2 : ℝ) < 1)).integrableOn
  rw [regular_ball p hx, regular_ball p hy, ← integral_sub (hi x) (hi y), mul_right_comm,
    magnitude, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((magnitude_integrable hp t).const_mul _) ?_
  exact ae_of_all _ fun z ↦ by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h.translate x y z) (norm_nonneg _)

theorem KernelBound.gradient (h : KernelBound K) (hp : Continuous p) (hx : x ∈ region) (t : ℝ) :
    ‖fderiv ℝ (slice (regularPart p) t) x‖ ≤ K * magnitude p t := by
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg h.pos.le (magnitude_nonneg p t)) ?_
  filter_upwards [(show IsOpen region from isOpen_ball).mem_nhds hx] with y hy
  exact h.regular_sub hp hy hx t

theorem KernelBound.partial (h : KernelBound K) (hp : Continuous p) (hx : x ∈ region) (t : ℝ)
    (i : Fin 3) : |dx i (regularPart p) (x, t)| ≤ K * magnitude p t := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (slice (regularPart p) t) x).le_opNorm (EuclideanSpace.single i 1)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (by simp [EuclideanSpace.single])).trans
      (h.gradient hp hx t))

def variation (p : Pressure) := gauge (regularPart p) (fun t ↦ regularPart p (0, t))

theorem variation_continuous (hp : ContDiff ℝ (⊤ : ℕ∞) p) : Continuous (variation p) :=
  (regular_smooth hp).continuous.sub ((regular_smooth hp).continuous.comp
    (continuous_const.prodMk continuous_snd))

theorem KernelBound.variation (h : KernelBound K) (hp : Continuous p) (hr : r ≤ 1 / 2)
    {z : SpaceTime} (hz : z ∈ Q r) : ‖Smallness.variation p z‖ ≤ K * r * ‖magnitude p z.2‖ := by
  have hx : z.1 ∈ region := ball_subset_ball (by linarith : r ≤ 3 / 4) hz.1
  have he := h.regular_sub hp hx (show (0 : Space) ∈ region from mem_ball_self (by norm_num)) z.2
  rw [sub_zero] at he
  rw [Real.norm_of_nonneg (magnitude_nonneg _ _), mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz.1).le
    (mul_nonneg h.pos.le (magnitude_nonneg _ _)))

end DoubleExp.Smallness
