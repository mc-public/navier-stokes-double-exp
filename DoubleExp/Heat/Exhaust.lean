module

public import DoubleExp.Heat.Dissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Whole-space weighted dissipation with no loss in the constant

Two uses of Fatou suffice. In space each fixed point eventually lies in the
region where the cutoff is one. In time we use only the measurability of the
compactly supported energies. No monotonicity of the chosen bump is needed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Real Set Filter Conj Energy Spatial Metric
open scoped ENNReal Topology

def extent (n : ℕ) : ℝ := (n : ℝ) + 1
def integralLoss (v : Velocity) (n : ℕ) (r : ℝ) := ENNReal.ofReal (localLoss (extent n) v r)
def globalLoss (v : Velocity) (r : ℝ) := ENNReal.ofReal (2 * r) * gradL2 v r ^ 2

variable {A M r : ℝ} {u a e v : Velocity} {p : Pressure}

theorem extent_pos (n : ℕ) : 0 < extent n := by unfold extent; positivity

theorem extent_limit : Tendsto extent atTop atTop :=
  tendsto_atTop_mono (fun n ↦ show (n : ℝ) ≤ extent n from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem full_at (y : Space) : ∀ᶠ n in atTop, ∀ r : ℝ, test (extent n) (y, r) = 1 := by
  filter_upwards [extent_limit.eventually (eventually_gt_atTop (2 * ‖y‖))] with n hn
  exact test_inner (extent_pos n) (mem_ball_zero_iff.mpr (by linarith))

theorem loss_measurable (hv : Smooth radii v) (n : ℕ) :
    AEMeasurable (integralLoss v n) (volume.restrict radii) :=
  ((localLoss_continuous (extent_pos n) hv).aestronglyMeasurable
    (show MeasurableSet radii from measurableSet_Icc)).aemeasurable.ennreal_ofReal

theorem loss_liminf (hv : Smooth radii v) (hr : r ∈ radii) :
    globalLoss v r ≤ liminf (fun n ↦ integralLoss v n r) atTop := by
  let f := fun n (y : Space) ↦ ENNReal.ofReal (2 * r) *
    ENNReal.ofReal (test (extent n) (y, r) * gradSq v (y, r))
  have hm (n : ℕ) : Measurable (f n) := by
    have ht := test_loss radii_ok (test_valid (extent_pos n) radii) hv
    exact measurable_const.mul (slice_continuous ht.smooth hr).measurable.ennreal_ofReal
  have he (n : ℕ) : integralLoss v n r = ∫⁻ y, f n y := by
    have hw := weighted_integral (extent_pos n) hr (smooth_dissipation radii_ok hv)
      (gradSq_nonneg v)
    rw [integralLoss, localLoss, ENNReal.ofReal_mul (mul_nonneg zero_le_two hr.1), loss, hw,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [he]
  refine le_trans ?_ (lintegral_liminf_le hm)
  rw [globalLoss, grad_integral radii_ok hv hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  have ht : Tendsto (fun n ↦ f n y) atTop
      (𝓝 (ENNReal.ofReal (2 * r) * ENNReal.ofReal (gradSq v (y, r)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [full_at y] with n hn
    simp only [f, hn, one_mul]
  exact ht.liminf_eq.ge

theorem Profile.dissipation (h : Profile A M u p a e) :
    (∫⁻ r in radii, globalLoss (remainder u a) r) ≤ ENNReal.ofReal (dissCost * A ^ 4) := by
  have hl : ∀ᶠ n in atTop, (∫⁻ r in radii, integralLoss (remainder u a) n r) ≤
      ENNReal.ofReal (dissCost * A ^ 4) := extent_limit.eventually h.local_lintegral
  refine (setLIntegral_mono' (show MeasurableSet radii from measurableSet_Icc)
    (fun _ hr ↦ loss_liminf h.rest hr)).trans ((lintegral_liminf_le'
      (loss_measurable h.rest)).trans ?_)
  exact (liminf_le_limsup_of_frequently_le hl.frequently).trans_eq tendsto_const_nhds.limsup_eq

end DoubleExp.Heat
