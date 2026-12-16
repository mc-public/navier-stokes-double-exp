module

public import DoubleExp.Epoch.Density
public import DoubleExp.Calculus.Parabolic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square-root clock for the energy comparison

No inverse derivative at the initial endpoint is used. The one-dimensional
Jacobian is 2r and vanishes at r = 0, so the weighted L⁶ estimate has no singular
time integral. The velocity and pressure keep their original spatial coordinates.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Real MeasureTheory Set Conj
open scoped ENNReal

def physical := Icc (-2 : ℝ) 0
def radii := Icc (0 : ℝ) (√2)
def clock (r : ℝ) := -2 + r ^ 2
def run {E : Type} (u : SpaceTime → E) (z : SpaceTime) := u (z.1, clock z.2)

theorem physical_ok : IntervalOK physical := interval_closed (by norm_num)
theorem radii_ok : IntervalOK radii := interval_closed (by positivity)
theorem start : (-2 : ℝ) ∈ physical := left_mem_Icc.mpr (by norm_num)
theorem zero_mem : (0 : ℝ) ∈ radii := left_mem_Icc.mpr (by positivity)
theorem clock_zero : clock 0 = -2 := by norm_num [clock]
theorem clock_end : clock (√2) = 0 := by rw [clock, sq_sqrt zero_le_two, neg_add_cancel]

theorem clock_maps : MapsTo clock radii physical := by
  intro r hr
  have h := pow_le_pow_left₀ hr.1 hr.2 2
  rw [sq_sqrt zero_le_two] at h
  unfold clock
  constructor <;> linarith [sq_nonneg r]

theorem clock_inj : InjOn clock radii := by
  intro a ha b hb he
  exact (sq_eq_sq₀ ha.1 hb.1).mp (add_left_cancel he)

theorem clock_image : clock '' radii = physical := by
  refine Subset.antisymm clock_maps.image_subset ?_
  intro t ht
  have hp : 0 ≤ t + 2 := by linarith [ht.1]
  refine ⟨√(t + 2), ⟨sqrt_nonneg _, sqrt_le_sqrt (by linarith [ht.2])⟩, ?_⟩
  rw [clock, sq_sqrt hp]
  ring

theorem clock_derivative (r : ℝ) : HasDerivAt clock (2 * r) r := by
  unfold clock
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    ((hasDerivAt_id' r).pow 2).const_add (-2)

theorem change_time (F : ℝ → ℝ≥0∞) :
    (∫⁻ t in physical, F t) = ∫⁻ r in radii, ENNReal.ofReal (2 * r) * F (clock r) := by
  rw [← clock_image, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r ↦ 2 * r)
    (show MeasurableSet radii from measurableSet_Icc)
    (fun r _ ↦ (clock_derivative r).hasDerivWithinAt) clock_inj]
  exact setLIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
    rw [abs_of_nonneg (mul_nonneg zero_le_two hr.1)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E}

theorem run_smooth (hu : Smooth physical u) : Smooth radii (run u) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpaceTime ↦ (z.1, clock z.2)) := by
    unfold clock
    fun_prop
  exact hu.comp hc.contDiffOn fun _ hz ↦ ⟨mem_univ _, clock_maps hz.2⟩

theorem run_time (hu : Smooth physical u) {z : SpaceTime} (hz : z ∈ strip radii) :
    dt radii (run u) z = (2 * z.2) • dt physical u (z.1, clock z.2) := by
  have h := has_dt (z := (z.1, clock z.2)) physical_ok.unique hu ⟨mem_univ _, clock_maps hz.2⟩
  exact (h.scomp z.2 (clock_derivative z.2).hasDerivWithinAt clock_maps).derivWithin
    (radii_ok.unique _ hz.2)

theorem six_change (v : Velocity) : (∫⁻ t in physical, sliceNorm v 6 t ^ 2) =
    ∫⁻ r in radii, ENNReal.ofReal (2 * r) * sliceNorm (run v) 6 r ^ 2 :=
  change_time (fun t ↦ sliceNorm v 6 t ^ 2)

end DoubleExp.Heat
