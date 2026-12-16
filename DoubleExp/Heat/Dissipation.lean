module

public import DoubleExp.Heat.Boundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted dissipation on expanding physical balls

The differentiated quantity is the negative stored energy. Its terminal value
is nonpositive and its initial value is exactly zero. We never assume the
unweighted initial L² norm can be bounded by the critical constant.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Real Set Filter Conj Energy
open scoped ENNReal

def unitCost : ℝ := 8 + 18 * ceiling
def dissCost : ℝ := √2 * unitCost
def localLoss (R : ℝ) (v : Velocity) (r : ℝ) := 2 * r * total (loss (test R) v) r

variable {A M R r : ℝ} {u a e v : Velocity} {p : Pressure}

theorem unitCost_pos : 0 < unitCost := by
  have := zero_lt_one.trans_le ceiling_ge
  unfold unitCost
  positivity

theorem dissCost_pos : 0 < dissCost := mul_pos (by positivity) unitCost_pos

theorem localLoss_continuous (hR : 0 < R) (hv : Smooth radii v) :
    ContinuousOn (localLoss R v) radii :=
  (continuousOn_const.mul continuousOn_id).mul
    (total_continuous radii_ok (test_loss radii_ok (test_valid hR _) hv))

theorem localLoss_nonneg (R : ℝ) (v : Velocity) (hr : r ∈ radii) : 0 ≤ localLoss R v r :=
  mul_nonneg (mul_nonneg zero_le_two hr.1) (loss_nonneg _ _ _)

theorem Profile.rate_bound (h : Profile A M u p a e) (hR : 0 < R) (hr : r ∈ radii)
    (hw : total (boundary (test R) (run u) a (remainder u a) (run p)) r ≤ 1) :
    localLoss R (remainder u a) r - unitCost * A ^ 4 ≤ -rate (test R) u a e p r := by
  have hu : r ≤ 2 := hr.2.trans (sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
  have he := (abs_le.mp (h.error_estimate hr R)).1
  have ha : 1 ≤ A ^ 4 := one_le_pow₀ (by linarith [h.large])
  have hb := mul_le_mul_of_nonneg_left hw (mul_nonneg zero_le_two hr.1)
  unfold localLoss unitCost rate
  dsimp only
  linarith only [hu, he, ha, hb, h.bulk_estimate hr hR]

theorem Profile.local_estimate (h : Profile A M u p a e) (hR : 0 < R)
    (hw : ∀ r ∈ radii, total (boundary (test R) (run u) a (remainder u a) (run p)) r ≤ 1) :
    (∫ r in radii, localLoss R (remainder u a) r) ≤ dissCost * A ^ 4 := by
  let v := remainder u a
  let E := total (stored (test R) v)
  let G := fun r ↦ localLoss R v r - unitCost * A ^ 4
  have he : ContinuousOn (fun r ↦ -E r) radii :=
    (total_continuous radii_ok (test_stored (test_valid hR _) h.rest)).neg
  have hd (r : ℝ) (hr : r ∈ Ioo 0 (√2)) :
      HasDerivWithinAt (fun s ↦ -E s) (-rate (test R) u a e p r) (Ioi r) r :=
    (((h.energy_derivative (test_valid hR _) (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).neg).hasDerivWithinAt
  have hl : IntegrableOn (localLoss R v) radii volume :=
    (localLoss_continuous hR h.rest).integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ ↦ unitCost * A ^ 4) radii volume :=
    integrableOn_const (by simp [radii])
  have hg : IntegrableOn G radii volume := hl.sub hc
  have hle (r : ℝ) (hr : r ∈ Ioo 0 (√2)) : G r ≤ -rate (test R) u a e p r :=
    h.rate_bound hR (Ioo_subset_Icc_self hr) (hw _ (Ioo_subset_Icc_self hr))
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (sqrt_nonneg 2) he hd hg hle
  have h₀ : E 0 = 0 := by simp [E, v, total, stored, speed, h.rest_zero]
  have h₁ : 0 ≤ E (√2) := stored_nonneg _ _ _
  unfold G at hi
  unfold radii at hl hc
  rw [intervalIntegral.integral_of_le (sqrt_nonneg 2), ← integral_Icc_eq_integral_Ioc,
    integral_sub hl hc, setIntegral_const, Real.volume_real_Icc, sub_zero,
    max_eq_left (sqrt_nonneg 2), smul_eq_mul, h₀] at hi
  change (∫ r in Icc 0 (√2), localLoss R v r) ≤ √2 * unitCost * A ^ 4
  linarith only [hi, h₁]

theorem Profile.local_lintegral (h : Profile A M u p a e) : ∀ᶠ R in atTop,
    (∫⁻ r in radii, ENNReal.ofReal (localLoss R (remainder u a) r)) ≤
      ENNReal.ofReal (dissCost * A ^ 4) := by
  filter_upwards [h.wall_small] with R hR
  have hi : IntegrableOn (localLoss R (remainder u a)) radii volume :=
    (localLoss_continuous hR.1 h.rest).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict radii] localLoss R (remainder u a) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet radii from measurableSet_Icc)] with r hr
    exact localLoss_nonneg _ _ hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal (h.local_estimate hR.1 hR.2)

end DoubleExp.Heat
