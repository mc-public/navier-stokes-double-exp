module

public import DoubleExp.Heat.Exhaust
public import DoubleExp.Epoch.Theorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quantitative L² in time, L⁶ in space bound in Lemma 3.3

All qualitative solution bounds have disappeared. The two contributions are
the Sobolev norm of the perturbation and the uniform smoothing estimate on the
comparison. The Jacobian of the square-root clock is retained in both terms.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Real Set MeasureTheory Spatial
open scoped ENNReal

def finalCost : ℝ := 4 * ((sobolevConstant : ℝ) ^ 2 * dissCost + 2 * ceiling * √2)

variable {A M r : ℝ} {u a e : Velocity} {p : Pressure}

theorem finalCost_pos : 0 < finalCost := by
  have := dissCost_pos
  have := zero_lt_one.trans_le ceiling_ge
  unfold finalCost
  positivity

theorem Profile.sobolev_loss (h : Profile A M u p a e) (hr : r ∈ radii) :
    ENNReal.ofReal (2 * r) * sliceNorm (remainder u a) 6 r ^ 2 ≤
      (sobolevConstant : ℝ≥0∞) ^ 2 * globalLoss (remainder u a) r := by
  have hl := (h.rest_two hr).trans_lt ENNReal.ofReal_lt_top
  have hh := sobolev radii_ok h.rest hr hl.ne
  rw [globalLoss, mul_left_comm, ← mul_pow]
  exact mul_le_mul_right (ENNReal.pow_le_pow_left hh) _

theorem six_add (u a : Velocity) (r : ℝ) :
    sliceNorm (run u) 6 r ^ 2 ≤ 4 * (sliceNorm (remainder u a) 6 r ^ 2 + sliceNorm a 6 r ^ 2) := by
  have he : (fun x ↦ run u (x, r)) = (fun x ↦ remainder u a (x, r)) + (fun x ↦ a (x, r)) := by
    funext x
    simp only [remainder, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  unfold sliceNorm
  rw [he]
  exact (ENNReal.pow_le_pow_left (eLpNorm_add_le (by norm_num))).trans (Energy.sq_add _ _)

theorem Profile.six_point (h : Profile A M u p a e) (hr : r ∈ radii) :
    ENNReal.ofReal (2 * r) * sliceNorm (run u) 6 r ^ 2 ≤
      4 * ((sobolevConstant : ℝ≥0∞) ^ 2 * globalLoss (remainder u a) r +
        ENNReal.ofReal (2 * ceiling * A ^ 2)) := by
  refine (mul_le_mul_right (six_add u a r) _).trans ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_right (add_le_add (h.sobolev_loss hr) (h.six _ hr)) _

theorem absorb_second (ha : 2 ≤ A) :
    4 * ((sobolevConstant : ℝ≥0∞) ^ 2 * ENNReal.ofReal (dissCost * A ^ 4) +
      ENNReal.ofReal (2 * ceiling * A ^ 2) * volume radii) ≤
        ENNReal.ofReal (finalCost * A ^ 4) := by
  have hc := zero_lt_one.trans_le ceiling_ge
  have hp := dissCost_pos
  have hA : 1 ≤ A := by linarith
  have hh := pow_le_pow_right₀ hA (by decide : 2 ≤ 4)
  rw [radii, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul' (sqrt_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold finalCost
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * ceiling * √2)]

theorem Profile.time_integral (h : Profile A M u p a e) :
    (∫⁻ t in physical, sliceNorm u 6 t ^ 2) ≤ ENNReal.ofReal (finalCost * A ^ 4) := by
  rw [six_change]
  refine (setLIntegral_mono' (show MeasurableSet radii from measurableSet_Icc)
    (fun _ hr ↦ h.six_point hr)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
    setLIntegral_const, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  exact (mul_le_mul_right (add_le_add_left (mul_le_mul_right h.dissipation _) _) _).trans
    (absorb_second h.large)

end DoubleExp.Heat

namespace DoubleExp

theorem six_budget : GoodTime.SixBudget := by
  refine ⟨Heat.finalCost, Heat.finalCost_pos, ?_⟩
  intro A u p ha he hb
  have h : Heat.Data A u p := ⟨ha, he, hb⟩
  obtain ⟨M, a, e, hu⟩ := h.comparison
  exact hu.time_integral

theorem epoch_of_pressure (small : LocalSmallness) (pressure : PressureBound (9 / 4)) :
    RegularEpoch := epoch_of_six small pressure six_budget

end DoubleExp
