module

public import DoubleExp.Heat.Products
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two interior costs are independent of the qualitative energy bound M

The signed error is paired at exponents 2 and 2. For the transfer term, the
factor 2r from the clock cancels the apparent singularity in the L⁶ estimate.
-/

public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Real Energy Conj
open scoped ENNReal

variable {A M r R : ℝ} {u a e : Velocity} {p : Pressure}

theorem Profile.error_estimate (h : Profile A M u p a e) (hr : r ∈ radii) (R : ℝ) :
    |total (test R * pairingError (remainder u a) e) r| ≤ 2 := by
  have hm := h.positive
  have he (y : Space) : |(test R * pairingError (remainder u a) e) (y, r)| ≤
      1 * (‖remainder u a (y, r)‖ * ‖e (y, r)‖) := by
    rw [one_mul, Pi.mul_apply, abs_mul, abs_of_nonneg (test_range R (y, r)).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (test_range R _).2).trans (error_point _ _ _)
  refine (total_product (P := 2) (Q := 2) zero_le_one (by positivity : 0 ≤ 2 * M)
    (by positivity : 0 ≤ 1 / M) (slice_continuous h.rest hr) (slice_continuous h.error hr)
    (h.rest_two hr) (h.tiny r) he).trans_eq ?_
  field_simp

theorem square_product {U a : Space → Space} (hU : Continuous U) (ha : Continuous a) :
    (∫⁻ x, ENNReal.ofReal (‖‖U x‖ • a x‖ ^ 2)) ≤
      eLpNorm U 3 volume ^ 2 * eLpNorm a 6 volume ^ 2 := by
  have : ENNReal.HolderTriple 3 6 2 := holder_three_six
  let g := fun x ↦ ‖U x‖ • a x
  have hm : Continuous g := hU.norm.smul ha
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2)
    hU.norm.aestronglyMeasurable (ha.aestronglyMeasurable (μ := volume))
  rw [eLpNorm_norm U hU.aestronglyMeasurable] at hh
  have he := Energy.norm_power (hm.aestronglyMeasurable (μ := volume)) (by decide : 2 ≠ 0)
  rw [Nat.cast_ofNat] at he
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← mul_pow]
  exact he.trans_le (ENNReal.pow_le_pow_left hh)

theorem Profile.bulk_norm (h : Profile A M u p a e) (hr : r ∈ radii) (hR : 0 < R) :
    ENNReal.ofReal (total (bulk (test R) (run u) a (remainder u a)) r) ≤
      ENNReal.ofReal 9 * (ENNReal.ofReal A ^ 2 * sliceNorm a 6 r ^ 2) := by
  have hu : sliceNorm (run u) 3 r ≤ ENNReal.ofReal A := h.critical _ (clock_maps hr)
  have he := (square_product (slice_continuous h.velocity hr) (slice_continuous h.regular hr)).trans
    (mul_le_mul_left (ENNReal.pow_le_pow_left hu) _)
  refine (total_upper (h.test_bulk (test_valid hR _)) hr).trans
    (le_trans ?_ (mul_le_mul_right he _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
  exact ENNReal.ofReal_le_ofReal (bulk_point _ _ h.rest (z := (y, r)) ⟨mem_univ _, hr⟩ R)

theorem Profile.bulk_estimate (h : Profile A M u p a e) (hr : r ∈ radii) (hR : 0 < R) :
    2 * r * total (bulk (test R) (run u) a (remainder u a)) r ≤ 18 * ceiling * A ^ 4 := by
  have hc := zero_lt_one.trans_le ceiling_ge
  have ha := h.pos
  have hr' := hr.1
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 18 * ceiling * A ^ 4),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
  refine (mul_le_mul_right (h.bulk_norm hr hR) _).trans ?_
  rw [mul_left_comm _ (ENNReal.ofReal 9), mul_left_comm _ (ENNReal.ofReal A ^ 2)]
  refine (mul_le_mul_right (mul_le_mul_right (h.six r hr) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end DoubleExp.Heat
