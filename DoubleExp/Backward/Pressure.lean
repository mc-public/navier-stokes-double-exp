module

public import DoubleExp.Pressure.NearFar
public import DoubleExp.Backward.Cubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pressure and full density on unit spatial slices of the backward test

All near/far estimates are used pointwise in time on the original pressure.
Only the resulting measurable field is integrated in time. The constant is uniform
both in the solution and in the normalized parameter B.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Backward

open MeasureTheory Set Real Metric Conj Elliptic
open scoped ENNReal

def localNorm (u : Velocity) (B t : ℝ) := eLpNorm (fun x ↦ u (x, t)) 3
  (volume.restrict (halfBall B))
def unitDensity (u : Velocity) (p : Pressure) (s : ℝ) :=
  ∫⁻ x in ball (0 : Space) 1, Stopping.amount u p (x, s)

variable {B C L t : ℝ} {v : Velocity} {p : Pressure}

theorem half_large (hb : 2 ≤ B) : 2 ≤ D B / 2 := by
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb 5
  unfold D
  linarith

theorem far_ratio (hb : 2 ≤ B) : B / (D B / 2) ≤ 2 * (1 / B) := by
  have hp : 0 < B := by linarith
  have he : 1 ≤ B ^ 3 := one_le_pow₀ (by linarith)
  unfold D
  field_simp
  exact he

theorem far_max (hb : 2 ≤ B) (hc : 0 < C) (hl : 0 < L) (X : ℝ≥0∞) :
    ENNReal.ofReal C * X ^ 2 + ENNReal.ofReal (L * (B / (D B / 2)) ^ 2) ≤
      ENNReal.ofReal (C + 4 * L) * (max X (ENNReal.ofReal (1 / B))) ^ 2 := by
  have hp : 0 < B := by linarith
  have hd : 0 < D B := pow_pos hp 5
  rw [ENNReal.ofReal_add hc.le (by positivity), add_mul]
  refine add_le_add (mul_le_mul_right (ENNReal.pow_le_pow_left (le_max_left _ _)) _) ?_
  refine le_trans ?_ (mul_le_mul_right (ENNReal.pow_le_pow_left (le_max_right _ _)) _)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := pow_le_pow_left₀ (by positivity) (far_ratio hb) 2
  linarith only [mul_le_mul_of_nonneg_left he hl.le]

theorem pressure_three (hc : 0 < C) {X Y Z : ℝ≥0∞}
    (he : Z ≤ ENNReal.ofReal C * max X Y ^ 2) :
    Z ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (C ^ (3 / 2 : ℝ)) * (X ^ 3 + Y ^ 3) := by
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hc.le
    (by norm_num), ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num,
    ENNReal.rpow_ofNat]
  apply mul_le_mul_right
  rcases le_total X Y with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem Trial.cubic_eq (h : Trial B v p) (ht : t ∈ times) : cubic v B t = localNorm v B t ^ 3 := by
  have hm := (slice_continuous h.smooth ht).aestronglyMeasurable
    (μ := volume.restrict (halfBall B))
  simp only [cubic, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [Nat.cast_ofNat, localNorm] using Energy.norm_power hm (by decide : 3 ≠ 0)

theorem on_unit (localize : NearFar) : ∃ C : ℝ, 0 < C ∧
    ∀ {B t : ℝ} {v : Velocity} {p : Pressure}, Trial B v p → t ∈ times →
      (∫⁻ y in ball (0 : Space) 1, ‖p (y, t)‖ₑ ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal C * (cubic v B t + ENNReal.ofReal (1 / B ^ 3)) := by
  obtain ⟨C, L, hc, hl, he⟩ := localize
  refine ⟨(C + 4 * L) ^ (3 / 2 : ℝ), by positivity, ?_⟩
  intro B t v p h ht
  have hB := h.pos
  have hab : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨hu, hp, hns⟩ := h.solution _ _ hab Subset.rfl
  have hw := poisson times_ok h.smooth h.pressure_smooth hns ht
  have hv := four_mem (Spatial.value_mem hab hu ht) (Spatial.six_mem hab hu ht)
  have hi := he (half_large h.large) hB (Spatial.value_mem hab hp ht) hw hv (h.critical _ ht)
  have hm := (slice_continuous hp.1 ht).aestronglyMeasurable
    (μ := volume.restrict (ball (0 : Space) 1))
  rw [Stopping.pressure_power hm, h.cubic_eq ht, show 1 / B ^ 3 = (1 / B) ^ 3 by ring,
    ENNReal.ofReal_pow (by positivity)]
  exact pressure_three (by positivity) (hi.trans (far_max h.large hc hl _))

theorem unit_density (localize : NearFar) : ∃ C : ℝ, 0 < C ∧
    ∀ {B t : ℝ} {v : Velocity} {p : Pressure}, Trial B v p → t ∈ times →
      unitDensity v p t ≤ ENNReal.ofReal C * (cubic v B t + ENNReal.ofReal (1 / B ^ 3)) := by
  obtain ⟨C, hc, he⟩ := on_unit localize
  refine ⟨1 + C, by positivity, ?_⟩
  intro B t v p h ht
  have hi : ball (0 : Space) 1 ⊆ halfBall B :=
    ball_subset_ball (le_trans (by norm_num) (half_large h.large))
  have hm := (slice_continuous h.smooth ht).aestronglyMeasurable
    (μ := volume.restrict (ball (0 : Space) 1))
  have hs : (∫⁻ y in ball (0 : Space) 1, ‖v (y, t)‖ₑ ^ (3 : ℕ)) ≤ cubic v B t := by
    simp only [cubic, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact lintegral_mono_set hi
  simp only [unitDensity, Stopping.amount_split]
  rw [lintegral_add_left' (hm.eNorm.pow_const (3 : ℕ)), ENNReal.ofReal_add zero_le_one hc.le,
    ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add (hs.trans le_self_add) (he h ht)

end DoubleExp.Backward
