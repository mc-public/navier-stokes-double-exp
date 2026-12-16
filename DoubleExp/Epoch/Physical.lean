module

public import DoubleExp.Epoch.Closed
public import DoubleExp.Scale.Vorticity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The original stopping clock and the three powers in Lemma 3.3

The time unit is 2h₀ and the normalized cylinder radius is c/A⁵. Thus the
physical radius squared is 2c²/A¹⁵. Both endpoints of the closed inner interval
are returned to physical time before obtaining pointwise estimates.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.GoodTime

open Set Real Conj

def zoom (A : ℝ) := √(2 * h₀ A)
def scale (c A : ℝ) := radius c A * zoom A
def lengthCost (c : ℝ) := c ^ 2 / 8
def cost (c : ℝ) := max (lengthCost c) (max (1 / c) (max (1 / c ^ 2) (1 / c ^ 3)))
def recover (P : Stop) (A c b : ℝ) : Epoch :=
  ⟨Scale.clock (-P.s) (zoom A) (b - radius c A ^ 2 / 16), Scale.clock (-P.s) (zoom A) b⟩

variable {A c b : ℝ} {P : Stop} {u : Velocity} {z : SpaceTime}

theorem gap_pos (ha : 2 ≤ A) : 0 < h₀ A := by
  have : 0 < A := by linarith
  unfold h₀
  positivity

theorem zoom_pos (ha : 2 ≤ A) : 0 < zoom A := sqrt_pos.mpr (mul_pos zero_lt_two (gap_pos ha))

theorem zoom_sq (ha : 2 ≤ A) : zoom A ^ 2 = 2 * h₀ A :=
  sq_sqrt (mul_pos zero_lt_two (gap_pos ha)).le

theorem clock_fits (ha : 2 ≤ A) (hp : P.Valid A u) :
    MapsTo (Scale.clock (-P.s) (zoom A)) interval interval := by
  have hg := gap_pos ha
  have hb : 3 * h₀ A ≤ 1 := by
    have hA : 0 < A := by linarith
    rw [h₀, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ha 5]
  intro t ht
  rw [Scale.clock, zoom_sq ha]
  have hl := mul_le_mul_of_nonneg_left ht.1 (mul_pos zero_lt_two hg).le
  have hu := mul_le_mul_of_nonneg_left ht.2 (mul_pos zero_lt_two hg).le
  constructor <;> linarith only [hp.1, hp.2.1, hp.2.2.1, hb, hl, hu]

theorem scale_sq (ha : 2 ≤ A) (c : ℝ) : scale c A ^ 2 = 2 * c ^ 2 / A ^ 15 := by
  have hA : 0 < A := by linarith
  rw [scale, mul_pow, zoom_sq ha, h₀, radius]
  field_simp

theorem length_eq (ha : 2 ≤ A) (P : Stop) (c b : ℝ) :
    (recover P A c b).length = lengthCost c / A ^ 15 := by
  have h : (recover P A c b).length = scale c A ^ 2 / 16 := by
    simp only [recover, Epoch.length, Scale.clock, scale]
    ring
  rw [h, scale_sq ha, lengthCost]
  ring

theorem placement (ha : 2 ≤ A) (P : Stop) (hl : -1 / 4 ≤ b - radius c A ^ 2)
    (hu : b ≤ -1 / 8) : (recover P A c b).times ⊆ P.offsets A := by
  have hg := gap_pos ha
  apply Icc_subset_Icc
  · change -P.s - h₀ A / 2 ≤ Scale.clock (-P.s) (zoom A) (b - radius c A ^ 2 / 16)
    rw [Scale.clock, zoom_sq ha]
    have he : -1 / 4 ≤ b - radius c A ^ 2 / 16 := by linarith [sq_nonneg (radius c A)]
    linarith only [mul_le_mul_of_nonneg_left he hg.le]
  · change Scale.clock (-P.s) (zoom A) b ≤ -P.s - h₀ A / 4
    rw [Scale.clock, zoom_sq ha]
    linarith only [mul_le_mul_of_nonneg_left hu hg.le]

theorem half_power_sq (ha : 0 < A) : (A ^ (15 / 2 : ℝ)) ^ 2 = A ^ 15 := by
  rw [← rpow_mul_natCast ha.le]
  norm_num

theorem half_power_cube (ha : 0 < A) : (A ^ (15 / 2 : ℝ)) ^ 3 = A ^ (45 / 2 : ℝ) := by
  rw [← rpow_mul_natCast ha.le]
  norm_num

theorem scale_inv (ha : 2 ≤ A) (hc : 0 < c) : 1 / scale c A ≤ (1 / c) * A ^ (15 / 2 : ℝ) := by
  have hA : 0 < A := by linarith
  have hr : 0 < scale c A := mul_pos (div_pos hc (by positivity)) (zoom_pos ha)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, one_pow, scale_sq ha, mul_pow, half_power_sq hA, div_pow, one_pow]
  field_simp
  norm_num

theorem physical_bounds (ha : 2 ≤ A) (hc : 0 < c) (hs : scaledSize u (scale c A) z ≤ 1) :
    ‖u z‖ ≤ cost c * A ^ (15 / 2 : ℝ) ∧ gradNorm u z + ‖curl u z‖ ≤ cost c * A ^ 15 ∧
    gradNorm (curl u) z ≤ cost c * A ^ (45 / 2 : ℝ) := by
  have hA : 0 < A := by linarith
  have hr : 0 < scale c A := mul_pos (div_pos hc (by positivity)) (zoom_pos ha)
  have hl := scale_inv ha hc
  have h₁ : 1 / c ≤ cost c := le_max_of_le_right (le_max_left _ _)
  have h₂ : 1 / c ^ 2 ≤ cost c := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : 1 / c ^ 3 ≤ cost c := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h₄ := mul_nonneg hr.le (norm_nonneg (u z))
  have h₅ := mul_nonneg (sq_nonneg (scale c A)) (add_nonneg (gradNorm_nonneg u z)
    (norm_nonneg (curl u z)))
  have h₆ := mul_nonneg (pow_pos hr 3).le (gradNorm_nonneg (curl u) z)
  unfold scaledSize at hs
  refine ⟨le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))), ?_, ?_⟩
  · rw [le_div_iff₀ hr, mul_comm]; linarith only [h₅, h₆, hs]
  · have hh := pow_le_pow_left₀ (by positivity) hl 2
    rw [div_pow, one_pow, mul_pow, div_pow, one_pow, half_power_sq hA] at hh
    refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    rw [le_div_iff₀ (by positivity), mul_comm]; linarith only [h₄, h₆, hs]
  · have hh := pow_le_pow_left₀ (by positivity) hl 3
    rw [div_pow, one_pow, mul_pow, div_pow, one_pow, half_power_cube hA] at hh
    refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))
    rw [le_div_iff₀ (by positivity), mul_comm]; linarith only [h₄, h₅, hs]

end DoubleExp.GoodTime
