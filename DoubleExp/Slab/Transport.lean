module

public import DoubleExp.Slab.Rescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact Jacobians and comparison of the longitudinal average with Lemma 4.2

The nonnegative integral convention is retained without any global integrability
assumption. The trace at zero has only the spatial factor, while the average also
has the time factor and the normalization by the width scale.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open MeasureTheory Set Real
open scoped ENNReal

variable {a B z t ρ θ : ℝ}

theorem affine_integral (z : ℝ) (hρ : 0 < ρ) (D : Set Space) (f : Space → ℝ≥0∞) :
    (∫⁻ x in D, f x) = ENNReal.ofReal (ρ ^ 3) *
      ∫⁻ y in (affine z ρ) ⁻¹' D, f (affine z ρ y) := by
  have ht := (measurePreserving_add_left volume (center z)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft (center z)).measurableEmbedding f D
  rw [← ht, Restart.dilate_integral volume hρ, show Module.finrank ℝ Space = 3 by simp [Space]]
  rfl

theorem tube_preimage (z : ℝ) (ht : t ∈ short) :
    affine z (√t) ⁻¹' tube z t = Geometry.axial.region 1 := by
  ext y
  change z - √t < affine z (√t) y 0 ∧ affine z (√t) y 0 < z + √t ↔ |y 0| < 1
  rw [affine_first, abs_lt]
  have hp := sqrt_pos.mpr ht.1
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨(mul_lt_mul_iff_right₀ hp).mp (by linarith),
      (mul_lt_mul_iff_right₀ hp).mp (by linarith)⟩
  · rintro ⟨hl, hu⟩
    constructor <;> linarith [mul_lt_mul_of_pos_left hl hp, mul_lt_mul_of_pos_left hu hp]

theorem window_preimage (ht : t ∈ short) :
    (fun θ ↦ t * θ) ⁻¹' window t = Icc (1 : ℝ) 2 := by
  ext θ
  change t ≤ t * θ ∧ t * θ ≤ 2 * t ↔ 1 ≤ θ ∧ θ ≤ 2
  rw [← mul_le_mul_iff_right₀ ht.1 (b := 1) (c := θ),
    ← mul_le_mul_iff_right₀ ht.1 (b := θ) (c := 2), mul_one, mul_comm 2 t]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : SpaceTime → E}

def average (v : SpaceTime → E) (z t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (√t)⁻¹ * ∫⁻ s in window t, ∫⁻ y in tube z t, ENNReal.ofReal (energy v (y, s))

theorem average_trivial (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) : average v z t ≤ ENNReal.ofReal (256 * t) := by
  have hsub := h.tube_sub hz ht
  have hs (s) (hθ : s ∈ window t) :
      (∫⁻ y in tube z t, ENNReal.ofReal (energy v (y, s))) ≤ 128 * ENNReal.ofReal (2 * √t) := by
    have hw := window_sub ht hθ
    have he : ContDiffOn ℝ (⊤ : ℕ∞) v (tube z t ×ˢ unitTime) :=
      hv.1.mono fun _ hp ↦ ⟨hsub hp.1, hp.2⟩
    have hsec (x) (hx : x ∈ Ioo (z - √t) (z + √t)) :=
      hv.2.2.1 s hw x (show x ∈ Ioo (a / 2) (2 * B) from hsub (show join x 0 ∈ tube z t from hx))
    have hi := Conj.Cut.slab_mass_le time_ok hw he hsec
    rw [show z + √t - (z - √t) = 2 * √t by ring] at hi
    exact hi
  have hp := sqrt_pos.mpr ht.1
  unfold average
  refine (mul_le_mul_right (setLIntegral_mono' (show MeasurableSet (window t) from
    measurableSet_Icc) hs) _).trans_eq ?_
  rw [setLIntegral_const, window, Real.volume_Icc, show 2 * t - t = t by ring]
  have h128 : (128 : ℝ≥0∞) = ENNReal.ofReal 128 := by norm_num
  rw [h128, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem average_scaled (v : SpaceTime → E) (z : ℝ) (ht : t ∈ short) :
    average v z t = ENNReal.ofReal (t ^ 2) *
      ∫⁻ θ in Icc (1 : ℝ) 2, ∫⁻ y in Geometry.axial.region 1,
        ENNReal.ofReal (energy v (chart z t (y, θ))) := by
  have hp := sqrt_pos.mpr ht.1
  have he (θ : ℝ) : (∫⁻ x in tube z t, ENNReal.ofReal (energy v (x, t * θ))) =
      ENNReal.ofReal (√t ^ 3) * ∫⁻ y in Geometry.axial.region 1,
        ENNReal.ofReal (energy v (chart z t (y, θ))) := by
    rw [affine_integral z hp, tube_preimage z ht]
    rfl
  rw [average, Restart.dilate_line ht.1, window_preimage ht]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr hp).le, ← ENNReal.ofReal_mul (by have := ht.1; positivity)]
  have hc : (√t)⁻¹ * t * √t ^ 3 = t ^ 2 := by
    rw [pow_succ, sq_sqrt ht.1.le]
    field_simp
  rw [hc]

theorem unit_gauss (hθ : θ ∈ Icc (1 : ℝ) 2) {y : Space} (hy : y ∈ Geometry.axial.region 1) :
    1 ≤ exp (1 / 4) * Geometry.axial.gauss θ y := by
  change 1 ≤ exp (1 / 4) * exp (-(|y 0| ^ 2) / (4 * θ))
  have hx : |y 0| < 1 := hy
  have hθ' : 0 < θ := by linarith [hθ.1]
  rw [← exp_add, one_le_exp_iff, neg_div, ← sub_eq_add_neg, sub_nonneg,
    div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx.le 2, hθ.1]

theorem average_gaussian (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) : average v z t ≤ ENNReal.ofReal (exp (1 / 4) * t) *
      gaussianBulk .axial (R * z) (rescale v z t) := by
  have ht' := ht.1
  have hsub : Geometry.axial.region 1 ⊆ Geometry.axial.region (R * z / 2) :=
    fun _ hy ↦ lt_trans hy (by linarith [h.radius_ge hz] : 1 < R * z / 2)
  rw [average_scaled v z ht, gaussianBulk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro θ hθ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' (Gauss.region_open _ _).measurableSet
  intro y hy
  have hp : (y, θ) ∈ box z :=
    ⟨lt_trans hy (by linarith [h.radius_ge hz] : 1 < R * z), Gauss.window_subset hθ⟩
  have hw := (scaled_energy h hz ht hv hp).1
  have hg := unit_gauss hθ hy
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = t * (t * energy v (chart z t (y, θ))) := by ring
    _ ≤ t * energy (rescale v z t) (y, θ) := mul_le_mul_of_nonneg_left hw ht'.le
    _ ≤ _ := by
      have hn := mul_nonneg ht'.le (Conj.Cut.energy_nonneg (rescale v z t) (y, θ))
      linarith only [mul_le_mul_of_nonneg_right hg hn]

theorem trace_gaussian (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) : gaussianTrace .axial (R * z) 1 (rescale v z t) ≤
      ENNReal.ofReal (√t ^ 3)⁻¹ * ENNReal.ofReal (exp (-(9 / 10 * B * z))) := by
  have hp := sqrt_pos.mpr ht.1
  have hi := hv.2.2.2
  rw [affine_integral z hp] at hi
  have hu := remove_factor (pow_pos hp 3) hi
  rw [mul_one] at hu
  have hsub : Geometry.axial.region (R * z) ⊆ affine z (√t) ⁻¹' domain a B :=
    fun _ hy ↦ (h.affine_domain hz ht hy).1
  rw [mul_comm (ENNReal.ofReal (√t ^ 3)⁻¹), gaussianTrace]
  refine le_trans ?_ (mul_le_mul_right hu _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' (Gauss.region_open _ _).measurableSet
  intro y hy
  have hx := (h.affine_domain hz ht hy).2
  have he : 0 ≤ -(9 / 10 * B * z) + B * affine z (√t) y 0 := by
    linarith only [mul_le_mul_of_nonneg_left hx h.B_pos.le]
  have hg := (Gauss.gauss_le .axial zero_lt_one y).trans (one_le_exp_iff.mpr he)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add]
  apply ENNReal.ofReal_le_ofReal
  change Geometry.axial.gauss 1 y * ‖v (affine z (√t) y, t * 0)‖ ^ 2 ≤ _
  rw [mul_zero]
  exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)

end DoubleExp.Slab
