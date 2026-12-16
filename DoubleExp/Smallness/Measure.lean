module

public import DoubleExp.Smallness.Top
public import DoubleExp.Scale.Vorticity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact local parabolic change of variables

The reference cylinder may have any radius ρ. The map to physical variables
multiplies volume by r⁵. Its pushforward of the reference measure is therefore
r⁻⁵ times physical volume. The spatial mean uses the spatial Jacobian alone.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Scale
open scoped ENNReal

def Q (ρ : ℝ) := cylinder 0 0 ρ
def times (ρ : ℝ) := Ioo (0 - ρ ^ 2) 0
def centered (p : Pressure) (y : Space) (r : ℝ) : Pressure := fun z ↦ p z - pressureMean p y r z.2

variable {r ρ b : ℝ} {y : Space}

theorem time_preimage (b ρ : ℝ) (hr : 0 < r) :
    clock b r ⁻¹' Ioo (b - (ρ * r) ^ 2) b = times ρ := by
  have hl : b - (ρ * r) ^ 2 = clock b r (0 - ρ ^ 2) := by unfold clock; ring
  have hu : clock b r 0 = b := by simp [clock]
  ext t
  have he := (clock_strict b hr).lt_iff_lt (a := t) (b := 0)
  rw [hu] at he
  rw [mem_preimage, mem_Ioo, hl, (clock_strict b hr).lt_iff_lt, he]
  rfl

theorem preimage (y : Space) (b ρ : ℝ) (hr : 0 < r) :
    Scale.image y b r ⁻¹' cylinder y b (ρ * r) = Q ρ := by
  ext z
  change (z.1 ∈ place y r ⁻¹' ball y (ρ * r) ∧ z.2 ∈ clock b r ⁻¹' Ioo (b - (ρ * r) ^ 2) b) ↔ _
  rw [ball_preimage y ρ hr, time_preimage b ρ hr]
  rfl

theorem maps (y : Space) (b ρ : ℝ) (hr : 0 < r) :
    MapsTo (Scale.image y b r) (Q ρ) (cylinder y b (ρ * r)) :=
  mapsTo_iff_subset_preimage.mpr (preimage y b ρ hr).ge

theorem maps_one (y : Space) (b : ℝ) (hr : 0 < r) :
    MapsTo (Scale.image y b r) (Q 1) (cylinder y b r) := by
  simpa only [one_mul] using maps y b 1 hr

theorem inverse_point (hr : 0 < r) {z : SpaceTime} (hz : z ∈ cylinder y b (ρ * r)) :
    ∃ w ∈ Q ρ, Scale.image y b r w = z := by
  let w : SpaceTime := (r⁻¹ • (z.1 - y), (z.2 - b) / r ^ 2)
  have he : Scale.image y b r w = z := by
    change (y + r • (r⁻¹ • (z.1 - y)), b + r ^ 2 * ((z.2 - b) / r ^ 2)) = z
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel, mul_div_cancel₀ _ (pow_pos hr 2).ne', add_sub_cancel]
  exact ⟨w, by rw [← preimage y b ρ hr, mem_preimage, he]; exact hz, he⟩

theorem time_embedding (b : ℝ) (hr : 0 < r) : MeasurableEmbedding (clock b r) := by
  let a := (isUnit_iff_ne_zero.mpr (pow_pos hr 2).ne').unit
  exact (MeasurableEquiv.addLeft b).measurableEmbedding.comp
    (Homeomorph.smul a).toMeasurableEquiv.measurableEmbedding

theorem embedding (y : Space) (b : ℝ) (hr : 0 < r) : MeasurableEmbedding (Scale.image y b r) :=
  (place_measurable y hr).prodMap (time_embedding b hr)

theorem time_volume (b : ℝ) (hr : 0 < r) :
    Measure.map (clock b r) volume = ENNReal.ofReal ((r ^ 2)⁻¹) • volume := by
  have hm := measurePreserving_add_left (volume : Measure ℝ) b
  have he : clock b r = (fun t ↦ b + t) ∘ (fun t : ℝ ↦ r ^ 2 • t) := rfl
  rw [he, ← Measure.map_map hm.measurable (measurable_const_smul _),
    Measure.map_addHaar_smul volume (pow_pos hr 2).ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr (pow_pos hr 2)), Measure.map_smul, hm.map_eq]
  exact hm.measurable.aemeasurable

theorem volume_image (y : Space) (b : ℝ) (hr : 0 < r) :
    Measure.map (Scale.image y b r) volume = ENNReal.ofReal ((r ^ 5)⁻¹) • volume := by
  change Measure.map (Prod.map (place y r) (clock b r)) (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ (place_measurable y hr).measurable
      (time_embedding b hr).measurable,
    volume_map y hr, time_volume b hr, abs_of_pos (inv_pos.mpr (pow_pos hr 3)),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity),
    ← mul_inv, ← pow_add]
  rfl

theorem volume_Q (y : Space) (b ρ : ℝ) (hr : 0 < r) :
    Measure.map (Scale.image y b r) (volume.restrict (Q ρ)) =
      ENNReal.ofReal ((r ^ 5)⁻¹) • volume.restrict (cylinder y b (ρ * r)) := by
  rw [← preimage y b ρ hr, ← (embedding y b hr).restrict_map, volume_image y b hr,
    Measure.restrict_smul]

theorem slice_integral (y : Space) (ρ : ℝ) (hr : 0 < r) (f : Space → ℝ) :
    (∫ x in ball (0 : Space) ρ, f (place y r x)) =
      (r ^ 3)⁻¹ * ∫ x in ball y (ρ * r), f x := by
  rw [← ball_preimage y ρ hr, ← (place_measurable y hr).integral_map,
    ← (place_measurable y hr).restrict_map, volume_map y hr,
    abs_of_pos (inv_pos.mpr (pow_pos hr 3)), Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem slice_volume (y : Space) (ρ : ℝ) (hr : 0 < r) :
    volume.real (ball (0 : Space) ρ) = (r ^ 3)⁻¹ * volume.real (ball y (ρ * r)) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using slice_integral y ρ hr (fun _ ↦ 1)

theorem mean_eq (p : Pressure) (y : Space) (b ρ t : ℝ) (hr : 0 < r) :
    pressureMean (pressure y b r p) 0 ρ t = r ^ 2 * pressureMean p y (ρ * r) (clock b r t) := by
  change (∫ x in ball (0 : Space) ρ, r ^ 2 * p (place y r x, clock b r t)) /
    volume.real (ball (0 : Space) ρ) = _
  rw [integral_const_mul, slice_integral y ρ hr (fun x ↦ p (x, clock b r t)), slice_volume y ρ hr,
    pressureMean, mul_div_assoc, mul_div_mul_left _ _ (by positivity : (r ^ 3)⁻¹ ≠ 0)]

theorem centered_eq (p : Pressure) (y : Space) (b ρ : ℝ) (hr : 0 < r) :
    centered (pressure y b r p) 0 ρ = scaled y b r (r ^ 2) (centered p y (ρ * r)) := by
  funext z
  rw [centered, mean_eq _ _ _ _ _ hr, pressure, scaled_apply, scaled_apply, centered,
    smul_eq_mul, smul_eq_mul, mul_sub]

end DoubleExp.Smallness
