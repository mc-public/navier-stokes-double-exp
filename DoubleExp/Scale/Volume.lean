module

public import DoubleExp.Count.Norm
public import DoubleExp.Calculus.Parabolic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact spatial volume and almost-everywhere transport under parabolic scaling

The spatial cubic integral is invariant, whereas the spatial L² bounds acquire a
finite factor. The time map preserves null sets in the inverse-image direction.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Scale

open Set Real MeasureTheory
open scoped ENNReal

def clock (T r s : ℝ) := T + r ^ 2 * s
def place (x : Space) (r : ℝ) (y : Space) := x + r • y
def interval (T r a b : ℝ) := Icc (clock T r a) (clock T r b)
def spaceFactor (r : ℝ) := ENNReal.ofReal |(r ^ 3)⁻¹| ^ ((1 / 2 : ℝ≥0∞).toReal)

variable {r T a b : ℝ} {x : Space}

theorem clock_strict (T : ℝ) (hr : 0 < r) : StrictMono (clock T r) :=
  fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h (pow_pos hr 2)) _

theorem clock_maps (T : ℝ) (hr : 0 < r) (a b : ℝ) :
    MapsTo (clock T r) (Icc a b) (interval T r a b) :=
  (clock_strict T hr).monotone.mapsTo_Icc

theorem clock_window (h : 2 * r ^ 2 ≤ T) : MapsTo (clock T r) (Icc (-2) 0) (Icc 0 T) := by
  intro s hs
  unfold clock
  constructor <;> linarith only [h, mul_le_mul_of_nonneg_left hs.1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left hs.2 (sq_nonneg r)]

theorem clock_ae (T : ℝ) (hr : 0 < r) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (interval T r a b), p t) :
    ∀ᵐ s ∂volume.restrict (Icc a b), p (clock T r s) := by
  have hq : QuasiMeasurePreserving (clock T r) volume volume :=
    (measurePreserving_add_left volume T).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume (pow_pos hr 2).ne')
  unfold interval at h
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [hq.ae h] with s hs using fun hm ↦ hs (clock_maps T hr a b hm)

theorem place_measurable (x : Space) (hr : 0 < r) : MeasurableEmbedding (place x r) :=
  (MeasurableEquiv.addLeft x).measurableEmbedding.comp
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).toMeasurableEquiv.measurableEmbedding

theorem volume_map (x : Space) (hr : 0 < r) :
    Measure.map (place x r) volume = ENNReal.ofReal |(r ^ 3)⁻¹| • volume := by
  have he : place x r = (fun y ↦ x + y) ∘ (fun y : Space ↦ r • y) := rfl
  have hm := measurePreserving_add_left (volume : Measure Space) x
  rw [he, ← Measure.map_map hm.measurable (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul, hm.map_eq,
    show Module.finrank ℝ Space = 3 by simp [Space]]
  exact hm.measurable.aemeasurable

theorem place_norm {E : Type} [NormedAddCommGroup E] (x : Space) (hr : 0 < r) (g : Space → E) :
    eLpNorm (g ∘ place x r) 2 volume = spaceFactor r * eLpNorm g 2 volume := by
  rw [← (place_measurable x hr).eLpNorm_map_measure, volume_map x hr,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num), smul_eq_mul]
  rfl

theorem factor_finite (r : ℝ) : spaceFactor r ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top

theorem affine_integral (x : Space) (hr : 0 < r) (D : Set Space) (g : Space → ℝ≥0∞) :
    (∫⁻ y in D, g y) = ENNReal.ofReal (r ^ 3) * ∫⁻ y in place x r ⁻¹' D, g (place x r y) := by
  have ht := (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding g D
  rw [← ht, Restart.dilate_integral volume hr, show Module.finrank ℝ Space = 3 by simp [Space]]
  rfl

theorem cube_change (x : Space) (hr : 0 < r) (D : Set Space) (f : Space → Space) :
    (∫⁻ y in D, Count.cube f y) =
      ∫⁻ y in place x r ⁻¹' D, Count.cube (fun z ↦ r • f (place x r z)) y := by
  rw [affine_integral x hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [Count.cube, Count.cube, norm_smul_of_nonneg hr.le, mul_pow,
    ENNReal.ofReal_mul (pow_pos hr 3).le]

theorem critical_norm (x : Space) (hr : 0 < r) {f : Space → Space} (hf : Continuous f) :
    eLpNorm (fun z ↦ r • f (place x r z)) 3 volume = eLpNorm f 3 volume := by
  have hc : Continuous (fun z ↦ r • f (place x r z)) := by unfold place; fun_prop
  have hh := cube_change x hr univ f
  rw [preimage_univ, Measure.restrict_univ, Count.cube_integral hf.aestronglyMeasurable,
    Count.cube_integral hc.aestronglyMeasurable] at hh
  apply ENNReal.rpow_left_injective (by norm_num : (3 : ℝ) ≠ 0)
  simpa only [ENNReal.rpow_ofNat] using hh.symm

end DoubleExp.Scale
