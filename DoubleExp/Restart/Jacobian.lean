module

public import DoubleExp.Restart.Scaling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact nonnegative change of variables used in (5.11)

Each dilation is a measurable equivalence. Only the passage from a spatial integral to
iterated integrals needs regularity of the integrand. The set of integration may be unbounded.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Module
open scoped ENNReal

theorem dilate_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (s : Set E) (f : E → ℝ≥0∞) :
    (∫⁻ x in s, f x ∂μ) = ENNReal.ofReal (ρ ^ finrank ℝ E) *
      ∫⁻ y in (fun x : E ↦ ρ • x) ⁻¹' s, f (ρ • y) ∂μ := by
  have he : MeasurableEmbedding (fun x : E ↦ ρ • x) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hρ.ne').unit).toMeasurableEquiv.measurableEmbedding
  have hd := pow_pos hρ (finrank ℝ E)
  rw [← he.lintegral_map, ← he.restrict_map, Measure.map_addHaar_smul μ hρ.ne',
    abs_of_pos (inv_pos.mpr hd), ENNReal.ofReal_inv_of_pos hd, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top, one_mul]

theorem dilate_line {ρ : ℝ} (hρ : 0 < ρ) (s : Set ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in s, f x) = ENNReal.ofReal ρ *
      ∫⁻ X in (fun x : ℝ ↦ ρ * x) ⁻¹' s, f (ρ * X) := by
  simpa only [finrank_self, pow_one, smul_eq_mul] using dilate_integral volume hρ s f

theorem dilate_transverse {ρ : ℝ} (hρ : 0 < ρ) (f : Transverse → ℝ≥0∞) :
    (∫⁻ ξ, f ξ) = ENNReal.ofReal (ρ ^ 2) * ∫⁻ Ξ, f (ρ • Ξ) := by
  simpa only [Transverse, finrank_euclideanSpace_fin, preimage_univ, Measure.restrict_univ]
    using dilate_integral volume hρ univ f

/-- Time translation first, then dilation. The factor ρ² is not cancelled by the field. -/
theorem window_integral {P : Stop} {t ρ : ℝ} (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t)
    (f : ℝ → ℝ≥0∞) : (∫⁻ s in window P t, f s) = ENNReal.ofReal (ρ ^ 2) *
      ∫⁻ θ in Icc 0 (δ / 4), f (forwardTime t ρ θ) := by
  have h := (measurePreserving_add_left volume t).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft t).measurableEmbedding f (window P t)
  have hs : (fun x : ℝ ↦ ρ ^ 2 * x) ⁻¹' ((fun r ↦ t + r) ⁻¹' window P t) =
      Icc 0 (δ / 4) := Set.ext fun _ ↦ (time_output hρ he).symm
  rw [← h, dilate_line (pow_pos hρ 2), hs]
  rfl

theorem slab_measurable (a b : ℝ) : MeasurableSet (slab a b) :=
  measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.measurable

/-- Tonelli on the slab. No behavior outside the slab or at the two faces is needed. -/
theorem slab_split {a b : ℝ} {f : Space → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (slab a b))) :
    (∫⁻ y in slab a b, f y) = ∫⁻ X in Ioo a b, ∫⁻ Ξ : Transverse, f (join X Ξ) := by
  have hm := (aemeasurable_indicator_iff (slab_measurable a b)).mpr hf
  have hj := hm.comp_quasiMeasurePreserving join_preserving.quasiMeasurePreserving
  rw [← lintegral_indicator (slab_measurable a b), ← join_preserving.lintegral_comp' hm,
    ← lintegral_indicator measurableSet_Ioo]
  refine (lintegral_prod _ hj).trans (lintegral_congr fun X ↦ ?_)
  change (∫⁻ Ξ : Transverse, (slab a b).indicator f (join X Ξ)) =
    (Ioo a b).indicator (fun x ↦ ∫⁻ Ξ : Transverse, f (join x Ξ)) X
  by_cases hx : X ∈ Ioo a b
  · rw [indicator_of_mem hx]
    exact lintegral_congr fun Ξ ↦ indicator_of_mem (show join X Ξ ∈ slab a b from hx) f
  · rw [indicator_of_notMem hx]
    have hzero (Ξ : Transverse) : (slab a b).indicator f (join X Ξ) = 0 :=
      indicator_of_notMem (show join X Ξ ∉ slab a b from hx) f
    simp only [hzero, lintegral_zero]

/-- Separate the longitudinal and transverse Jacobians in the order of `weightedSlice`.
The identity is valid for arbitrary nonnegative integrands, including infinite integrals. -/
theorem dilate_slices {ρ : ℝ} (hρ : 0 < ρ) (s : Set ℝ) (f : ℝ → Transverse → ℝ≥0∞) :
    (∫⁻ z in s, ∫⁻ ξ, f z ξ) =
      ∫⁻ X in (fun x : ℝ ↦ ρ * x) ⁻¹' s, ∫⁻ Ξ : Transverse,
        ENNReal.ofReal (ρ ^ 3) * f (ρ * X) (ρ • Ξ) := by
  rw [dilate_line hρ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro X
  rw [dilate_transverse hρ (f (ρ * X)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul hρ.le, show ρ * ρ ^ 2 = ρ ^ 3 by ring]

end DoubleExp.Restart
