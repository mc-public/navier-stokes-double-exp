module

public import DoubleExp.Smallness.Remainder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Jointly smooth pressure decomposition on the interior cylinder

The fixed average is taken on the actual pressure. The L^(3/2) estimate for
the remainder uses one auxiliary slice at a time, and Tonelli only on smooth
fields. No time-dependent measurable choice of Riesz representatives is used.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Elliptic Radial
open scoped ENNReal

def regularPart (p : Pressure) (z : SpaceTime) := avg 1 (slice p z.2) z.1
def quadraticPart (p : Pressure) := p - regularPart p
def interiorDomain := region ×ˢ times 1

def QuadraticPressure : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure}, Core u p →
  eLpNorm (quadraticPart p) (3 / 2) (volume.restrict interiorDomain) ≤
    ENNReal.ofReal C * eLpNorm u 3 (volume.restrict (Q 1)) ^ 2

variable {u : Velocity} {p : Pressure} {C : ℝ}

theorem regular_smooth (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ContDiff ℝ (⊤ : ℕ∞) (regularPart p) := by
  let F := fun (z : SpaceTime) (y : Space) ↦ k y * p (z.1 + y, z.2)
  have he : regularPart p = fun z ↦ ∫ y in tsupport k, F z y := by
    funext z
    rw [regularPart, avg_blend zero_lt_one, Heat.blend_support]
    simp only [F, Heat.atScale, slice, smul_eq_mul, inv_one, one_smul]
  have hc : ContDiff ℝ (⊤ : ℕ∞) F.uncurry := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun w : SpaceTime × Space ↦ k w.2 * p (w.1.1 + w.2, w.1.2))
    exact (k_smooth.comp contDiff_snd).mul (hp.comp (by fun_prop))
  have hk : IsCompact (tsupport k) := k_compact
  rw [he]
  exact hc.parametric_integral hk Subset.rfl hk.measure_lt_top.ne

theorem quadratic_smooth (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticPart p) := hp.sub (regular_smooth hp)

theorem quadratic_slices (hy : Young) (hs : SliceSplit) : ∃ C : ℝ, 0 < C ∧
    ∀ {u : Velocity} {p : Pressure}, Core u p → ∀ t ∈ times 1,
      spatialNorm (quadraticPart p) (3 / 2) (3 / 4) t ≤
        ENNReal.ofReal C * spatialNorm u 3 1 t ^ 2 := by
  obtain ⟨L, hl, h⟩ := hs
  refine ⟨2 * L, by positivity, ?_⟩
  intro u p hu t ht
  obtain ⟨f, hf, hf₂, he, hh⟩ := h hu t ht
  have hp : ContDiff ℝ (⊤ : ℕ∞) (slice p t) := hu.pressure.comp (contDiff_id.prodMk contDiff_const)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  exact (small_remainder hy hp hf hf₂ hh).trans (mul_le_mul_right he _)

theorem spatial_power (u : Velocity) (hu : Continuous u) (t : ℝ) :
    (∫⁻ y in B 1, ‖u (y, t)‖ₑ ^ (3 : ℕ)) = spatialNorm u 3 1 t ^ 3 := by
  have hc : Continuous (slice u t) := hu.comp (continuous_id.prodMk continuous_const)
  simpa only [Nat.cast_ofNat, spatialNorm, slice] using Energy.norm_power
    (hc.aestronglyMeasurable (μ := volume.restrict (B 1))) (by decide : 3 ≠ 0)

theorem quadratic_pair (hu : Continuous u) (hp : Continuous p)
    (hs : ∀ t ∈ times 1, spatialNorm p (3 / 2) (3 / 4) t ≤
      ENNReal.ofReal C * spatialNorm u 3 1 t ^ 2) :
    eLpNorm p (3 / 2) (volume.restrict interiorDomain) ≤
      ENNReal.ofReal C * eLpNorm u 3 (volume.restrict (Q 1)) ^ 2 := by
  have he := Energy.norm_power (hu.aestronglyMeasurable (μ := volume.restrict (Q 1)))
    (by decide : 3 ≠ 0)
  rw [Nat.cast_ofNat] at he
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 3 / 2),
    ← Stopping.pressure_power hp.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num,
    ENNReal.rpow_ofNat, ← he]
  have ht := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (ENNReal.ofReal_ne_top (r := C))
  change (∫⁻ z in region ×ˢ times 1, ‖p z‖ₑ ^ (3 / 2 : ℝ) ∂volume.prod volume) ≤
    _ * ∫⁻ z in B 1 ×ˢ times 1, ‖u z‖ₑ ^ (3 : ℕ) ∂volume.prod volume
  rw [setLIntegral_prod_symm _ (hp.aestronglyMeasurable.eNorm.pow_const _),
    setLIntegral_prod_symm _ (hu.aestronglyMeasurable.eNorm.pow_const _),
    ← lintegral_const_mul' _ _ ht]
  apply setLIntegral_mono' (show MeasurableSet (times 1) from measurableSet_Ioo)
  intro t ht'
  have hv : Continuous (slice p t) := hp.comp (continuous_id.prodMk continuous_const)
  have hh := ENNReal.rpow_le_rpow (hs t ht') (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
    show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num, ENNReal.rpow_ofNat] at hh
  rw [spatial_power u hu t]
  have hd := Stopping.pressure_power (hv.aestronglyMeasurable (μ := volume.restrict region))
  exact hd.trans_le hh

theorem quadratic_pressure (hy : Young) (hs : SliceSplit) : QuadraticPressure := by
  obtain ⟨C, hc, h⟩ := quadratic_slices hy hs
  exact ⟨C, hc, fun {_ _} hu ↦ quadratic_pair hu.velocity.continuous
    (quadratic_smooth hu.pressure).continuous (h hu)⟩

end DoubleExp.Smallness
