module

public import DoubleExp.Pressure.Estimate
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial density for the simultaneous good-time selection of Lemma 3.3

Hölder is applied to |u| times |u|². The pressure uses the 9/4 estimate, and
the resulting time majorant only involves the critical bound and the square
of the L⁶ norm. Its integral does not require an initial global energy bound.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.GoodTime

open MeasureTheory Real Set Elliptic Conj
open scoped ENNReal

def size (v : Velocity) (p : Pressure) (s : ℝ) :=
  eLpNorm (fun y ↦ density v p (y, s)) (3 / 2) volume

def SixBudget : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {v : Velocity} {p : Pressure},
  2 ≤ A → ClassicalOn v p (Icc (-2) 0) → CriticalBound v (Icc (-2) 0) A →
    (∫⁻ t in Icc (-2 : ℝ) 0, sliceNorm v 6 t ^ 2) ≤ ENNReal.ofReal (C * A ^ 4)

def DensityBudget : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {v : Velocity} {p : Pressure},
  2 ≤ A → ClassicalOn v p (Icc (-2) 0) → CriticalBound v (Icc (-2) 0) A →
    (∫⁻ t in Icc (-2 : ℝ) 0, size v p t) ≤ ENNReal.ofReal (C * A ^ 5)

variable {u : Space → Space} {p : Space → ℝ} {A C : ℝ}

theorem triple : ENNReal.HolderTriple 3 3 (3 / 2) := by
  constructor
  have hh := zero_lt_one.trans_le half_ge_one
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp [hh.ne'])).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

theorem half_product : (3 / 2 : ℝ≥0∞) * ENNReal.ofReal (3 / 2 : ℝ) = 9 / 4 := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

theorem nine_halves : (3 / 2 : ℝ≥0∞) * 3 = 2 * (9 / 4) := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

theorem cube_norm (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x ↦ ‖u x‖ ^ 3) (3 / 2) volume = eLpNorm u (2 * (9 / 4)) volume ^ 3 := by
  have he := eLpNorm_norm_rpow (p := 3 / 2) u hu (by norm_num : (0 : ℝ) < 3)
  simpa only [ENNReal.ofReal_ofNat, nine_halves, ENNReal.rpow_ofNat, Real.rpow_ofNat] using he

theorem velocity_estimate (hu : AEStronglyMeasurable u volume) :
    eLpNorm u (2 * (9 / 4)) volume ^ 3 ≤ eLpNorm u 3 volume * eLpNorm u 6 volume ^ 2 := by
  have : ENNReal.HolderTriple 3 3 (3 / 2) := triple
  have he := eLpNorm_norm_rpow (p := 3) u hu (by norm_num : (0 : ℝ) < 2)
  norm_num [Real.rpow_ofNat, ENNReal.rpow_ofNat] at he
  have hi : (fun x ↦ ‖u x‖ ^ 3) = (fun x ↦ ‖u x‖) • (fun x ↦ ‖u x‖ ^ 2) := by
    funext x
    change ‖u x‖ ^ 3 = ‖u x‖ * ‖u x‖ ^ 2
    ring
  rw [← cube_norm hu, hi]
  have hm : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ 2) volume := hu.norm.pow 2
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 3) hu.norm hm).trans_eq ?_
  rw [eLpNorm_norm u hu, he]

theorem pressure_estimate (hc : 0 < C) (hp : AEStronglyMeasurable p volume)
    (he : eLpNorm p (9 / 4) volume ≤ ENNReal.ofReal C * eLpNorm u (2 * (9 / 4)) volume ^ 2) :
    eLpNorm (fun x ↦ |p x| ^ (3 / 2 : ℝ)) (3 / 2) volume ≤
      ENNReal.ofReal (C ^ (3 / 2 : ℝ)) * eLpNorm u (2 * (9 / 4)) volume ^ 3 := by
  simp only [← Real.norm_eq_abs]
  rw [eLpNorm_norm_rpow _ hp (by norm_num), half_product]
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hc.le
    (by norm_num), ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num,
    ENNReal.rpow_ofNat]

theorem density_estimate (hc : 0 < C) (hu : AEStronglyMeasurable u volume)
    (hp : AEStronglyMeasurable p volume) (hb : eLpNorm u 3 volume ≤ ENNReal.ofReal A)
    (he : eLpNorm p (9 / 4) volume ≤ ENNReal.ofReal C * eLpNorm u (2 * (9 / 4)) volume ^ 2) :
    eLpNorm (fun x ↦ ‖u x‖ ^ 3 + |p x| ^ (3 / 2 : ℝ)) (3 / 2) volume ≤
      ENNReal.ofReal (Stopping.cost C * A) * eLpNorm u 6 volume ^ 2 := by
  refine (eLpNorm_add_le (f := fun x ↦ ‖u x‖ ^ 3) (g := fun x ↦ |p x| ^ (3 / 2 : ℝ))
    half_ge_one).trans ((add_le_add (cube_norm hu).le (pressure_estimate hc hp he)).trans ?_)
  rw [ENNReal.ofReal_mul (Stopping.cost_pos hc).le, mul_assoc, Stopping.cost,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have h := (velocity_estimate hu).trans (mul_le_mul_left hb _)
  rw [add_mul, one_mul]
  exact add_le_add h (mul_le_mul_right h _)

theorem budget (pressure : PressureBound (9 / 4)) (heat : SixBudget) : DensityBudget := by
  obtain ⟨K, hk, hK⟩ := heat
  obtain ⟨C, hc, hC⟩ := pressure
  have hd := Stopping.cost_pos hc
  refine ⟨Stopping.cost C * K, mul_pos hd hk, ?_⟩
  intro A v p ha h hb
  have hA : 0 < A := by linarith
  have he := hC (-2) 0 v p (by norm_num) h
  obtain ⟨hv, hp, _⟩ := h (-2) 0 (by norm_num) Subset.rfl
  have hu : ∀ᵐ t ∂volume.restrict (Icc (-2 : ℝ) 0), size v p t ≤
      ENNReal.ofReal (Stopping.cost C * A) * sliceNorm v 6 t ^ 2 := by
    filter_upwards [he, ae_restrict_mem measurableSet_Icc] with t ht hs
    exact density_estimate hc (slice_continuous hv.1 hs).aestronglyMeasurable
      (slice_continuous hp.1 hs).aestronglyMeasurable (hb t hs) ht
  refine (lintegral_mono_ae hu).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hK ha h hb) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end DoubleExp.GoodTime
