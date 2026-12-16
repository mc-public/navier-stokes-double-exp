module

public import DoubleExp.Heat.Smoothing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrability of Gaussian translates and the two free heat estimates

The probability measure is independent of time. Translation by √s times its
variable is the usual Gaussian averaging at time s. We check actual Bochner
integrability at every center under the critical hypothesis.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Real
open scoped ENNReal

variable {w : Space → ℝ} {s r A : ℝ} {f : Space → Space}

def free (f : Space → Space) (s : ℝ) := average gaussian f (√s)

theorem translate_mem (hw : Probability w) (hb : ∀ y, w y ≤ ceiling)
    (hf : Continuous f) (h₃ : MemLp f 3 volume) (x : Space) (hr : 0 < r) :
    MemLp (f ∘ atScale (x, r)) 3 (law w) := by
  have hc := hf.comp (scale_continuous (x, r))
  have hm := hc.aestronglyMeasurable (μ := law w)
  have hi : Measurable (fun y ↦ ‖(f ∘ atScale (x, r)) y‖ₑ ^ (3 : ℕ)) :=
    (continuous_eNorm.comp hc).measurable.pow_const _
  have he := Energy.norm_power hm (by decide : 3 ≠ 0)
  rw [Nat.cast_ofNat, law, lintegral_withDensity_eq_lintegral_mul _
    hw.continuous.measurable.ennreal_ofReal hi] at he
  have ha : (∫⁻ y, ‖f (atScale (x, r) y)‖ₑ ^ (3 : ℕ)) < ⊤ := by
    by_contra! hn
    have hh := affine_cube hf x hr
    rw [top_le_iff.mp hn, ENNReal.mul_top (by positivity)] at hh
    exact ENNReal.pow_ne_top h₃.eLpNorm_ne_top hh.symm
  have ht := (ENNReal.mul_ne_top (a := ENNReal.ofReal ceiling) ENNReal.ofReal_ne_top ha.ne).lt_top
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ht
  have hu : eLpNorm (f ∘ atScale (x, r)) 3 (law w) ^ 3 < ⊤ :=
    he.symm.trans_lt ((lintegral_mono fun y ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hb y)) _).trans_lt ht)
  apply lt_top_iff_ne_top.mpr
  intro h
  rw [h, ENNReal.top_pow (by decide)] at hu
  exact lt_irrefl _ hu

theorem integrable_average (hw : Probability w) (hb : ∀ y, w y ≤ ceiling)
    (hf : Continuous f) (h₃ : MemLp f 3 volume) (x : Space) (hr : 0 < r) :
    Integrable (fun y ↦ w y • f (x + r • y)) volume := by
  have : IsProbabilityMeasure (law w) := hw.law_prob
  have hi := (translate_mem hw hb hf h₃ x hr).integrable (by norm_num)
  rw [law, integrable_withDensity_iff_integrable_smul' hw.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (hw.nonneg _), Function.comp_apply, atScale] using hi

theorem free_initial (f : Space → Space) : free f 0 = f := by
  rw [free, sqrt_zero]
  exact funext (initial gaussian_prob f)

theorem free_three (hf : Continuous f) (s : ℝ) :
    eLpNorm (free f s) 3 volume ≤ eLpNorm f 3 volume :=
  three gaussian_prob hf _

theorem quarter_square (hs : 0 < s) : √s * (s ^ (-(1 / 4 : ℝ))) ^ 2 = 1 := by
  rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
  norm_num

theorem free_six (hf : Continuous f) (ha : 0 ≤ A) (h₃ : eLpNorm f 3 volume ≤ ENNReal.ofReal A)
    (hs : 0 < s) :
    eLpNorm (free f s) 6 volume ≤ ENNReal.ofReal (√ceiling * A * s ^ (-(1 / 4 : ℝ))) := by
  have hc := zero_lt_one.trans_le ceiling_ge
  apply nat_power_le (by decide : 2 ≠ 0)
  have hr := sqrt_pos.mpr hs
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (√s) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  refine (gaussian_six hf hr).trans ((mul_le_mul_right (ENNReal.pow_le_pow_left h₃) _).trans_eq ?_)
  rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hr.le, mul_pow, mul_pow, sq_sqrt hc.le, mul_left_comm, quarter_square hs,
    mul_one]

end DoubleExp.Heat
