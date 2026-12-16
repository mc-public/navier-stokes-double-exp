module

public import DoubleExp.Smallness.Dilation
public import Mathlib.Analysis.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The precise Young inequalities used by the local argument

The external library is imported only in the joint project. Its input here
is the usual scalar convolution inequality, on Space and SpaceTime with their
actual volume measures. No regularity criterion for a fluid is an input.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set MeasureTheory Metric
open scoped ENNReal

def YoungOn (X : Type) [NormedAddCommGroup X] [MeasureSpace X] : Prop :=
  ∀ {f g : X → ℝ} {p q r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r → p⁻¹ + r⁻¹ = 1 + q⁻¹ →
    AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
    eLpNorm (fun x ↦ ∫ y, f y * g (x - y)) q volume ≤ eLpNorm f p volume * eLpNorm g r volume

def Young := YoungOn Space ∧ YoungOn SpaceTime

def Gain (p q : ℝ≥0∞) : Prop := ∀ {f g : ScalarField}, AEStronglyMeasurable f volume →
  AEStronglyMeasurable g volume → eLpNorm (fun z ↦ ∫ w, f w * g (z - w)) q volume ≤
    eLpNorm f (6 / 5) volume * eLpNorm g p volume

theorem Young.first (h : Young) {f g : ScalarField} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun z ↦ ∫ w, f w * g (z - w)) (3 / 2) volume ≤
      eLpNorm f 1 volume * eLpNorm g (3 / 2) volume :=
  h.2 le_rfl q_ge_one (by rw [inv_one]) hf hg

theorem Young.vorticity (h : Young) : Gain 2 3 ∧ Gain 3 6 ∧ Gain 6 ⊤ := by
  have hp : (1 : ℝ≥0∞) ≤ 6 / 5 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have hn : (6 / 5 : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have ht : (⊤ : ℝ≥0∞) ≠ 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro f g hf hg
    refine h.2 hp (by norm_num) ?_ hf hg
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

namespace Radial

def avg (a : ℝ) (f : Space → ℝ) (x : Space) := ∫ y, density x a y * f y
def kernel (a : ℝ) (y : Space) := a ^ 3 * k (a • (-y))

theorem avg_convolution (a : ℝ) (f : Space → ℝ) :
    avg a f = (fun x ↦ ∫ y, kernel a y * f (x - y)) := by
  funext x
  have he := integral_sub_left_eq_self (fun y ↦ density x a y * f y) volume x
  have h (y : Space) : x - y - x = -y := by abel
  simpa only [avg, kernel, density, zoom, h] using he.symm

theorem kernel_continuous (a : ℝ) : Continuous (kernel a) :=
  continuous_const.mul (probability.continuous.comp (by fun_prop))

theorem kernel_mass {a : ℝ} (ha : 0 < a) : eLpNorm (kernel a) 1 volume = 1 := by
  have hi := Scale.place_measurable 0 ha
  have he := hi.integral_map (μ := volume) k
  rw [Scale.volume_map 0 ha, abs_of_pos (by positivity), integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), probability.mass, smul_eq_mul, mul_one] at he
  have hf : (∫ y : Space, k (a • y)) = (a ^ 3)⁻¹ := by
    simpa only [Scale.place, zero_add] using he.symm
  have hn : (∫ y, kernel a y) = 1 := by
    unfold kernel
    rw [integral_const_mul, integral_neg_eq_self (fun y : Space ↦ k (a • y)), hf,
      mul_inv_cancel₀ (by positivity)]
  have hi' : Integrable (kernel a) volume := by
    by_contra he'
    rw [integral_undef he'] at hn
    exact zero_ne_one hn
  have hp (y : Space) : 0 ≤ kernel a y := mul_nonneg (pow_pos ha 3).le (probability.nonneg _)
  rw [eLpNorm_one_eq_lintegral_eNorm hi'.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal (hp _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hp), hn, ENNReal.ofReal_one]

theorem contraction (h : Young) {a : ℝ} (ha : 0 < a) {f : Space → ℝ} (hf : Measurable f) :
    eLpNorm (avg a f) (3 / 2) volume ≤ eLpNorm f (3 / 2) volume := by
  rw [avg_convolution]
  refine (h.1 (p := 1) le_rfl q_ge_one (by rw [inv_one])
    (kernel_continuous a).aestronglyMeasurable hf.aestronglyMeasurable).trans_eq ?_
  rw [kernel_mass ha, one_mul]

end Radial
end DoubleExp.Smallness
