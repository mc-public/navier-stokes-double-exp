module

public import DoubleExp.Mass.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Remove the longitudinal exponential and retain a real weighted curl integral -/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open MeasureTheory Set Real
open scoped ENNReal

variable {A L D : ℝ} {v u : Velocity} {P : Stop} {p : Pressure}

def penalty (A : ℝ) := slabWidth A ^ 2 / (4 * h₀ A)
def curlDensity (L : ℝ) (v : Velocity) (y : Space) := weight L (y, 0) * ‖curl v (y, 0)‖ ^ 2
def curlMass (L : ℝ) (v : Velocity) : ℝ := ∫ y, curlDensity L v y

theorem mu_integral (hl : 32 ≤ L) :
    IntegrableOn (fun y ↦ mu (y, 0)) (region L) volume ∧ (∫ y in region L, mu (y, 0)) ≤ 8 * L := by
  have hc := Conj.slice_continuous mu_smooth final_time
  have hi := Conj.Cut.slab_integral_le (l := 0) (r := L) (M := 8) hc.continuousOn
    (fun x _ ↦ by simp_rw [mu_join]; exact Restart.transverse_mass)
  have he : (8 : ℝ≥0∞) * ENNReal.ofReal (L - 0) = ENNReal.ofReal (8 * L) := by
    rw [sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
  rw [he] at hi
  have hn : 0 ≤ᵐ[volume.restrict (region L)] (fun y ↦ mu (y, 0)) :=
    ae_of_all _ fun _ ↦ (mu_pos _).le
  refine ⟨⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (hi.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hc.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

theorem majorant_integrable (hl : 32 ≤ L) : Integrable (majorant L) volume :=
  (mu_integral hl).1.integrable_indicator (region_measurable L)

theorem majorant_outside {y : Space} (hy : y ∉ region L) : majorant L y = 0 :=
  indicator_of_notMem hy _

theorem majorant_inside {y : Space} (hy : y ∈ region L) : majorant L y = mu (y, 0) :=
  indicator_of_mem hy _

theorem majorant_nonneg (L : ℝ) (y : Space) : 0 ≤ majorant L y := by
  by_cases hy : y ∈ region L
  · rw [majorant_inside hy]; exact (mu_pos _).le
  · rw [majorant_outside hy]

theorem integrable_aux (hl : 32 ≤ L) {f : Space → ℝ} (hc : Continuous f)
    (hb : ∀ y, |f y| ≤ D * majorant L y) : Integrable f volume :=
  ((majorant_integrable hl).const_mul D).mono' hc.aestronglyMeasurable (ae_of_all _ hb)

theorem curl_nonneg (hl : 32 ≤ L) (v : Velocity) (y : Space) : 0 ≤ curlDensity L v y :=
  mul_nonneg (weight_range hl y).1 (sq_nonneg _)

theorem curl_continuous (hv : Clear L v) : Continuous (curlDensity L v) :=
  (Conj.slice_continuous (weight_smooth L) final_time).mul
    ((Conj.slice_continuous hv.curl_smooth final_time).norm.pow 2)

theorem curl_integrable (hl : 32 ≤ L) (hv : Clear L v) : Integrable (curlDensity L v) volume := by
  apply integrable_aux (D := 1) hl (curl_continuous hv)
  intro y
  rw [abs_of_nonneg (curl_nonneg hl _ _), one_mul, curlDensity]
  by_cases hy : y ∈ region L
  · rw [majorant_inside hy]
    exact (mul_le_of_le_one_right (weight_range hl y).1
      (pow_le_one₀ (norm_nonneg _) (hv.bounds hy).2.2.1)).trans (weight_range hl y).2
  · rw [majorant_outside hy, (weight_outside hl hy).1, zero_mul]

theorem rate_penalty (hA : 2 ≤ A) (hP : P.Valid A u) {x : ℝ}
    (hx : x ∈ Ioo 10 (slabWidth A / 2)) : slabWidth A / (2 * P.S) * x ≤ penalty A := by
  have ha : 0 < A := by linarith
  have hh : 0 < h₀ A := by unfold h₀; positivity
  have hs : h₀ A ≤ P.S := by linarith [hP.1, hP.2.1]
  have hL : 0 ≤ slabWidth A := by linarith [width_ge hA]
  have he := div_le_div_of_nonneg_left hL (mul_pos zero_lt_two hh)
    (mul_le_mul_of_nonneg_left hs zero_le_two)
  refine (mul_le_mul he hx.2.le (by linarith [hx.1]) (by positivity)).trans_eq ?_
  unfold penalty
  ring

theorem terminal_le (hA : 2 ≤ A) (hP : P.Valid A u) (hv : Clear (slabWidth A) (shifted P u)) :
    terminalMass P u A ≤ ENNReal.ofReal (exp (penalty A)) *
      ∫⁻ y, ENNReal.ofReal (curlDensity (slabWidth A) (shifted P u) y) := by
  let L := slabWidth A
  let f := fun y ↦ ENNReal.ofReal (curlDensity L (shifted P u) y)
  have hm : AEMeasurable f (volume.restrict (slab 10 (L / 2))) :=
    (curl_continuous hv).measurable.aemeasurable.ennreal_ofReal
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral (slab 10 (L / 2)) f) _)
  rw [Restart.slab_split hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  have hw : weight L (join x ξ, 0) = transverseWeight ξ := by
    change ψ L (join x ξ) * mu (join x ξ, 0) = _
    rw [psi_inner (width_ge hA) (show join x ξ ∈ slab 10 (L / 2) from hx), one_mul, mu_join]
  change ENNReal.ofReal (exp (L / (2 * P.S) * x) * transverseWeight ξ *
    ‖P.omega u 0 x ξ‖ ^ 2) ≤ ENNReal.ofReal (exp (penalty A)) * f (join x ξ)
  unfold f curlDensity
  rw [hw, Clear.omega_eq, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (rate_penalty hA hP hx)) (exp_pos _).le) (sq_nonneg _))

theorem remove_exponential (hA : 2 ≤ A) (data : OneScale A u p) (hP : P.Valid A u)
    (ht : 1 < terminalMass P u A) :
    exp (-penalty A) < curlMass (slabWidth A) (shifted P u) := by
  have hv := shifted_clear data hP
  have hl := width_ge hA
  have he := ht.trans_le (terminal_le hA hP hv)
  have hi := curl_integrable hl hv
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (curl_nonneg hl _)),
    ← ENNReal.ofReal_mul (exp_pos _).le] at he
  by_contra! h
  apply not_le_of_gt he
  have hu := mul_le_mul_of_nonneg_left h (exp_pos (penalty A)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at hu
  exact (ENNReal.ofReal_le_ofReal hu).trans_eq ENNReal.ofReal_one

end DoubleExp.Mass
