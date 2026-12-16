module

public import DoubleExp.Mass.Parts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover a cubic lower bound from the weighted velocity moment

We use the elementary inequality T μ |v| ≤ μ + T³ |v|³, splitting at T |v| = 1.
Choosing T from the desired curl bound gives the same L⁻² loss as Hölder. Finiteness
of the cubic integral is needed only in the case in which we argue by contradiction.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Set MeasureTheory Real
open scoped ENNReal

def cubic (L : ℝ) (v : Velocity) := ∫⁻ y in region L, ENNReal.ofReal (‖v (y, 0)‖ ^ 3)
def scale (A D : ℝ) := 16 * factor D * slabWidth A * exp (penalty A)

variable {A L D T : ℝ} {v : Velocity}

theorem factor_pos (hD : DerivativeControl D) : 0 < factor D := by
  have := hD.1
  unfold factor
  positivity

theorem scale_pos (hA : 2 ≤ A) (hD : DerivativeControl D) : 0 < scale A D := by
  have hd := factor_pos hD
  have hl : 0 < slabWidth A := by linarith [width_ge hA]
  unfold scale
  positivity

theorem young {m x : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hx : 0 ≤ x) (ht : 0 ≤ T) :
    T * (m * x) ≤ m + T ^ 3 * x ^ 3 := by
  rw [mul_left_comm, ← mul_pow]
  by_cases h : T * x ≤ 1
  · exact (mul_le_of_le_one_right hm h).trans (le_add_of_nonneg_right (by positivity))
  · have he : 1 ≤ T * x := (lt_of_not_ge h).le
    exact ((mul_le_of_le_one_left (mul_nonneg ht hx) hu).trans
      (le_self_pow₀ he (by decide : (3 : ℕ) ≠ 0))).trans (le_add_of_nonneg_left hm)

theorem cubic_integral (hv : Clear L v) (hi : cubic L v ≠ ⊤) :
    IntegrableOn (fun y ↦ ‖v (y, 0)‖ ^ 3) (region L) volume ∧
      (∫ y in region L, ‖v (y, 0)‖ ^ 3) = (cubic L v).toReal := by
  have hc := (Conj.slice_continuous hv.smooth final_time).norm.pow 3
  have hm := hc.aestronglyMeasurable (μ := volume.restrict (region L))
  have hn : 0 ≤ᵐ[volume.restrict (region L)] (fun y ↦ ‖v (y, 0)‖ ^ 3) :=
    ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr hi.lt_top⟩,
    integral_eq_lintegral_of_nonneg_ae hn hm⟩

theorem moment_bound (hl : 32 ≤ L) (hv : Clear L v) (hi : cubic L v ≠ ⊤) (ht : 0 < T) :
    T * firstMoment L v ≤ 8 * L + T ^ 3 * (cubic L v).toReal := by
  have h₁ := first_integrable hl hv
  obtain ⟨h₂, hmass⟩ := mu_integral hl
  obtain ⟨h₃, he⟩ := cubic_integral hv hi
  have hzero (x : Space) (hx : x ∉ region L) : majorant L x * ‖v (x, 0)‖ = 0 := by
    rw [majorant_outside hx, zero_mul]
  have hcomp (x : Space) (hx : x ∈ region L) :
      T * (majorant L x * ‖v (x, 0)‖) ≤ mu (x, 0) + T ^ 3 * ‖v (x, 0)‖ ^ 3 := by
    rw [majorant_inside hx]
    exact young (mu_pos _).le (mu_le _) (norm_nonneg _) ht.le
  rw [firstMoment, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_const_mul]
  have hc := h₃.const_mul (T ^ 3)
  refine (setIntegral_mono_on (h₁.integrableOn.const_mul T) (h₂.add hc)
    (region_measurable L) hcomp).trans ?_
  change (∫ x in region L, mu (x, 0) + T ^ 3 * ‖v (x, 0)‖ ^ 3) ≤ _
  rw [integral_add h₂ hc, integral_const_mul, he]
  exact add_le_add_left hmass _

theorem raw_bound (hA : 2 ≤ A) (hD : DerivativeControl D) (hv : Clear (slabWidth A) v)
    (he : exp (-penalty A) < curlMass (slabWidth A) v) (hi : cubic (slabWidth A) v ≠ ⊤) :
    8 * slabWidth A < scale A D ^ 3 * (cubic (slabWidth A) v).toReal := by
  have hl := width_ge hA
  have h₀ := he.trans_le (curl_bound hD hl hv)
  have h₁ : 0 < 16 * slabWidth A * exp (penalty A) := by
    have : 0 < slabWidth A := by linarith
    positivity
  have h₂ := mul_lt_mul_of_pos_left h₀ h₁
  rw [mul_assoc (16 * slabWidth A), ← exp_add, add_neg_cancel, exp_zero, mul_one] at h₂
  have h₃ := moment_bound hl hv hi (scale_pos hA hD)
  unfold scale at h₃ ⊢
  linarith only [h₂, h₃]

end DoubleExp.Mass
