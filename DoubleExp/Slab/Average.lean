module

public import DoubleExp.Slab.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Longitudinal Gaussian estimate with the full initial trace cost

The power t⁻¹ᐟ² in the initial term is retained. The absolute constant is selected
before the solution, the slab, the center, the scale and the number of components.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open MeasureTheory Set Real
open scoped ENNReal

def tailRate (z : ℝ) : ℝ := -((R * z) ^ 2) / 800
def traceRate (B z : ℝ) : ℝ := (R * z) ^ 2 - 9 / 10 * B * z
def major (C B z t : ℝ) : ℝ :=
  C * exp (tailRate z) + C * (√t)⁻¹ * exp (traceRate B z)

def AverageEstimate (C : ℝ) : Prop :=
  ∀ {a B z t : ℝ} {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)},
    Params a B → z ∈ centers a B → t ∈ short → SlabInput a B v →
    average v z t ≤ ENNReal.ofReal (major C B z t)

variable {a B C z t : ℝ}

theorem trace_factor (C B z : ℝ) (ht : t ∈ short) :
    exp (1 / 4) * t * (C * exp ((R * z) ^ 2) * ((√t ^ 3)⁻¹ * exp (-(9 / 10 * B * z)))) =
      exp (1 / 4) * C * (√t)⁻¹ * exp (traceRate B z) := by
  have hp := sqrt_pos.mpr ht.1
  have h₀ := ht.1
  rw [traceRate, sub_eq_add_neg, exp_add, show √t ^ 3 = t * √t by
    rw [pow_succ, sq_sqrt h₀.le]]
  field_simp

theorem gaussian_cost (hC : 0 < C) (B z : ℝ) (ht : t ∈ short) :
    ENNReal.ofReal (exp (1 / 4) * t) *
      (ENNReal.ofReal (C * (128 / t) * exp (tailRate z)) +
        ENNReal.ofReal (C * exp ((R * z) ^ 2)) *
          (ENNReal.ofReal (√t ^ 3)⁻¹ * ENNReal.ofReal (exp (-(9 / 10 * B * z))))) ≤
    ENNReal.ofReal (major (128 * exp (1 / 4) * C) B z t) := by
  have h₀ := ht.1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (√t ^ 3)⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * exp ((R * z) ^ 2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add, trace_factor C B z ht, major]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · have hm : 0 ≤ exp (1 / 4) * C * (√t)⁻¹ * exp (traceRate B z) := by positivity
    linarith only [hm]

theorem average_estimate : ∃ C : ℝ, 0 < C ∧ AverageEstimate C := by
  obtain ⟨C, hc, hgauss⟩ := decaying_gaussian
  refine ⟨128 * exp (1 / 4) * C, by positivity, ?_⟩
  intro a B z t n v h hz ht hv
  have hscaled := gaussian_input h hz ht hv
  have hh := hgauss .axial (R * z) 1 (√(128 / t)) n (rescale v z t)
    (h.radius_ge hz) zero_lt_one le_rfl hscaled
  rw [sq_sqrt (div_nonneg (by norm_num) ht.1.le), div_one, log_exp, mul_one] at hh
  refine (average_gaussian h hz ht hv).trans ?_
  refine le_trans ?_ (gaussian_cost hc B z ht)
  exact mul_le_mul_right (hh.trans (add_le_add_right
    (mul_le_mul_right (trace_gaussian h hz ht hv) _) _)) _

theorem average_real {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)}
    (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short) (hv : SlabInput a B v)
    (hc : 0 < C) (ha : AverageEstimate C) :
    (average v z t).toReal ≤ 256 * t ∧ (average v z t).toReal ≤ major C B z t := by
  have h₀ := ht.1
  have hm : 0 ≤ major C B z t := by unfold major; positivity
  exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top (average_trivial h hz ht hv)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha h hz ht hv)).trans_eq
      (ENNReal.toReal_ofReal hm)⟩

end DoubleExp.Slab
