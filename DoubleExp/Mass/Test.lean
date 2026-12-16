module

public import DoubleExp.Mass.Removal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing each component against the weighted vorticity

The weight and its derivative are controlled by the same integrable envelope.
Velocity and gradient bounds are only invoked on the open slab (0,L).
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Set Real MeasureTheory

variable {L D : ℝ} {v : Velocity} {y : Space}

def test (L : ℝ) (v : Velocity) (k : Fin 3) : ScalarField := weight L * component (curl v) k
def firstMoment (L : ℝ) (v : Velocity) := ∫ y : Space, majorant L y * ‖v (y, 0)‖

theorem component_bound (v : Velocity) (k : Fin 3) (y : Space) :
    |component v k (y, 0)| ≤ ‖v (y, 0)‖ := PiLp.norm_apply_le (v (y, 0)) k

theorem dx_bound (hv : Conj.Smooth times v) (i k : Fin 3) (y : Space) :
    |dx i (component v k) (y, 0)| ≤ gradNorm v (y, 0) := by
  rw [dx_component i k hv (at_zero y)]
  have he := sqrt_le_sqrt (Conj.Cut.dx_sq_le v (y, 0) i)
  rw [sqrt_sq (norm_nonneg _)] at he
  exact (PiLp.norm_apply_le (dx i v (y, 0)) k).trans he

theorem test_smooth (hv : Clear L v) (k : Fin 3) : Conj.Smooth times (test L v k) :=
  (weight_smooth L).mul (smooth_component k hv.curl_smooth)

theorem test_bound (hl : 32 ≤ L) (hv : Clear L v) (k : Fin 3) (y : Space) :
    |test L v k (y, 0)| ≤ majorant L y := by
  rw [test, Pi.mul_apply]
  by_cases hy : y ∈ region L
  · have hq := (component_bound (curl v) k y).trans (hv.bounds hy).2.2.1
    rw [majorant_inside hy, abs_mul, abs_of_nonneg (weight_range hl y).1]
    exact (mul_le_of_le_one_right (weight_range hl y).1 hq).trans (weight_range hl y).2
  · rw [(weight_outside hl hy).1, zero_mul, abs_zero, majorant_outside hy]

theorem test_derivative (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v)
    (i k : Fin 3) (y : Space) : |dx i (test L v k) (y, 0)| ≤ (D + 2) * majorant L y := by
  rw [test, dx_mul i (weight_smooth L) (smooth_component k hv.curl_smooth) (at_zero y)]
  by_cases hy : y ∈ region L
  · have hq := (component_bound (curl v) k y).trans (hv.bounds hy).2.2.1
    have hg := (dx_bound hv.curl_smooth i k y).trans (hv.bounds hy).2.2.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (weight_range hl y).1, majorant_inside hy]
    have h₁ := (mul_le_of_le_one_right (weight_range hl y).1 hg).trans (weight_range hl y).2
    have h₂ := (mul_le_of_le_one_right (abs_nonneg _) hq).trans (weight_derivative hD hl i y)
    linarith only [h₁, h₂]
  · obtain ⟨hz, hd⟩ := weight_outside hl hy
    rw [hz, hd, zero_mul, zero_mul, zero_add, abs_zero, majorant_outside hy, mul_zero]

theorem majorant_product (hl : 32 ≤ L) {f b : Space → ℝ} (hc : Continuous (fun y ↦ f y * b y))
    (hf : ∀ y, |f y| ≤ D * majorant L y) (hb : ∀ y ∈ region L, |b y| ≤ 1) :
    Integrable (fun y ↦ f y * b y) volume := by
  refine integrable_aux (D := D) hl hc ?_
  intro y
  rw [abs_mul]
  by_cases hy : y ∈ region L
  · exact (mul_le_of_le_one_right (abs_nonneg _) (hb y hy)).trans (hf y)
  · have he := hf y
    rw [majorant_outside hy, mul_zero] at he ⊢
    rw [le_antisymm he (abs_nonneg _), zero_mul]

theorem first_integrable (hl : 32 ≤ L) (hv : Clear L v) :
    Integrable (fun y : Space ↦ majorant L y * ‖v (y, 0)‖) volume := by
  have hm := (majorant_integrable hl).aestronglyMeasurable
  have hc := (Conj.slice_continuous hv.smooth final_time).norm.aestronglyMeasurable (μ := volume)
  refine (majorant_integrable hl).mono' (hm.mul hc) (ae_of_all _ fun x ↦ ?_)
  change ‖majorant L x * ‖v (x, 0)‖‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (majorant_nonneg _ _) (norm_nonneg _))]
  by_cases hx : x ∈ region L
  · exact mul_le_of_le_one_right (majorant_nonneg _ _) (hv.bounds hx).1
  · rw [majorant_outside hx, zero_mul]

theorem pair_integrable (hl : 32 ≤ L) (hv : Clear L v) (k j : Fin 3) :
    Integrable (fun y : Space ↦ test L v k (y, 0) * component v j (y, 0)) volume := by
  have hc := (Conj.slice_continuous (test_smooth hv k) final_time).mul
    (Conj.slice_continuous (smooth_component j hv.smooth) final_time)
  exact majorant_product (D := 1) hl hc (fun x ↦ by rw [one_mul]; exact test_bound hl hv k x)
    (fun x hx ↦ (component_bound v j x).trans (hv.bounds hx).1)

theorem pair_dx_integrable (hl : 32 ≤ L) (hv : Clear L v) (k i j : Fin 3) :
    Integrable (fun y : Space ↦ test L v k (y, 0) * dx i (component v j) (y, 0)) volume := by
  have hc := (Conj.slice_continuous (test_smooth hv k) final_time).mul
    (Conj.slice_continuous (times_ok.spatial (smooth_component j hv.smooth) i) final_time)
  exact majorant_product (D := 1) hl hc (fun x ↦ by rw [one_mul]; exact test_bound hl hv k x)
    (fun x hx ↦ (dx_bound hv.smooth i j x).trans (hv.bounds hx).2.1)

theorem dx_pair_integrable (hD : DerivativeControl D) (hl : 32 ≤ L) (hv : Clear L v)
    (k i j : Fin 3) :
    Integrable (fun y : Space ↦ dx i (test L v k) (y, 0) * component v j (y, 0)) volume := by
  have hc := (Conj.slice_continuous (times_ok.spatial (test_smooth hv k) i) final_time).mul
    (Conj.slice_continuous (smooth_component j hv.smooth) final_time)
  exact majorant_product hl hc (test_derivative hD hl hv i k)
    (fun x hx ↦ (component_bound v j x).trans (hv.bounds hx).1)

end DoubleExp.Mass
