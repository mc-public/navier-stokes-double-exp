module

public import DoubleExp.Slab.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time integration with the growing weight

Paying for both layers with the moment X₀ makes the spatial integrand nonnegative.
Only after this step do we restrict to the final spatial subslab and the early times.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set Real MeasureTheory Conj Conj.Cut
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a B S K C s : ℝ} {v : SpaceTime → E}

def budget (v : SpaceTime → E) (a B S K s : ℝ) : ℝ :=
  total (bulk B S (field a B v)) s + charge a B K * (slice v a B s).toReal

def output (v : SpaceTime → E) (a B s : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in target a B, ENNReal.ofReal (exp (right B * y 0 / 16) * energy v (y, s))

theorem Step.paid_integral (h : Step a B S K v) (hs : s ∈ span S) :
    IntegrableOn (fun y ↦ paid a B S K v (y, s)) (core a B) volume ∧
      budget v a B S K s = ∫ y in core a B, paid a B S K v (y, s) := by
  have hi : Integrable (fun y ↦ bulk B S (field a B v) (y, s)) volume :=
    (bulk_slice_limit .first (span_ok h.latter) isCompact_Icc (grow_quadratic B S)
      h.admissible (grow_time S) hs).1
  obtain ⟨hm, he⟩ := h.mass_slice hs
  have hc := hm.const_mul (charge a B K)
  refine ⟨hi.integrableOn.add hc, ?_⟩
  have hb : (∫ y in core a B, bulk B S (field a B v) (y, s)) =
      total (bulk B S (field a B v)) s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      h.bulk_zero (show (y, s) ∈ strip (span S) from ⟨mem_univ _, hs⟩) hy
  unfold budget paid
  rw [integral_add hi.integrableOn hc, integral_const_mul, hb, he]

theorem Step.paid_ae (h : Step a B S K v) (hs : s ∈ span S) :
    0 ≤ᵐ[volume.restrict (core a B)] (fun y ↦ paid a B S K v (y, s)) := by
  filter_upwards [ae_restrict_mem (core_measurable a B)] with y hy
  exact h.paid_nonneg (p := (y, s)) ⟨hy, hs⟩

theorem Step.budget_nonneg (h : Step a B S K v) (hs : s ∈ span S) :
    0 ≤ budget v a B S K s := by
  rw [(h.paid_integral hs).2]
  exact integral_nonneg_of_ae (h.paid_ae hs)

theorem Step.output_slice (h : Step a B S K v) (hs : s ∈ early) :
    output v a B s ≤ ENNReal.ofReal (exp (-(2 * (a * right B))) * budget v a B S K s) := by
  have ht := early_sub h.latter hs
  obtain ⟨hi, he⟩ := h.paid_integral ht
  have hu : target a B ⊆ core a B := (target_sub h.params).trans (middle_sub h.params)
  rw [he, ENNReal.ofReal_mul (exp_pos _).le, ofReal_integral_eq_lintegral_ofReal hi (h.paid_ae ht),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hu)
  apply setLIntegral_mono' (Restart.slab_measurable _ _)
  intro y hy
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hd := h.target_bound (show (y, s) ∈ target a B ×ˢ early from ⟨hy, hs⟩)
  have hm := mul_le_mul_of_nonneg_left hd (exp_pos (-(2 * (a * right B)))).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hm
  exact hm

theorem Step.budget_time (h : Step a B S K v) (hc : 0 < C) (hx : X₀ v a B ≤ ENNReal.ofReal C) :
    IntegrableOn (budget v a B S K) (span S) volume ∧
    (∫ s in span S, budget v a B S K s) ≤
      endCost K * (slice v a B S).toReal + startCost + charge a B K * C := by
  have hp := selected_pos h.latter
  have hi : IntegrableOn (total (bulk B S (field a B v))) (span S) volume :=
    (bulk_limit .first hp (grow_quadratic B S) h.admissible (grow_time S)).1
  have ht : (∫ s in span S, total (bulk B S (field a B v)) s) ≤
      endpoint v a B S S - endpoint v a B S 0 :=
    integrated .first hp (grow_quadratic B S) h.admissible (grow_time S)
  obtain ⟨hm, he⟩ := h.mass_time hc hx
  have hj := hm.const_mul (charge a B K)
  refine ⟨hi.add hj, ?_⟩
  unfold budget
  rw [integral_add hi hj, integral_const_mul]
  rw [sub_eq_add_neg] at ht
  exact add_le_add (ht.trans (add_le_add h.final_bound h.initial_bound))
    (mul_le_mul_of_nonneg_left he (charge_nonneg _ _ _))

theorem Step.integrate (h : Step a B S K v) (hc : 0 < C) (hx : X₀ v a B ≤ ENNReal.ofReal C) :
    (∫⁻ s in early, output v a B s) ≤ ENNReal.ofReal (exp (-(2 * (a * right B))) *
      (endCost K * (slice v a B S).toReal + startCost + charge a B K * C)) := by
  obtain ⟨hi, ht⟩ := h.budget_time hc hx
  let u := exp (-(2 * (a * right B)))
  have hu : 0 < u := exp_pos _
  have hn : 0 ≤ᵐ[volume.restrict (span S)] (fun s ↦ u * budget v a B S K s) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (span S) from measurableSet_Icc)] with s hs
    exact mul_nonneg hu.le (h.budget_nonneg hs)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht hu.le))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul u) hn]
  refine le_trans ?_ (lintegral_mono_set (early_sub h.latter))
  exact setLIntegral_mono' measurableSet_Icc (fun _ hs ↦ h.output_slice hs)

end DoubleExp.Slab
