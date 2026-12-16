module

public import DoubleExp.Slab.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real and extended integrals for the growing weight

The first step gives a bound on a nonnegative space-time integral. Here we prove the
integrability needed to use that bound in the signed energy inequality. In particular
the real slice at the selected time is not defined by a fallback value for divergence.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set MeasureTheory Real Conj Conj.Cut
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a B S K s C : ℝ} {v : SpaceTime → E}

def datum (B : ℝ) (v : SpaceTime → E) (y : Space) := exp (B * y 0) * ‖v (y, 0)‖ ^ 2

def endpoint (v : SpaceTime → E) (a B S s : ℝ) : ℝ :=
  multiplier s * total (Mode.first.density (span S) (grow B S) (field a B v)) s

theorem core_measurable (a B : ℝ) : MeasurableSet (core a B) := Restart.slab_measurable _ _

theorem Step.initial_data (h : Step a B S K v) :
    IntegrableOn (datum B v) (core a B) volume ∧ (∫ y in core a B, datum B v y) ≤ 1 := by
  have he : (∫⁻ y in core a B, ENNReal.ofReal (datum B v y)) ≤ 1 :=
    (lintegral_mono_set h.params.core_sub).trans h.input.2.2.2
  have hn : 0 ≤ᵐ[volume.restrict (core a B)] datum B v := ae_of_all _ fun _ ↦
    mul_nonneg (exp_pos _).le (sq_nonneg _)
  have ht : (0 : ℝ) ∈ span S := left_mem_Icc.mpr (selected_pos h.latter).le
  have hv : ContinuousOn (fun y ↦ v (y, 0)) (core a B) := h.smooth.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hy ↦ ⟨hy, ht⟩)
  have hx : Continuous (fun y : Space ↦ y 0) := (Gauss.proj 0).continuous
  have hc : ContinuousOn (datum B v) (core a B) :=
    (Real.continuous_exp.comp ((continuous_const (y := B)).mul hx)).continuousOn.mul (hv.norm.pow 2)
  have hm := hc.aestronglyMeasurable (μ := volume) (core_measurable _ _)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top he).trans_eq ENNReal.toReal_one

theorem Step.mass_continuous (h : Step a B S K v) :
    ContinuousOn (mass v) (core a B ×ˢ span S) := by
  have hx : Continuous (fun p : SpaceTime ↦ p.1 0) := (Gauss.proj 0).continuous.comp continuous_fst
  have hw : Continuous (fun p : SpaceTime ↦ moment (p.1 0)) :=
    Real.continuous_exp.comp ((continuous_const (y := 2 * κ)).mul (hx.pow 2))
  exact hw.continuousOn.mul
    (energy_smooth (span_ok h.latter) (isOpen_slab _ _) h.smooth).continuousOn

theorem Step.slice_lt_top (h : Step a B S K v) (hs : s ∈ span S) : slice v a B s < ⊤ := by
  have hsec (x : ℝ) (hx : x ∈ Ioo a (right B)) :=
    h.input.2.2.1 s (span_sub h.latter hs) x
      (show x ∈ Ioo (a / 2) (2 * B) from h.params.core_sub (show join x 0 ∈ core a B from hx))
  have hm := slab_mass_le (span_ok h.latter) hs h.smooth hsec
  have hf : (∫⁻ y in core a B, ENNReal.ofReal (energy v (y, s))) < ⊤ :=
    hm.trans_lt (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top).lt_top
  have hb : ENNReal.ofReal (moment (right B)) *
      (∫⁻ y in core a B, ENNReal.ofReal (energy v (y, s))) < ⊤ :=
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne).lt_top
  refine lt_of_le_of_lt ?_ hb
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (core_measurable a B)
  intro y hy
  rw [density, ENNReal.ofReal_mul (exp_pos _).le]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.params.a_pos.trans hy.1).le hy.2.le 2) (mul_nonneg zero_le_two κ_pos.le))

theorem Step.mass_slice (h : Step a B S K v) (hs : s ∈ span S) :
    IntegrableOn (fun y ↦ mass v (y, s)) (core a B) volume ∧
      (∫ y in core a B, mass v (y, s)) = (slice v a B s).toReal := by
  have hc : ContinuousOn (fun y ↦ mass v (y, s)) (core a B) :=
    h.mass_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy ↦ ⟨hy, hs⟩)
  have hm := hc.aestronglyMeasurable (μ := volume) (core_measurable _ _)
  have hn : 0 ≤ᵐ[volume.restrict (core a B)] (fun y ↦ mass v (y, s)) :=
    ae_of_all _ fun _ ↦ mass_nonneg _ _
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (h.slice_lt_top hs)⟩,
    integral_eq_lintegral_of_nonneg_ae hn hm⟩

theorem Step.slice_ae (h : Step a B S K v) :
    AEMeasurable (slice v a B) (volume.restrict (span S)) := by
  have hc : ContinuousOn (fun p : ℝ × Space ↦ mass v (p.2, p.1)) (span S ×ˢ core a B) :=
    h.mass_continuous.comp continuous_swap.continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hm := (hc.aemeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Space))
    (MeasurableSet.prod measurableSet_Icc (core_measurable a B))).ennreal_ofReal
  rw [← Measure.prod_restrict] at hm
  exact hm.lintegral_prod_right'

theorem Step.mass_time (h : Step a B S K v) (hc : 0 < C) (hx : X₀ v a B ≤ ENNReal.ofReal C) :
    IntegrableOn (fun s ↦ (slice v a B s).toReal) (span S) volume ∧
      (∫ s in span S, (slice v a B s).toReal) ≤ C := by
  have hs : span S ⊆ Icc 0 δ := Icc_subset_Icc le_rfl h.latter.2
  have ht := (lintegral_mono_set hs).trans hx
  refine ⟨integrable_toReal_of_lintegral_ne_top h.slice_ae
    (ht.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  have he : ∀ᵐ t ∂volume.restrict (span S), slice v a B t < ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h.slice_lt_top ht
  rw [integral_toReal h.slice_ae he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hc.le)

theorem Step.face_integral (h : Step a B S K v) (hs : s ∈ span S) :
    IntegrableOn (fun y ↦ face a B S v (y, s)) (core a B) volume ∧
      endpoint v a B S s = ∫ y in core a B, face a B S v (y, s) := by
  have hi := (density_limit .first (span_ok h.latter) (grow_quadratic B S) h.admissible hs).1
  refine ⟨(hi.const_mul (multiplier s)).integrableOn, ?_⟩
  unfold endpoint total face
  dsimp only
  rw [integral_const_mul]
  congr 1
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    h.density_zero (show (y, s) ∈ strip (span S) from ⟨mem_univ _, hs⟩) hy

theorem Step.initial_bound (h : Step a B S K v) : -endpoint v a B S 0 ≤ startCost := by
  obtain ⟨hi, he⟩ := h.face_integral (left_mem_Icc.mpr (selected_pos h.latter).le)
  obtain ⟨hd, ht⟩ := h.initial_data
  rw [he, ← integral_neg]
  refine (setIntegral_mono_on hi.neg (hd.const_mul startCost) (core_measurable a B)
    (fun _ hy ↦ h.initial_point hy)).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right startCost_pos.le ht

theorem Step.final_bound (h : Step a B S K v) :
    endpoint v a B S S ≤ endCost K * (slice v a B S).toReal := by
  have hs : S ∈ span S := right_mem_Icc.mpr (selected_pos h.latter).le
  obtain ⟨hi, he⟩ := h.face_integral hs
  obtain ⟨hd, ht⟩ := h.mass_slice hs
  rw [he, ← ht, ← integral_const_mul]
  exact setIntegral_mono_on hi (hd.const_mul _) (core_measurable _ _) fun _ hy ↦ h.final_point hy

end DoubleExp.Slab
