module

public import DoubleExp.Slab.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized fields for the growing estimate

The derivative at S on [0,S] is obtained by restriction from [0,1]. Neither a
condition at S nor regularity outside the original spatial slab is assumed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set MeasureTheory Real Conj Conj.Cut
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a B S K : ℝ} {p : SpaceTime} {v : SpaceTime → E}

def field (a B : ℝ) (v : SpaceTime → E) := localize (cutoff a B) v
def weighted (a B S : ℝ) (v : SpaceTime → E) := conjugate (grow B S) (field a B v)

structure Step (a B S K : ℝ) (v : SpaceTime → E) : Prop where
  params : Params a B
  input : SlabInput a B v
  latter : S ∈ Slab.latter
  cutoff : Localization (core a B) (Slab.cutoff a B) K

theorem Step.smooth (h : Step a B S K v) :
    ContDiffOn ℝ (⊤ : ℕ∞) v (core a B ×ˢ span S) :=
  h.input.1.mono fun _ hp ↦ ⟨h.params.core_sub hp.1, span_sub h.latter hp.2⟩

theorem Step.field_smooth (h : Step a B S K v) : Smooth (span S) (field a B v) :=
  h.cutoff.smooth_field (isOpen_slab _ _) h.smooth

theorem Step.heat (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S) :
    ‖backwardHeat (span S) v p‖ ≤ 10 * (‖v p‖ + √(gradSq v p)) := by
  have hx : p ∈ domain a B ×ˢ unitTime := ⟨h.params.core_sub hp.1, span_sub h.latter hp.2⟩
  have hd : dt (span S) v p = dt unitTime v p :=
    ((has_dt time_ok.unique h.input.1 hx).mono (span_sub h.latter)).derivWithin
      ((span_ok h.latter).unique _ hp.2)
  rw [backwardHeat, hd]
  exact h.input.2.1 _ hx

theorem Step.admissible (h : Step a B S K v) :
    Admissible (span S) (grow B S) (field a B v) := by
  refine axial_admissible (span_ok h.latter) isCompact_Icc (grow_quadratic B S) (grow_axial B S)
    h.cutoff h.smooth (fun _ hp ↦ h.heat hp) (M := 128) (by norm_num) ?_
  intro s hs x hx
  have hy : join x 0 ∈ core a B := hx
  exact h.input.2.2.1 s (span_sub h.latter hs) x (h.params.core_sub hy)

theorem Step.field_energy (h : Step a B S K v) (hp : p ∈ core a B ×ˢ span S) :
    envelope (span S) (field a B v) p ≤ cost K 10 * energy v p :=
  local_envelope h.cutoff (span_ok h.latter) (isOpen_slab _ _) h.smooth hp (h.heat hp)

theorem Step.inner (h : Step a B S K v) (hp : p ∈ middle a B ×ˢ span S) :
    energy (field a B v) p = energy v p ∧
    backwardHeat (span S) (field a B v) p = backwardHeat (span S) v p := by
  obtain ⟨hv, hd, ht⟩ := localize_same (z := p) v (cutoff_inner h.params hp.1)
  exact ⟨by simp only [field, energy, gradSq, hv, hd], ht _⟩

theorem Step.weighted_zero (h : Step a B S K v) (hs : p ∈ strip (span S))
    (hx : p.1 ∉ core a B) : weighted a B S v p = 0 ∧ gradSq (weighted a B S v) p = 0 ∧
    ∀ i, dx i (weighted a B S v) p = 0 := by
  obtain ⟨hv, hd, _⟩ := local_zero (z := p) v (h.cutoff.outside _ hx)
  have he (i : Fin 3) : dx i (weighted a B S v) p = 0 := by
    rw [weighted, dx_conjugate (grow_quadratic B S).smooth h.field_smooth hs i]
    simp only [field, hv, hd, smul_zero, add_zero]
  exact ⟨by simp [weighted, conjugate, field, hv], by simp [gradSq, he], he⟩

theorem Step.bulk_zero (h : Step a B S K v) (hs : p ∈ strip (span S))
    (hx : p.1 ∉ core a B) : bulk B S (field a B v) p = 0 := by
  obtain ⟨hv, hg, hd⟩ := h.weighted_zero hs hx
  have ht : backwardHeat (span S) (field a B v) p = 0 :=
    (local_zero (z := p) v (h.cutoff.outside _ hx)).2.2 _
  rw [bulk_eq B h.latter _ hs]
  unfold weighted at hv hg hd
  simp [hv, hg, hd, ht]

theorem Step.density_zero (h : Step a B S K v) (hs : p ∈ strip (span S))
    (hx : p.1 ∉ core a B) : Mode.first.density (span S) (grow B S) (field a B v) p = 0 := by
  obtain ⟨hv, hg, _⟩ := h.weighted_zero hs hx
  unfold weighted at hv hg
  simp [Mode.density, hv, hg]

theorem Step.weight_sq (h : Step a B S K v) (p : SpaceTime) :
    ‖weighted a B S v p‖ ^ 2 ≤ exp (grow B S p) * ‖v p‖ ^ 2 := by
  change ‖weight (grow B S) p • (Slab.cutoff a B p.1 • v p)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, norm_smul_of_nonneg (cutoff_range h.params p.1).1,
    Real.norm_eq_abs, sq_abs, Conj.weight_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (cutoff_range h.params p.1).1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (cutoff_range h.params p.1).2) 2) (exp_pos _).le

end DoubleExp.Slab
