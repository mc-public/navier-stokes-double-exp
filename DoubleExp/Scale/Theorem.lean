module

public import DoubleExp.Scale.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Theorem 1.1 from the frozen single-scale mass statement

Every application of Proposition 1.3 is to an actual rescaling about (x,T). All the
resulting integrals are at the original time T and use the same longitudinal origin.
-/

public section
noncomputable section
namespace DoubleExp

open MeasureTheory Set Real
open scoped ENNReal

namespace Scale

variable {A T r : ℝ} {p : Pressure} {u : Velocity}

theorem slice_continuous (ht : 0 < T) (hs : ClassicalOn u p (Icc 0 T)) {t : ℝ}
    (ht' : t ∈ Icc 0 T) : Continuous (fun x ↦ u (x, t)) := by
  have hu := (hs _ _ ht Subset.rfl).1.1
  exact hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    fun _ ↦ ⟨mem_univ _, ht'⟩

theorem critical (x : Space) (hr : 0 < r) (ht : 0 < T) (h : 2 * r ^ 2 ≤ T)
    (hs : ClassicalOn u p (Icc 0 T)) (hb : CriticalBound u (Icc 0 T) A) :
    CriticalBound (velocity x T r u) (Icc (-2) 0) A := by
  intro s hmem
  have he := clock_window h hmem
  exact (critical_norm x hr (slice_continuous ht hs he)).trans_le (hb _ he)

theorem velocity_final (x : Space) (T r : ℝ) (u : Velocity) (y : Space) :
    velocity x T r u (y, 0) = r • u (place x r y, T) := by
  rw [velocity, scaled_apply, clock, mul_zero, add_zero]

theorem origin_bound (x : Space) (hr : 0 < r) (h : 2 ≤ r * ‖u (x, T)‖) :
    2 ≤ ‖velocity x T r u (0, 0)‖ := by
  rw [velocity_final, place, smul_zero, add_zero, norm_smul_of_nonneg hr.le]
  exact h

theorem layer_preimage (x : Space) (A : ℝ) (hr : 0 < r) :
    place x r ⁻¹' Count.layer (x 0) A r = slab 1 (A ^ P₀) := by
  ext y
  have he : place x r y 0 = x 0 + r * y 0 := rfl
  change (x 0 + r < place x r y 0 ∧ place x r y 0 < x 0 + A ^ P₀ * r) ↔
    1 < y 0 ∧ y 0 < A ^ P₀
  rw [he, add_lt_add_iff_left, add_lt_add_iff_left, mul_comm (A ^ P₀),
    mul_lt_mul_iff_right₀ hr, lt_mul_iff_one_lt_right hr]

theorem recover_layer (x : Space) (A T : ℝ) (hr : 0 < r) (u : Velocity) :
    (∫⁻ y in Count.layer (x 0) A r, Count.cube (fun z ↦ u (z, T)) y) =
      ∫⁻ y in slab 1 (A ^ P₀), ENNReal.ofReal (‖velocity x T r u (y, 0)‖ ^ 3) := by
  rw [cube_change x hr, layer_preimage x A hr]
  apply lintegral_congr
  intro y
  rw [velocity_final]
  rfl

def AtUnit (A : ℝ) : Prop := ∀ (v : Velocity) (q : Pressure),
  ClassicalOn v q (Icc (-2) 0) → CriticalBound v (Icc (-2) 0) A → 2 ≤ ‖v (0, 0)‖ →
    ENNReal.ofReal (Count.mass A) ≤ ∫⁻ y in slab 1 (A ^ P₀), ENNReal.ofReal (‖v (y, 0)‖ ^ 3)

theorem all_scales (x : Space) (ht : 0 < T) (hs : ClassicalOn u p (Icc 0 T))
    (hb : CriticalBound u (Icc 0 T) A) (hm : AtUnit A) :
    Count.AtScales A ‖u (x, T)‖ T (x 0) (fun y ↦ u (y, T)) := by
  intro r hr h₁ h₂
  rw [recover_layer x A T hr u]
  exact hm _ _ (classical x hr (clock_window h₂) hs) (critical x hr ht h₂ hs hb)
    (origin_bound x hr h₁)

theorem precise (ht : 0 < T) (ha : 2 ≤ A) (hs : ClassicalOn u p (Icc 0 T))
    (hb : CriticalBound u (Icc 0 T) A) (hm : AtUnit A) :
    ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal (preciseBound A) := by
  have he : T ∈ Icc 0 T := right_mem_Icc.mpr ht.le
  exact Count.norm_bound ha ht (slice_continuous ht hs he).aestronglyMeasurable (hb T he)
    fun x ↦ all_scales x ht hs hb hm

end Scale

/-- The only input is Proposition 1.3. This includes the precise large-A estimate,
not only the coarser uniform double exponential. -/
theorem regularity_of_mass (mass : SlabMass) : Regularity := by
  obtain ⟨A₀, h₀, hm⟩ := mass
  apply Count.regularity_of_precise h₀
  intro T A u p ht ha hs hb
  exact Scale.precise ht (h₀.trans ha) hs hb (fun v q ↦ hm A v q ha)

end DoubleExp
