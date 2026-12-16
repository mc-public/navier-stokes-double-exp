module

public import DoubleExp.Heat.Defect
public import DoubleExp.Heat.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Comparison fields obtained from the original solution, not extra hypotheses

The auxiliary M controls qualitative L² sizes and can be arbitrarily large.
We select the truncation once so that the signed error is ≤ 1/M in L² for
every radius. Neither the smoothing constant nor the final time budget may
depend on M. No extension past the initial time or top time is assumed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Real Conj Spatial
open scoped ENNReal

def remainder (u a : Velocity) : Velocity := run u - a

structure Data (A : ℝ) (u : Velocity) (p : Pressure) : Prop where
  large : 2 ≤ A
  solution : ClassicalOn u p physical
  critical : CriticalBound u physical A

structure Profile (A M : ℝ) (u : Velocity) (p : Pressure) (a e : Velocity) : Prop
    extends Data A u p where
  positive : 0 < M
  low : ∀ t ∈ physical, sliceNorm u 2 t ≤ ENNReal.ofReal M
  pressure : ∀ t ∈ physical, eLpNorm (fun x ↦ p (x, t)) 2 volume ≤ ENNReal.ofReal M
  regular : Smooth radii a
  error : Smooth radii e
  initial : ∀ x, a (x, 0) = u (x, -2)
  div_zero : ∀ z, div a z = 0
  heat : ∀ z ∈ strip radii, dt radii a z = (2 * z.2) • lap a z + e z
  two : ∀ r, sliceNorm a 2 r ≤ ENNReal.ofReal M
  three : ∀ r, sliceNorm a 3 r ≤ ENNReal.ofReal A
  six : ∀ r ∈ radii, ENNReal.ofReal (2 * r) * sliceNorm a 6 r ^ 2 ≤
    ENNReal.ofReal (2 * ceiling * A ^ 2)
  tiny : ∀ r, sliceNorm e 2 r ≤ ENNReal.ofReal (1 / M)

variable {u a e : Velocity} {p : Pressure} {A M r : ℝ}

theorem Data.pos (h : Data A u p) : 0 < A := by linarith [h.large]

theorem Data.u_l2 (h : Data A u p) : SmoothL2 u physical :=
  (h.solution (-2) 0 (by norm_num) Subset.rfl).1

theorem Data.p_l2 (h : Data A u p) : SmoothL2 p physical :=
  (h.solution (-2) 0 (by norm_num) Subset.rfl).2.1

theorem Data.solves (h : Data A u p) : SolvesOn u p physical :=
  (h.solution (-2) 0 (by norm_num) Subset.rfl).2.2

theorem Data.qualitative (h : Data A u p) : ∃ M : ℝ, 0 < M ∧
    (∀ t ∈ physical, sliceNorm u 2 t ≤ ENNReal.ofReal M) ∧
    (∀ t ∈ physical, eLpNorm (fun x ↦ p (x, t)) 2 volume ≤ ENNReal.ofReal M) := by
  obtain ⟨U, hu, hv⟩ := value_uniform (by norm_num) h.u_l2
  obtain ⟨P, hp, hq⟩ := value_uniform (by norm_num) h.p_l2
  let M := max 1 (max U.toReal P.toReal)
  have hl : U.toReal ≤ M := le_max_of_le_right (le_max_left _ _)
  have hr : P.toReal ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), fun t ht ↦ (hv t ht).trans ?_,
    fun t ht ↦ (hq t ht).trans ?_⟩
  · exact (ENNReal.ofReal_toReal hu.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hl)
  · exact (ENNReal.ofReal_toReal hp.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hr)

theorem Data.comparison (h : Data A u p) : ∃ M a e, Profile A M u p a e := by
  obtain ⟨M, hm, hl, hp⟩ := h.qualitative
  let f := fun x ↦ u (x, -2)
  have hf := smooth_slice h.u_l2.1 start
  have hd := slice_solenoidal h.u_l2.1 h.solves start
  obtain ⟨n, hn⟩ := (defect_small (by norm_num) h.u_l2 start (one_div_pos.mpr hm)).exists
  refine ⟨M, approx n f, defect n f, h, hm, hl, hp, (approx_smooth hf n).contDiffOn,
    (defect_smooth hf n).contDiffOn, approx_initial n f, approx_div hf hd n,
    fun _ hz ↦ equation hf n radii_ok hz, ?_, ?_, ?_, hn⟩
  · exact fun r ↦ (approx_two hf.continuous n r).trans (hl _ start)
  · exact fun r ↦ (approx_three hf.continuous n r).trans (h.critical _ start)
  · exact fun _ hr ↦ approx_six hf.continuous n h.pos.le (h.critical _ start) hr.1

theorem Profile.velocity (h : Profile A M u p a e) : Smooth radii (run u) := run_smooth h.u_l2.1
theorem Profile.scalar (h : Profile A M u p a e) : Smooth radii (run p) := run_smooth h.p_l2.1
theorem Profile.rest (h : Profile A M u p a e) : Smooth radii (remainder u a) :=
  h.velocity.sub h.regular

theorem Profile.rest_zero (h : Profile A M u p a e) (x : Space) : remainder u a (x, 0) = 0 := by
  rw [remainder, Pi.sub_apply, run, clock_zero, h.initial, sub_self]

theorem Profile.rest_two (h : Profile A M u p a e) (hr : r ∈ radii) :
    sliceNorm (remainder u a) 2 r ≤ ENNReal.ofReal (2 * M) := by
  rw [two_mul, ENNReal.ofReal_add h.positive.le h.positive.le]
  exact (eLpNorm_sub_le (f := fun x ↦ u (x, clock r)) (g := fun x ↦ a (x, r))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add (h.low _ (clock_maps hr)) (h.two r))

theorem Profile.rest_three (h : Profile A M u p a e) (hr : r ∈ radii) :
    sliceNorm (remainder u a) 3 r ≤ ENNReal.ofReal (2 * A) := by
  rw [two_mul, ENNReal.ofReal_add h.pos.le h.pos.le]
  exact (eLpNorm_sub_le (f := fun x ↦ u (x, clock r)) (g := fun x ↦ a (x, r))
    (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans (add_le_add (h.critical _ (clock_maps hr)) (h.three r))

end DoubleExp.Heat
