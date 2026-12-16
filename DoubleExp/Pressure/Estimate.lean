module

public import DoubleExp.Pressure.Tensor
public import DoubleExp.Pressure.Uniqueness
public import DoubleExp.Stopping.Total
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quantitative identification of the pressure on actual closed slices

The tensor solver and the interior estimate imply the desired estimates for the
original pressure, not a replacement or a pressure modulo space constants. The
L² and L⁶ slice memberships guarantee finite input norms at both required exponents.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open MeasureTheory Set Conj
open scoped ENNReal

def SliceBound (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {a b t : ℝ} {u : Velocity} {p : Pressure}, a < b →
    ClassicalOn u p (Icc a b) → t ∈ Icc a b →
      eLpNorm (fun x ↦ p (x, t)) q volume ≤ ENNReal.ofReal C * sliceNorm u (2 * q) t ^ 2 ∧
      sliceNorm u (2 * q) t < ⊤

variable {q : ℝ≥0∞}

theorem slice_bound (interior : Interior) (solve : Solver q) (hl : 1 ≤ q) (hr : q ≤ 3) :
    SliceBound q := by
  obtain ⟨C, hc, h⟩ := solve
  refine ⟨C, hc, ?_⟩
  intro a b t u p hab data ht
  obtain ⟨hu, hp, he⟩ := data _ _ hab Subset.rfl
  have h₂ := Spatial.value_mem hab hu ht
  have h₆ := Spatial.six_mem hab hu ht
  have hq : MemLp (fun x ↦ u (x, t)) (2 * q) volume := by
    apply between h₂ h₆
    · simpa using mul_le_mul_right hl 2
    · exact (mul_le_mul_right hr 2).trans (by norm_num)
  obtain ⟨g, hg, hb, eq⟩ := h _ (four_mem h₂ h₆) hq
  have hreal := poisson (interval_closed hab) hu.1 hp.1 he ht
  have ha := poisson_unique interior (Spatial.value_mem hab hp ht) hg hreal eq
  exact ⟨(eLpNorm_congr_ae ha).trans_le hb, hq.eLpNorm_lt_top⟩

theorem pressure_of_slice (h : SliceBound q) : PressureBound q := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C, hc, fun a b u p hab data ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (he hab data ht).1

theorem half_ge_one : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
  norm_num

theorem quarter_range : (1 : ℝ≥0∞) ≤ 9 / 4 ∧ (9 / 4 : ℝ≥0∞) ≤ 3 := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)),
    ENNReal.div_le_iff (by norm_num) (by norm_num)]
  norm_num

theorem half_slices (hi : Interior) (h : ScalarEstimate (3 / 2)) : SliceBound (3 / 2) :=
  slice_bound hi (solver half_ge_one h) half_ge_one (half_le_two.trans (by norm_num))

theorem quarter_slices (hi : Interior) (h : ScalarEstimate (9 / 4)) : SliceBound (9 / 4) :=
  slice_bound hi (solver quarter_range.1 h) quarter_range.1 quarter_range.2

theorem half_pressure (hi : Interior) (h : ScalarEstimate (3 / 2)) : PressureBound (3 / 2) :=
  pressure_of_slice (half_slices hi h)

theorem quarter_pressure (hi : Interior) (h : ScalarEstimate (9 / 4)) : PressureBound (9 / 4) :=
  pressure_of_slice (quarter_slices hi h)

end DoubleExp.Elliptic
