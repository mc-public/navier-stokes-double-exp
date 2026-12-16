module

public import DoubleExp.Analysis.Slices
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Integrability of the nine entries of the pressure source

Use only H¹ on an actual slice to obtain L² and Lᑫ input simultaneously, including
after spatial truncation. No quantitative H¹ bound is used in the multiplier estimate.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open Set Real MeasureTheory Spatial
open scoped ENNReal

def entry (v : Space → Space) (i j : Fin 3) (x : Space) := v x i * v x j

variable {v : Space → Space} {q : ℝ≥0∞}

theorem between (h₂ : MemLp v 2 volume) (h₆ : MemLp v 6 volume) (hl : 2 ≤ q) (hu : q ≤ 6) :
    MemLp v q volume := by
  have hq : q ≠ ⊤ := (hu.trans_lt (by norm_num : (6 : ℝ≥0∞) < ⊤)).ne
  have hq' : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hl).ne'
  have ha : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq hl
  have hb : q.toReal ≤ 6 := by
    simpa using ENNReal.toReal_mono (by norm_num) hu
  have he := (h₂.integrable_norm_rpow (by norm_num) (by norm_num)).add
    (h₆.integrable_norm_rpow (by norm_num) (by norm_num))
  rw [← memLp_norm_rpow_iff (q := q) h₂.aestronglyMeasurable hq' hq,
    ENNReal.div_self hq' hq, memLp_one_iff_integrable]
  have hm := h₂.aestronglyMeasurable.norm.aemeasurable.pow_const q.toReal
  refine he.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _), Pi.add_apply,
    ENNReal.toReal_ofNat]
  rcases le_total ‖v x‖ 1 with h | h
  · exact (rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h (by norm_num) ha).trans
      (le_add_of_nonneg_right (rpow_nonneg (norm_nonneg _) _))
  · exact (rpow_le_rpow_of_exponent_le h hb).trans
      (le_add_of_nonneg_left (rpow_nonneg (norm_nonneg _) _))

theorem entry_measurable (hv : AEStronglyMeasurable v volume) (i j : Fin 3) :
    AEStronglyMeasurable (entry v i j) volume := by
  have hc (k : Fin 3) : Continuous (fun x : Space ↦ x k) := (EuclideanSpace.proj k).continuous
  exact ((hc i).comp_aestronglyMeasurable hv).mul ((hc j).comp_aestronglyMeasurable hv)

theorem entry_bound (hv : AEStronglyMeasurable v volume) (q : ℝ≥0∞) (i j : Fin 3) :
    eLpNorm (entry v i j) q volume ≤ eLpNorm v (2 * q) volume ^ 2 := by
  have he := eLpNorm_norm_rpow (p := q) v hv (by norm_num : (0 : ℝ) < 2)
  simp only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat, mul_comm q 2] at he
  rw [← he]
  apply eLpNorm_mono (entry_measurable hv i j)
  intro x
  rw [entry, norm_mul, Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

theorem entry_mem (hv : MemLp v (2 * q) volume) (i j : Fin 3) : MemLp (entry v i j) q volume :=
  (entry_bound hv.aestronglyMeasurable q i j).trans_lt (ENNReal.pow_ne_top hv.eLpNorm_ne_top).lt_top

theorem four_mem (h₂ : MemLp v 2 volume) (h₆ : MemLp v 6 volume) : MemLp v (2 * 2) volume :=
  between h₂ h₆ (by norm_num) (by norm_num)

theorem slice_mem {a b s : ℝ} {u : Velocity} (hab : a < b) (hu : SmoothL2 u (Icc a b))
    (hs : s ∈ Icc a b) (hl : 2 ≤ q) (hr : q ≤ 6) : MemLp (fun x ↦ u (x, s)) q volume :=
  between (value_mem hab hu hs) (six_mem hab hu hs) hl hr

end DoubleExp.Elliptic
