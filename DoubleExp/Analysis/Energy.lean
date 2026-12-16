module

public import DoubleExp.Analysis.Localized
public import DoubleExp.Analysis.Slices
public import DoubleExp.Selection
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local velocity energy bound from vorticity and the critical norm

We first estimate the square of the localized L⁶ norm so that the vorticity input is
the original enstrophy integral. Then Hölder on balls supplies the missing volume powers.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open MeasureTheory Set Metric Real Conj Conj.Cut
open scoped ENNReal

def kinetic (v : Velocity) (D : Set Space) (s : ℝ) := ∫⁻ y in D, ENNReal.ofReal (‖v (y, s)‖ ^ 2)
def six (v : Velocity) (D : Set Space) (s : ℝ) := eLpNorm (fun y ↦ v (y, s)) 6 (volume.restrict D)
def volumeFactor : ℝ := (volume.real (ball (0 : Space) 1)) ^ (1 / 3 : ℝ)

variable {v : Velocity} {s r K : ℝ} {J : Set ℝ} {x : Space}

theorem kinetic_sq (hv : Smooth J v) (hs : s ∈ J) (D : Set Space) :
    kinetic v D s = eLpNorm (fun y ↦ v (y, s)) 2 (volume.restrict D) ^ 2 := by
  have hm := (slice_continuous hv hs).aestronglyMeasurable (μ := volume.restrict D)
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : NNReal) ≠ 0) hm
  norm_num [ENNReal.rpow_ofNat] at he
  rw [he]
  exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem div_curl_energy (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) (hr : 0 < r)
    (hd : ∀ y ∈ ball x r, div v (y, s) = 0)
    (hb : ∀ z, √(gradSq (static (ballCut x r)) z) ≤ K) :
    gradL2 (localize (ballCut x r) v) s ^ 2 ≤
      2 * (enstrophy v (ball x r) s + ENNReal.ofReal (K ^ 2) * kinetic v (ball x r) s) := by
  have hc : Continuous (fun y ↦ ‖curl v (y, s)‖ ^ 2) :=
    (slice_continuous (smooth_curl h.unique hv) hs).norm.pow 2
  refine (ball_div_curl h hv hs hr hd hb).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg K)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hc.measurable.ennreal_ofReal _]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_ofNat]
  rfl

theorem six_curl (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) (hr : 0 < r)
    (hd : ∀ y ∈ ball x r, div v (y, s) = 0)
    (hb : ∀ z, √(gradSq (static (ballCut x r)) z) ≤ K) :
    six v (ball x (r / 2)) s ^ 2 ≤ (sobolevConstant : ℝ≥0∞) ^ 2 *
      (2 * (enstrophy v (ball x r) s + ENNReal.ofReal (K ^ 2) * kinetic v (ball x r) s)) := by
  have ht := ball_test hr (x := x) (hv.mono (fun _ hz ↦ ⟨mem_univ _, hz.2⟩))
  have he : (fun y ↦ v (y, s)) =ᵐ[volume.restrict (ball x (r / 2))]
      (fun y ↦ localize (ballCut x r) v (y, s)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (localize_same (z := (y, s)) v (ballCut_inner hr hy)).1.symm
  rw [six, eLpNorm_congr_ae he]
  have hh := (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := ball x (r / 2)))).trans
    (test_sobolev ht hs)
  refine (ENNReal.pow_le_pow_left hh).trans ?_
  rw [mul_pow]
  exact mul_le_mul_right (div_curl_energy h hv hs hr hd hb) _

theorem volumeFactor_pos : 0 < volumeFactor :=
  rpow_pos_of_pos (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne) _

theorem ball_volume (x : Space) (hr : 0 < r) :
    volume (ball x r) ^ (1 / 3 : ℝ) = ENNReal.ofReal (r * volumeFactor) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, show Module.finrank ℝ Space = 3 by simp [Space],
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hr.le,
    ENNReal.ofReal_mul hr.le, volumeFactor, ← ENNReal.ofReal_rpow_of_nonneg
      measureReal_nonneg (by norm_num), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  congr 1
  rw [one_div]
  exact ENNReal.pow_rpow_inv_natCast (by decide : (3 : ℕ) ≠ 0) _

theorem ball_two {q : ℝ≥0∞} (hq : 2 ≤ q) (hv : Smooth J v) (hs : s ∈ J) (D : Set Space) :
    kinetic v D s ≤ eLpNorm (fun y ↦ v (y, s)) q (volume.restrict D) ^ 2 *
      volume D ^ ((1 / 2 - 1 / q.toReal) * 2 : ℝ) := by
  have hm := (slice_continuous hv hs).aestronglyMeasurable (μ := volume.restrict D)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hm
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at he
  rw [kinetic_sq hv hs, ENNReal.rpow_mul, ENNReal.rpow_ofNat, ← mul_pow]
  exact ENNReal.pow_le_pow_left he

theorem kinetic_three (hv : Smooth J v) (hs : s ∈ J) (x : Space) (hr : 0 < r) :
    kinetic v (ball x r) s ≤ sliceNorm v 3 s ^ 2 * ENNReal.ofReal (r * volumeFactor) := by
  have he := ball_two (by norm_num : (2 : ℝ≥0∞) ≤ 3) hv hs (ball x r)
  rw [ENNReal.toReal_ofNat, show (1 / 2 - 1 / 3 : ℝ) * 2 = 1 / 3 by norm_num,
    ball_volume x hr] at he
  exact he.trans (mul_le_mul_left (ENNReal.pow_le_pow_left
    (eLpNorm_mono_measure _ Measure.restrict_le_self)) _)

theorem kinetic_six (hv : Smooth J v) (hs : s ∈ J) (x : Space) (hr : 0 < r)
    {R : ℝ} (hR : r ≤ R) : kinetic v (ball x r) s ≤ six v (ball x R) s ^ 2 *
      ENNReal.ofReal (r * volumeFactor) ^ 2 := by
  have he := ball_two (by norm_num : (2 : ℝ≥0∞) ≤ 6) hv hs (ball x r)
  rw [ENNReal.toReal_ofNat, show (1 / 2 - 1 / 6 : ℝ) * 2 = 1 / 3 * 2 by norm_num,
    ENNReal.rpow_mul, ENNReal.rpow_ofNat, ball_volume x hr] at he
  exact he.trans (mul_le_mul_left (ENNReal.pow_le_pow_left (eLpNorm_mono_measure _
    (Measure.restrict_mono (ball_subset_ball hR) le_rfl))) _)

end DoubleExp.Spatial
