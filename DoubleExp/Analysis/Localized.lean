module

public import DoubleExp.Analysis.Ball
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two errors in the localized div-curl estimate

The squared norms of ∇χ × v and ∇χ · v add up to |∇χ|² |v|². The exact identity
prevents any componentwise derivative loss when only the curl is small initially.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open MeasureTheory Real Set Metric Conj Conj.Cut
open scoped ENNReal

def dotError (χ : ScalarField) (v : Velocity) (z : SpaceTime) := ∑ i : Fin 3, dx i χ z * v z i
def crossError (χ : ScalarField) (v : Velocity) (z : SpaceTime) : Space :=
  !₂[dx 1 χ z * v z 2 - dx 2 χ z * v z 1,
    dx 2 χ z * v z 0 - dx 0 χ z * v z 2, dx 0 χ z * v z 1 - dx 1 χ z * v z 0]

variable {J : Set ℝ} {s K r : ℝ} {v : Velocity} {χ : ScalarField} {z : SpaceTime} {x : Space}

theorem div_product (hc : Smooth J χ) (hv : Smooth J v) (hz : z ∈ strip J) :
    div (χ • v) z = χ z * div v z + dotError χ v z := by
  rw [div, div, dotError, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change dx i (χ * component v i) z = _
  exact dx_mul i hc (smooth_component i hv) hz

theorem curl_product (hc : Smooth J χ) (hv : Smooth J v) (hz : z ∈ strip J) :
    curl (χ • v) z = χ z • curl v z + crossError χ v z := by
  have hd (i : Fin 3) := dx_smul i isOpen_univ hc hv hz
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [curl, hd, crossError] <;> ring

theorem errors_sq (χ : ScalarField) (v : Velocity) (z : SpaceTime) :
    ‖crossError χ v z‖ ^ 2 + dotError χ v z ^ 2 = gradSq χ z * ‖v z‖ ^ 2 := by
  simp [crossError, dotError, gradSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Real.norm_eq_abs]
  ring

theorem localized_point (hc : Smooth J χ) (hv : Smooth J v) (hz : z ∈ strip J)
    (hd : div v z = 0) (h₀ : 0 ≤ χ z) (h₁ : χ z ≤ 1) (hk : √(gradSq χ z) ≤ K) :
    ‖curl (χ • v) z‖ ^ 2 + div (χ • v) z ^ 2 ≤
      2 * (‖curl v z‖ ^ 2 + K ^ 2 * ‖v z‖ ^ 2) := by
  have hg := pow_le_pow_left₀ (sqrt_nonneg _) hk 2
  rw [sq_sqrt (gradSq_nonneg _ _)] at hg
  have ha : ‖χ z • curl v z‖ ^ 2 ≤ ‖curl v z‖ ^ 2 := by
    rw [norm_smul_of_nonneg h₀]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h₁) 2
  rw [curl_product hc hv hz, div_product hc hv hz, hd, mul_zero, zero_add]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (χ z • curl v z) (crossError χ v z)) 2
  linarith only [hb, ha, errors_sq χ v z, sq_nonneg (dotError χ v z),
    sq_nonneg (‖χ z • curl v z‖ - ‖crossError χ v z‖),
    mul_le_mul_of_nonneg_right hg (sq_nonneg ‖v z‖)]

theorem div_curl_nonnegative (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    (∫⁻ y, ENNReal.ofReal (gradSq v (y, s))) =
      ∫⁻ y, ENNReal.ofReal (‖curl v (y, s)‖ ^ 2 + div v (y, s) ^ 2) := by
  have h₁ := (test_curl h hv).norm_sq.integrable hs
  have h₂ : Integrable (fun y ↦ div v (y, s) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using (test_div h hv).norm_sq.integrable hs
  have h₃ := (hv.grad_sq h).integrable hs
  have hi : Integrable (fun y ↦ ‖curl v (y, s)‖ ^ 2 + div v (y, s) ^ 2) volume := h₁.add h₂
  have hn : 0 ≤ᵐ[volume] (fun y ↦ ‖curl v (y, s)‖ ^ 2 + div v (y, s) ^ 2) :=
    ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal h₃ (ae_of_all _ fun y ↦ gradSq_nonneg v (y, s)),
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_add h₁ h₂, div_curl h hv hs]

theorem grad_integral (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) :
    gradL2 v s ^ 2 = ∫⁻ y, ENNReal.ofReal (gradSq v (y, s)) := by
  have hm := (continuous_grad h hv hs).aestronglyMeasurable (μ := volume)
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : NNReal) ≠ 0) hm
  norm_num [ENNReal.rpow_ofNat] at he
  refine he.trans (lintegral_congr fun y ↦ ?_)
  rw [← ofReal_norm, Real.norm_of_nonneg (gradNorm_nonneg _ _),
    ← ENNReal.ofReal_pow (gradNorm_nonneg _ _), gradNorm_sq]

theorem ball_div_curl (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) (hr : 0 < r)
    (hd : ∀ y ∈ ball x r, div v (y, s) = 0)
    (hb : ∀ z, √(gradSq (static (ballCut x r)) z) ≤ K) :
    gradL2 (localize (ballCut x r) v) s ^ 2 ≤
      ∫⁻ y in ball x r, ENNReal.ofReal (2 * (‖curl v (y, s)‖ ^ 2 + K ^ 2 * ‖v (y, s)‖ ^ 2)) := by
  have ht := ball_test hr (x := x) (hv.mono (fun _ hz ↦ ⟨mem_univ _, hz.2⟩))
  let w := localize (ballCut x r) v
  have hw : Test J w := ht
  have hc : Smooth J (static (ballCut x r)) :=
    ((ballCut_smooth x r).comp contDiff_fst).contDiffOn
  rw [grad_integral h hw.smooth hs, div_curl_nonnegative h hw hs,
    ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro y
  have hy : (y, s) ∈ strip J := ⟨mem_univ _, hs⟩
  by_cases hm : y ∈ ball x r
  · rw [indicator_of_mem hm]
    exact ENNReal.ofReal_le_ofReal (localized_point hc hv hy (hd y hm)
      (ballCut_bounds x y r).1 (ballCut_bounds x y r).2 (hb _))
  · have he : ∀ i, dx i w (y, s) = 0 :=
      (local_zero (z := (y, s)) v (ballCut_outer hr hm)).2.1
    have hdiv : div w (y, s) = 0 := by simp [div, dx_component _ _ hw.smooth hy, he]
    have hcurl : curl w (y, s) = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [curl, he]
    rw [indicator_of_notMem hm]
    simp [hdiv, hcurl]

end DoubleExp.Spatial
