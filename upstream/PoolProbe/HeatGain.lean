module

public import PoolProbe.HeatLag
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The space-time kernels for the three vorticity gains

Factor the `6/5` power as the first power times a fifth power. The spatial
mass and the Gaussian supremum bound give time exponents `-3/10` and `-9/10`
at orders zero and one. This avoids differentiating through the lag cutoff.
-/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Real
open scoped ENNReal

theorem lag_six_iff {k : ℝ → Space → ℝ} (hm : Measurable (lag k)) :
    MemLp (lag k) (6 / 5) volume ↔
      Integrable (lag (fun s y ↦ ‖k s y‖ ^ (6 / 5 : ℝ))) volume := by
  have hq : (6 / 5 : ℝ≥0∞) ≠ 0 := by
    intro he
    have := congrArg ENNReal.toReal he
    norm_num [ENNReal.toReal_div] at this
  have ht : (6 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hq ht,
    show (6 / 5 : ℝ≥0∞).toReal = (6 / 5 : ℝ) by norm_num [ENNReal.toReal_div]]
  have he : (fun z ↦ ‖lag k z‖ ^ (6 / 5 : ℝ)) = lag (fun s y ↦ ‖k s y‖ ^ (6 / 5 : ℝ)) := by
    funext z
    by_cases hz : z ∈ univ ×ˢ lagTime
    · rw [lag, lag, indicator_of_mem hz, indicator_of_mem hz]
    · rw [lag, lag, indicator_of_notMem hz, indicator_of_notMem hz, norm_zero,
        Real.zero_rpow (by norm_num)]
  rw [he]

theorem lag_six {k : ℝ → Space → ℝ} (m : ℕ) (hm : m ≤ 1)
    (hc : ContinuousOn k.uncurry (Ioi 0 ×ˢ (univ : Set Space)))
    (hk : ∀ s > 0, ∀ y, ‖k s y‖ ≤ ‖iteratedFDeriv ℝ m (kernel s) y‖) :
    MemLp (lag k) (6 / 5) volume := by
  obtain ⟨L, hL, hg⟩ := gaussian m
  obtain ⟨M, hM, hb⟩ := derivative_integral m
  let a : ℝ := -(3 + (m : ℝ)) / 2
  let b : ℝ := -(m : ℝ) / 2
  let c : ℝ := a * (1 / 5) + b
  have hpow : -1 < c := by
    have h : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    unfold c a b
    linarith only [h]
  let g := fun s y ↦ ‖k s y‖ ^ (6 / 5 : ℝ)
  have hg' : ContinuousOn g.uncurry (Ioi 0 ×ˢ (univ : Set Space)) :=
    hc.norm.rpow_const (fun _ _ ↦ Or.inr (by norm_num))
  have hsix {s : ℝ} (hs : 0 < s) :
      Integrable (g s) volume ∧ (∫ y, ‖g s y‖) ≤ L ^ (1 / 5 : ℝ) * M * s ^ c := by
    have hcont' : Continuous (g s) := hg'.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hs, mem_univ _⟩)
    let A := (L * s ^ a) ^ (1 / 5 : ℝ)
    have hA : 0 ≤ A := by unfold A; positivity
    have hbound (y : Space) : ‖g s y‖ ≤ A * ‖iteratedFDeriv ℝ m (kernel s) y‖ := by
      have hexp : exp (-‖y‖ ^ 2 / (8 * s)) ≤ 1 := exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have he : ‖k s y‖ ≤ L * s ^ a := (hk s hs y).trans ((hg s hs y).trans
        (mul_le_of_le_one_right (by positivity) hexp))
      dsimp only [g]
      rw [Real.norm_of_nonneg (by positivity), show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num,
        Real.rpow_add_one' (norm_nonneg _) (by norm_num)]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) he (by norm_num)) (hk s hs y)
        (norm_nonneg _) hA
    have hi := ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := Space) hs m).norm).const_mul A
    have ht := hi.mono' hcont'.aestronglyMeasurable (ae_of_all _ hbound)
    refine ⟨ht, (integral_mono ht.norm hi hbound).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hb s hs) hA).trans_eq ?_
    dsimp only [A, c, b]
    rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hs.le, Real.rpow_add hs]
    ring
  apply (lag_six_iff (lag_measurable hc)).mpr
  exact lag_integrable (lag_measurable hg') (fun s hs ↦ (hsix hs.1).1)
    (b := fun s ↦ L ^ (1 / 5 : ℝ) * M * s ^ c)
    ((intervalIntegral.intervalIntegrable_rpow' hpow).const_mul _)
    (fun s hs ↦ (hsix hs.1).2)

theorem kernel_six : MemLp (lag kernel) (6 / 5) volume := by
  apply lag_six 0 (by norm_num) kernel_smooth_pos.continuousOn
  intro s _ y
  rw [norm_iteratedFDeriv_zero]

theorem gradient_six (j : Fin 3) : MemLp (lag (dKernel j)) (6 / 5) volume :=
  lag_six 1 le_rfl (dKernel_continuous_pos j) (fun s _ y ↦ dKernel_norm j s y)

end DoubleExp.Pool.HeatKernel
