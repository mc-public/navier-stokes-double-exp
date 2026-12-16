module

public import DoubleExp.Gauss.Integrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 4.2, with the stated common constant and exact exponential rates -/

@[expose] public section
noncomputable section
namespace DoubleExp

open Real Set MeasureTheory
open scoped ENNReal

namespace Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Geometry} {r σ K M : ℝ} {w : SpaceTime → E}

theorem absorb_volume (hr : 100 ≤ r) :
    r ^ 3 * exp (-α r) ≤ 2400 ^ 3 * exp (-(r ^ 2) / 800) := by
  have h : r ≤ 2400 * exp (r ^ 2 / 2400) := by
    nlinarith [add_one_le_exp (r ^ 2 / 2400), sq_nonneg (r - 1)]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ r) h 3
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [mul_pow, mul_assoc, pow_succ (exp _) 2, pow_two (exp _), ← exp_add, ← exp_add, ← exp_add]
  congr 2
  unfold α
  ring

def constant (K : ℝ) : ℝ := gain * expenses K * volumeFactor * 2400 ^ 3 + gain

theorem constant_bounds (K : ℝ) : gain ≤ constant K ∧
    gain * expenses K * volumeFactor * 2400 ^ 3 ≤ constant K := by
  have hv : 0 ≤ volumeFactor := by linarith [volumeFactor_ge]
  have he := expenses_nonneg K
  have hg := gain_pos
  exact ⟨le_add_of_nonneg_left (by positivity), le_add_of_nonneg_right hg.le⟩

theorem constant_pos (K : ℝ) : 0 < constant K := gain_pos.trans_le (constant_bounds K).1

theorem error_final (hr : 100 ≤ r) (M K : ℝ) :
    gain * (expenses K * exp (-α r) * cap r M) ≤
      constant K * M ^ 2 * exp (-(r ^ 2) / 800) := by
  have hv : 0 ≤ volumeFactor := by linarith [volumeFactor_ge]
  have he := expenses_nonneg K
  have hg := gain_pos
  have hm := mul_le_mul_of_nonneg_left (absorb_volume hr)
    (by positivity : 0 ≤ gain * expenses K * volumeFactor * M ^ 2)
  have hc := mul_le_mul_of_nonneg_right (constant_bounds K).2
    (by positivity : 0 ≤ M ^ 2 * exp (-(r ^ 2) / 800))
  unfold cap
  linarith only [hm, hc]

theorem estimate (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Conj.Cut.Localization (m.region r) (cutoff m r) K) :
    gaussianBulk m r w ≤ ENNReal.ofReal (constant K * M ^ 2 * exp (-(r ^ 2) / 800)) +
      ENNReal.ofReal (constant K * exp (r ^ 2 * log (exp 1 / σ))) * gaussianTrace m r σ w := by
  have hp := constant_pos K
  have ht := initial_nonneg m r σ w
  refine (bulk_lintegral hr hσ h₁ hw hc).trans ?_
  rw [← initial_trace hr hσ hw, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (combined hr hσ h₁ hw hc) gain_pos.le).trans ?_
  rw [mul_add, mul_assoc (constant K) (exp _)]
  exact add_le_add (error_final hr M K) (mul_le_mul_of_nonneg_right (constant_bounds K).1
    (mul_nonneg (exp_pos _).le ht))

end Gauss

/-- Lemma 4.2. The cutoff constant is chosen before any of the data, including m and n. -/
theorem decaying_gaussian : DecayingGaussian := by
  obtain ⟨K, _, hK⟩ := Gauss.uniform_cutoff
  refine ⟨Gauss.constant K, Gauss.constant_pos K, ?_⟩
  intro m r σ M n w hr hσ h₁ hw
  exact Gauss.estimate hr hσ h₁ hw (hK m r hr)

end DoubleExp
