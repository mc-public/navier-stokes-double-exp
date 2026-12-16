module

public import DoubleExp.Lower.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The target-ball estimate from the original backward concentration statement

The only pending input here is Lemma 3.2. No existence theorem for a regular epoch
is used in this deduction: Lemma 5.1 quantifies over the given epoch and its bounds.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set Real MeasureTheory
open scoped ENNReal

namespace Lower

def constant := rate + 3

theorem constant_pos : 0 < constant := by unfold constant; linarith [rate_pos]

variable {A c C G : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch}

theorem final_polynomial (ha : Large A c C) (hb : 4 * G / c ≤ A) :
    4 * G / c * A ^ 135 ≤ exp (2 * q A) := by
  have hp := ha.pos
  have he : A ≤ exp (q A) := (q_ge ha.two).trans (by linarith [add_one_le_exp (q A)])
  have hd := (pow_le_distance ha.two (by decide : 135 ≤ 150)).trans (distance_exp ha.two)
  refine (mul_le_mul (hb.trans he) hd (by positivity) (exp_pos _).le).trans_eq ?_
  rw [two_mul, exp_add]

theorem divide_amplification (ha : Large A c C) (hb : 4 * G / c ≤ A) :
    amplification A G * exp (-(constant * A ^ 17 * distanceScale A ^ 2)) ≤
      seedCost A / 2 * (c / A ^ 15 / 2) := by
  have hp := ha.pos
  have hc := ha.low
  have he := mul_le_mul_of_nonneg_right (final_polynomial ha hb) (exp_pos (-3 * q A)).le
  rw [← exp_add, show 2 * q A + -3 * q A = -q A by ring] at he
  rw [amplification, mul_assoc G, ← exp_add, mul_assoc constant, ← q,
    show rate * q A + -(constant * q A) = -3 * q A by unfold constant; ring, seedCost]
  field_simp at he ⊢
  linarith only [he]

theorem Frame.lower (hf : Frame A c C u p P I) (hs : P.Seeded A u)
    (hg : 0 < G) (hr : Radial G) (hc : 2 * cost C G ≤ A) (hb : 4 * G / c ≤ A) :
    ENNReal.ofReal (exp (-(constant * A ^ 17 * distanceScale A ^ 2))) ≤ ballMass u P A I := by
  have he := hf.mass_lower hs hg hr hc
  have hp := amp_pos A hg
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hp.le]
  exact (ENNReal.ofReal_le_ofReal (divide_amplification hf.large hb)).trans he

/-- The threshold depends only on the two fixed epoch constants, the absolute
Gaussian constant and the threshold in Lemma 3.2. -/
def threshold (A₀ c C G : ℝ) :=
  max A₀ (max (200 / c) (max (1000 * C) (max (2 * cost C G) (4 * G / c))))

theorem threshold_spec {A₀ : ℝ} (ha : 2 ≤ A₀) (hc : 0 < c) (hC : 0 < C)
    (h : threshold A₀ c C G ≤ A) :
    A₀ ≤ A ∧ Large A c C ∧ 2 * cost C G ≤ A ∧ 4 * G / c ≤ A := by
  simp only [threshold, max_le_iff] at h
  obtain ⟨h₀, ht, hu, hx, hy⟩ := h
  have he := (div_le_iff₀ hc).mp ht
  exact ⟨h₀, ⟨ha.trans h₀, hc, hC, by rwa [mul_comm], hu⟩, hx, hy⟩

end Lower

/-- Lemma 5.1 reduced to Lemma 3.2, for the original P and every valid epoch I. -/
theorem target_ball_of_concentration (concentration : BackwardConcentration) : TargetBallLower := by
  obtain ⟨A₀, ha, hseed⟩ := concentration
  obtain ⟨G, hg, hrad⟩ := Lower.radial
  intro c C hc hC
  refine ⟨Lower.constant, Lower.threshold A₀ c C G, Lower.constant_pos,
    ha.trans (le_max_left _ _), ?_⟩
  intro A u p P I hA data hP hI
  obtain ⟨h₀, hl, hx, hy⟩ := Lower.threshold_spec ha hc hC hA
  have hf : Lower.Frame A c C u p P I := ⟨hl, data, hP, hI⟩
  exact hf.lower (hseed A u p P h₀ data hP) hg hrad hx hy

/-- Lemma 5.2 reduced to Lemmas 3.2 and 3.3, with both weights already proved. -/
theorem terminal_of_selection (concentration : BackwardConcentration) (epoch : RegularEpoch) :
    TerminalEnstrophy :=
  Restart.terminal_of_lower epoch (target_ball_of_concentration concentration)

end DoubleExp
