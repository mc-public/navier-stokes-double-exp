module

public import DoubleExp.Restart.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the comparison of (5.3) and (5.13)

This proves a conditional implication with all three pending inputs visible in the type.
The threshold below is explicit; no asymptotic comparison is needed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real
open scoped ENNReal

/-- What remains to be obtained from the single-step PDE estimate. -/
def Propagation : Prop :=
  ∃ C A₀ : ℝ, 0 < C ∧ 2 ≤ A₀ ∧ ∀ (A : ℝ) (u : Velocity) (p : Pressure) (P : Stop),
    A₀ ≤ A → OneScale A u p → P.Valid A u →
      ∀ j t, Active P u A j t → StepEstimate P u A C j t

theorem latter_reflected {P : Stop} {A c C : ℝ} {I : Epoch} {u : Velocity}
    (ha : 0 < A) (hc : 0 < c) (hP : P.Valid A u) (hI : I.Valid P A c C u) :
    Neg.neg ⁻¹' I.latter ⊆ Icc 0 (targetTime P A) := by
  intro s hs
  change I.hi - I.length / 2 ≤ -s ∧ -s ≤ I.hi at hs
  have hlen : 0 < I.length := (div_pos hc (pow_pos ha _)).trans_le hI.2.1
  have hmem : -s ∈ I.times := by
    unfold Epoch.length at hs hlen
    exact ⟨by linarith, hs.2⟩
  obtain ⟨hl, hu⟩ := hI.1 hmem
  have hh : 0 < h₀ A := by unfold h₀; positivity
  unfold targetTime
  constructor <;> linarith [hP.1]

theorem ballMass_le {P : Stop} {A c C : ℝ} {I : Epoch} {u : Velocity}
    (ha : 0 < A) (hc : 0 < c) (hP : P.Valid A u) (hI : I.Valid P A c C u) :
    ballMass u P A I ≤ ∫⁻ s in Icc 0 (targetTime P A), enstrophy u (P.targetBall A) (-s) := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have h := hneg.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (enstrophy u (P.targetBall A)) I.latter
  exact h.ge.trans (lintegral_mono_set (latter_reflected ha hc hP hI))

/-- Bounding the total number of windows by a polynomial suffices here. -/
theorem count_bound {A : ℝ} (hA : 2 ≤ A) :
    (maxSteps A : ℝ) ≤ (6 * 2 ^ 43) * A ^ 2 := by
  have hn : (dyadic A : ℝ) ≤ (2 : ℝ) ^ dyadic A := by
    exact_mod_cast (Nat.lt_two_pow_self (n := dyadic A)).le
  have h := hn.trans (dyadic_bounds hA).2
  change ((↑(6 * 2 ^ 43 * dyadic A : ℕ)) : ℝ) ≤ _
  norm_num
  exact h

def scale (A : ℝ) : ℝ := A ^ 17 * distanceScale A ^ 2

theorem gain_large {A K : ℝ} (hA : 2 ≤ A) (hK : 96 * (K + 2) ≤ η * A) :
    (K + 2) * scale A ≤ gain A := by
  have ha : 1 ≤ A := by linarith
  have hpow : A ≤ A ^ 8 := le_self_pow₀ ha (by decide)
  have h := hK.trans (mul_le_mul_of_nonneg_left hpow eta_pos.le)
  have hm := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ A ^ 17 * distanceScale A ^ 2)
  unfold scale gain
  linarith only [hm]

theorem prefactors {A C : ℝ} (hA : 2 ≤ A) (hc : 0 ≤ C) (hbig : C * (6 * 2 ^ 43) ≤ A) :
    C * (maxSteps A : ℝ) ≤ scale A ∧ distanceScale A ≤ scale A := by
  have ha : 1 ≤ A := by linarith
  have hd : 1 ≤ distanceScale A := by linarith [distance_large hA]
  have hp : 1 ≤ A ^ 17 := one_le_pow₀ ha
  have hd2 : distanceScale A ≤ distanceScale A ^ 2 := le_self_pow₀ hd (by decide)
  constructor
  · calc
      C * (maxSteps A : ℝ) ≤ C * ((6 * 2 ^ 43) * A ^ 2) :=
        mul_le_mul_of_nonneg_left (count_bound hA) hc
      _ ≤ A * A ^ 2 := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbig (sq_nonneg A)
      _ = A ^ 3 := by ring
      _ ≤ A ^ 17 := pow_le_pow_right₀ ha (by decide)
      _ ≤ scale A := le_mul_of_one_le_right (zero_le_one.trans hp) (hd.trans hd2)
  · exact hd2.trans (le_mul_of_one_le_left (sq_nonneg _) hp)

/-- The comparison is strict even if the lower bound in Lemma 5.1 is attained. -/
theorem incompatible {A C K : ℝ} (hA : 2 ≤ A) (hc : 0 ≤ C)
    (hbig : C * (6 * 2 ^ 43) ≤ A) (hK : 96 * (K + 2) ≤ η * A) :
    (maxSteps A : ℝ≥0∞) * (ENNReal.ofReal (loss A) * ENNReal.ofReal C) <
      ENNReal.ofReal (exp (-(K * A ^ 17 * distanceScale A ^ 2))) := by
  have hn : 0 ≤ (maxSteps A : ℝ) := Nat.cast_nonneg _
  rw [← ENNReal.ofReal_mul (loss_pos A).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hn, ENNReal.ofReal_lt_ofReal_iff (exp_pos _)]
  obtain ⟨hcount, hd⟩ := prefactors hA hc hbig
  have hgain := gain_large hA hK
  have hex : C * (maxSteps A : ℝ) < exp (-(K * scale A) - (-gain A + distanceScale A)) := by
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    linarith only [hd, hcount, hgain]
  rw [exp_sub] at hex
  have hfinal := (lt_div_iff₀ (loss_pos A)).mp hex
  unfold scale at hfinal
  rw [mul_assoc K]
  exact (show (maxSteps A : ℝ) * (loss A * C) = C * (maxSteps A : ℝ) * loss A by ring) ▸
    hfinal

/-- Conditional Lemma 5.2. The selected epoch is used *once*, for the lower bound and
the restriction of the upper bound to its reflected latter half. -/
theorem terminal_of_steps (epoch : RegularEpoch) (lowerBound : TargetBallLower)
    (propagate : Propagation) : TerminalEnstrophy := by
  obtain ⟨c, D, A₁, hc, hD, _, hepoch⟩ := epoch
  obtain ⟨K, A₂, _, _, hlower⟩ := lowerBound c D hc hD
  obtain ⟨C, A₃, hC, _, hstep⟩ := propagate
  let threshold := max (max A₁ (max A₂ A₃))
    (max 4 (max (C * (6 * 2 ^ 43)) (max (8 * C / δ / η) (96 * (K + 2) / η))))
  refine ⟨threshold, ?_, ?_⟩
  · unfold threshold
    exact le_trans (by norm_num : (2 : ℝ) ≤ 4) ((le_max_left _ _).trans (le_max_right _ _))
  intro A u p P hA hdata hP
  simp only [threshold, max_le_iff] at hA
  obtain ⟨⟨ha₁, ha₂, ha₃⟩, h4, hcount, hsmall, hgain⟩ := hA
  have h2 : 2 ≤ A := by linarith
  obtain ⟨I, hI⟩ := hepoch A u p P ha₁ hdata hP
  have hl := hlower A u p P I ha₂ hdata hP hI
  have hsmall' : 8 * C / δ ≤ η * A := by
    rw [mul_comm η]; exact (div_le_iff₀ eta_pos).mp hsmall
  have hgain' : 96 * (K + 2) ≤ η * A := by
    rw [mul_comm η]; exact (div_le_iff₀ eta_pos).mp hgain
  by_contra! hzero
  have hu := upper_on_ball h4 hC.le hsmall' hP hzero (hstep A u p P ha₃ hdata hP)
  have hboth := hl.trans ((ballMass_le (by linarith) hc hP hI).trans hu)
  exact (not_lt_of_ge hboth) (incompatible h2 hC.le hcount hgain')

end DoubleExp.Restart
