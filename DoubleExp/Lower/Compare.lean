module

public import DoubleExp.Lower.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bound for every physical time in I⁺

We cancel only finite errors in the extended nonnegative reals. No assertion that
the unknown enstrophy is finite is needed to infer its lower bound.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open Set Real MeasureTheory
open scoped ENNReal

def Radial (G : ℝ) : Prop :=
  ∀ {A C : ℝ} {w : Velocity}, 2 ≤ A → GaussianInput .radial (radius A) (amplitude A C) w →
    gaussianBulk .radial (radius A) w ≤
      ENNReal.ofReal (G * amplitude A C ^ 2 * exp (-(radius A ^ 2) / 800)) +
        ENNReal.ofReal (amplification A G) * gaussianTrace .radial (radius A) σ w

theorem radial : ∃ G : ℝ, 0 < G ∧ Radial G := by
  obtain ⟨G, hG, hg⟩ := decaying_gaussian
  refine ⟨G, hG, ?_⟩
  intro A C w ha hw
  have he := hg .radial (radius A) σ (amplitude A C) 3 w (radius_ge ha) σ_pos σ_le hw
  rw [radius_sq ha, mul_right_comm (K ^ 2)] at he
  rw [radius_sq ha]
  exact he

variable {A c C G t : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch}

theorem amp_pos (A : ℝ) (hg : 0 < G) : 0 < amplification A G := mul_pos hg (exp_pos _)

theorem err_nonneg (ha : 2 ≤ A) (hg : 0 < G) (C : ℝ) :
    0 ≤ firstError A C G ∧ 0 ≤ secondError A C G := by
  have hp := ρ_pos ha
  exact ⟨by unfold firstError; positivity, mul_nonneg (amp_pos A hg).le (tail_nonneg ha C)⟩

theorem Frame.compare (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hs : P.Seeded A u) (hg : 0 < G) (hr : Radial G) :
    ENNReal.ofReal (seedCost A) ≤ ENNReal.ofReal (firstError A C G + secondError A C G) +
      ENNReal.ofReal (amplification A G) * enstrophy u (P.targetBall A) t := by
  have ha := hf.large.two
  have hu := hr ha (hf.gaussian_input ht)
  obtain ⟨he, he'⟩ := err_nonneg ha hg C
  refine (hf.seed_bulk ht hs).trans ((mul_le_mul_right hu _).trans ?_)
  rw [mul_add, mul_left_comm (ENNReal.ofReal (ρ A ^ 3)) (ENNReal.ofReal (amplification A G)),
    ENNReal.ofReal_add he he', firstError, ENNReal.ofReal_mul (pow_pos (ρ_pos ha) 3).le,
    secondError, ENNReal.ofReal_mul (amp_pos A hg).le, add_assoc]
  apply add_le_add_right
  rw [add_comm, ← mul_add]
  exact mul_le_mul_right (hf.trace_upper ht) _

theorem cancel_errors {e m : ℝ} {w : ℝ≥0∞} (hm : 0 ≤ m) (he : e ≤ m / 2)
    (h : ENNReal.ofReal m ≤ ENNReal.ofReal e + w) : ENNReal.ofReal (m / 2) ≤ w := by
  have hp : 0 ≤ m / 2 := by positivity
  apply (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := m / 2))).mp
  rw [← ENNReal.ofReal_add hp hp, add_halves]
  exact h.trans (add_le_add_left (ENNReal.ofReal_le_ofReal he) _)

theorem Frame.slice_lower (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hs : P.Seeded A u) (hg : 0 < G) (hr : Radial G) (hc : 2 * cost C G ≤ A) :
    ENNReal.ofReal (seedCost A / 2) ≤
      ENNReal.ofReal (amplification A G) * enstrophy u (P.targetBall A) t :=
  cancel_errors (seedCost_pos hf.large.two).le (absorb_errors hf.large.two hg hc)
    (hf.compare ht hs hg hr)

theorem Frame.mass_lower (hf : Frame A c C u p P I) (hs : P.Seeded A u)
    (hg : 0 < G) (hr : Radial G) (hc : 2 * cost C G ≤ A) :
    ENNReal.ofReal (seedCost A / 2 * (c / A ^ 15 / 2)) ≤
      ENNReal.ofReal (amplification A G) * ballMass u P A I := by
  have h₀ := seedCost_pos hf.large.two
  have hv : ENNReal.ofReal (c / A ^ 15 / 2) ≤ volume I.latter := by
    rw [Epoch.latter, Real.volume_Icc, sub_sub_cancel]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hf.epoch.2.1 zero_le_two)
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right hv _).trans ?_
  rw [← setLIntegral_const, ballMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Icc (fun _ ht ↦ hf.slice_lower ht hs hg hr hc)

end DoubleExp.Lower
