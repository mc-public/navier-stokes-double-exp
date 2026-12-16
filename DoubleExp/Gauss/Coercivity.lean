module

public import DoubleExp.Gauss.Temporal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the backward heat term in the inner region of Lemma 4.2

The loss from the Hessian is paid only on the active coordinates. The nonnegative
surplus of the transverse energy can then be dropped. All numerical factors below are
independent of the dimension of the range and of the choice of spatial geometry.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open Set Real Conj.Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : SpaceTime → E} {σ r s : ℝ} {p : SpaceTime}

def bulk (m : Geometry) (r σ : ℝ) (V : SpaceTime → E) : SpaceTime → ℝ :=
  Conj.Mode.second.bulk times (phase m r σ) V (multiplier σ) (rate σ)

def density (m : Geometry) (r σ : ℝ) (V : SpaceTime → E) : SpaceTime → ℝ :=
  Conj.Mode.second.density times (phase m r σ) V

theorem density_eq (m : Geometry) (r : ℝ) (hσ : 0 < σ) (V : SpaceTime → E)
    (hp : p ∈ strip times) : density m r σ V p =
      exp (phase m r σ p) * (gradSq V p + potential r σ p.2 / 2 * ‖V p‖ ^ 2) := by
  simp only [density, Conj.Mode.density, phase_F m r hσ hp]

theorem bulk_eq (m : Geometry) (r : ℝ) (hσ : 0 < σ) (V : SpaceTime → E)
    (hp : p ∈ strip times) : bulk m r σ V p = exp (phase m r σ p) *
      (z σ p.2 / Z σ * gradSq V p + multiplier σ p.2 / z σ p.2 * (gradSq V p - activeGrad m V p) +
        α r * z σ p.2 / Z σ ^ 2 * ‖V p‖ ^ 2 -
        multiplier σ p.2 / 2 * ‖backwardHeat times V p‖ ^ 2) := by
  simp only [bulk, Conj.Mode.bulk, Conj.Mode.density, Conj.Mode.exchange, Conj.heatCost,
    phase_F m r hσ hp, heat_F m r hσ hp, hessian_term]
  rw [← potential_identity r hσ hp.2, ← gradient_identity hσ hp.2]
  ring

theorem coefficient_bounds (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hs : s ∈ times) :
    z σ s / 500 ≤ z σ s / Z σ ∧ z σ s / 500 ≤ α r * z σ s / Z σ ^ 2 := by
  have hz := z_pos hσ hs
  have hZ := Z_pos hσ
  have hu := Z_le h₁
  constructor
  · exact div_le_div_of_nonneg_left hz.le hZ (by linarith)
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 500) (by positivity), mul_right_comm (α r)]
    have hd : Z σ ^ 2 ≤ α r * 500 := by nlinarith [alpha_ge hr]
    exact (mul_le_mul_of_nonneg_left hd hz.le).trans_eq (mul_comm _ _)

theorem main_term (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    (V : SpaceTime → E) (hp : p ∈ strip times) :
    exp (phase m r σ p) * (z σ p.2 / 500 * energy V p -
      multiplier σ p.2 / 2 * ‖backwardHeat times V p‖ ^ 2) ≤ bulk m r σ V p := by
  rw [bulk_eq m r hσ V hp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h₀ := (multiplier_bounds hσ hp.2).1
  obtain ⟨hg, hv⟩ := coefficient_bounds hr hσ h₁ hp.2
  have ht := mul_nonneg (div_nonneg h₀ (z_pos hσ hp.2).le) (sub_nonneg.mpr (activeGrad_le m V p))
  rw [energy]
  linarith only [ht, mul_le_mul_of_nonneg_right hg (gradSq_nonneg V p),
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖V p‖)]

theorem heat_small (hσ : 0 < σ) (hp : p ∈ strip times)
    (he : ‖backwardHeat times V p‖ ≤ 1 / 1000 * (‖V p‖ + √(gradSq V p))) :
    multiplier σ p.2 / 2 * ‖backwardHeat times V p‖ ^ 2 ≤
      2 / 1000000 * z σ p.2 * energy V p := by
  have hz := z_pos hσ hp.2
  have hd := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hsq : (‖V p‖ + √(gradSq V p)) ^ 2 ≤ 2 * energy V p := by
    refine add_sq_le.trans ?_
    rw [sq_sqrt (gradSq_nonneg _ _), energy]
  rw [mul_pow] at hd
  have hh : multiplier σ p.2 / 2 ≤ z σ p.2 := by linarith [(multiplier_bounds hσ hp.2).2]
  refine (mul_le_mul hh (hd.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)))
    (sq_nonneg _) hz.le).trans_eq ?_
  ring

theorem absorb (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hp : p ∈ strip times)
    (he : ‖backwardHeat times V p‖ ≤ 1 / 1000 * (‖V p‖ + √(gradSq V p))) :
    exp (phase m r σ p) * (z σ p.2 / 1000 * energy V p) ≤ bulk m r σ V p := by
  refine le_trans ?_ (main_term m hr hσ h₁ V hp)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [heat_small hσ hp he, mul_nonneg (z_pos hσ hp.2).le (energy_nonneg V p)]

theorem absorb_local (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    {ψ : Space → ℝ} (hψ : ψ =ᶠ[nhds p.1] 1) (hp : p ∈ strip times)
    (he : ‖backwardHeat times V p‖ ≤ 1 / 1000 * (‖V p‖ + √(gradSq V p))) :
    exp (phase m r σ p) * (z σ p.2 / 1000 * energy V p) ≤ bulk m r σ (localize ψ V) p := by
  obtain ⟨hv, hd, ht⟩ := localize_same (z := p) V hψ
  have hg : gradSq (localize ψ V) p = gradSq V p := by simp only [gradSq, hd]
  have hl : energy (localize ψ V) p = energy V p := by rw [energy, energy, hv, hg]
  rw [← hl]
  apply absorb m hr hσ h₁ hp
  rwa [hv, ht, hg]

theorem outer_cost (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    {ψ : Space → ℝ} {K : ℝ} (hψ : Localization (m.region r) ψ K)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (m.region r ×ˢ times)) (hp : p ∈ m.region r ×ˢ times)
    (he : ‖backwardHeat times V p‖ ≤ 1 / 1000 * (‖V p‖ + √(gradSq V p))) :
    -(exp (phase m r σ p) * (101 * cost K (1 / 1000) * energy V p)) ≤
      bulk m r σ (localize ψ V) p := by
  have hs : p ∈ strip times := ⟨mem_univ _, hp.2⟩
  refine le_trans ?_ (main_term m hr hσ h₁ _ hs)
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hz := z_pos hσ hp.2
  have hh : multiplier σ p.2 / 2 ≤ 101 := by
    linarith [(multiplier_bounds hσ hp.2).2, z_le σ hp.2, Z_le h₁]
  have hq := local_envelope hψ time_ok (region_open m r) hv hp he
  have hu := (le_add_of_nonneg_left (energy_nonneg _ _)).trans hq
  have hc := mul_le_mul hh hu (sq_nonneg _) (by norm_num)
  linarith only [hc, mul_nonneg hz.le (energy_nonneg (localize ψ V) p)]

end DoubleExp.Gauss
