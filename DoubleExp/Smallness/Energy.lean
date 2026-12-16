module

public import DoubleExp.Smallness.Flux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform interior kinetic and dissipation estimates on Q₁₅/₁₆

Integrate the local identity, comparing the work to its spacetime norm on the
open unit cylinder. At the top the stored energy is nonnegative. Both bounds
are quadratic in the actual unit size, including when that size is zero.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Energy Spatial
open scoped ENNReal

def innerTimes := Icc (0 - radius ^ 2) 0

structure Budget (u : Velocity) (E C : ℝ) : Prop where
  kinetic : ∀ t ∈ innerTimes, Spatial.kinetic u (B radius) t ≤ ENNReal.ofReal (C * E ^ 2)
  loss : (∫⁻ t in innerTimes, dissipation u (B radius) t) ≤ ENNReal.ofReal (C * E ^ 2)

variable {u : Velocity} {p : Pressure} {E K C s : ℝ}

theorem inner_sub : innerTimes ⊆ epoch := by
  intro t ht
  exact ⟨le_trans (by norm_num [radius]) ht.1, ht.2⟩

theorem unit_integral (F : SpaceTime → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in Q 1, F z) = ∫⁻ t in Ioo (-1 : ℝ) 0, ∫⁻ y in B 1, F (y, t) := by
  rw [unit_Q, show (volume : Measure SpaceTime) = volume.prod volume from rfl,
    setLIntegral_prod_symm F hF.aemeasurable]

theorem work_total (h : Core u p) (hs : s ∈ epoch) :
    ‖∫ t in Icc (-1 : ℝ) s, total (work univ ψ u p) t‖ₑ ≤ ∫⁻ z in Q 1, ‖work univ ψ u p z‖ₑ := by
  let W := work univ ψ u p
  have hw := (test_work univ_interval ψ_valid.toTest h.vel h.pres).smooth.continuousOn
  have hc : Continuous W := continuousOn_univ.mp (by simpa only [strip, univ_prod_univ] using hw)
  rw [integral_Icc_eq_integral_Ioo,
    unit_integral (fun z ↦ ‖work univ ψ u p z‖ₑ) (continuous_eNorm.comp hc).measurable]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (lintegral_mono ?_).trans (lintegral_mono_set (Ioo_subset_Ioo le_rfl hs.2))
  intro t
  have he : total W t = ∫ y in B 1, W (y, t) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ work_outer u p hx t).symm
  change ‖total W t‖ₑ ≤ _
  rw [he]
  exact eNorm_integral_le_lintegral_eNorm _

theorem stored_pos (u : Velocity) (t : ℝ) : 0 ≤ total (stored ψ u) t :=
  integral_nonneg fun _ ↦ mul_nonneg (ψ_range _).1 (sq_nonneg _)

theorem loss_pos (u : Velocity) (t : ℝ) : 0 ≤ total (loss ψ u) t :=
  integral_nonneg fun _ ↦ mul_nonneg (ψ_range _).1 (gradSq_nonneg _ _)

theorem loss_integral_pos (u : Velocity) (s : ℝ) : 0 ≤ ∫ t in Icc (-1 : ℝ) s, total (loss ψ u) t :=
  integral_nonneg (loss_pos u)

theorem Controlled.energy (h : Controlled E u p) (hk : TestBound K) (hs : s ∈ epoch) :
    total (stored ψ u) s + 2 * (∫ t in Icc (-1 : ℝ) s, total (loss ψ u) t) ≤
      energyCost K * E ^ 2 := by
  have h₀ : total (stored ψ u) (-1) = 0 := by simp [stored, total, ψ_zero]
  rw [h.integrated ψ_valid hs, h₀, zero_add]
  have he := (work_total h.toCore hs).trans (h.work_bound hk)
  have hh := energyCost_pos hk
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  exact (le_abs_self _).trans he

theorem weighted_inner {g : ScalarField} (hg : Smooth univ g) (hs : s ∈ innerTimes)
    (hn : ∀ z, 0 ≤ g z) :
    (∫⁻ x in B radius, ENNReal.ofReal (g (x, s))) ≤ ENNReal.ofReal (total (ψ * g) s) := by
  have hi := (test_mul ψ_valid.toTest hg).integrable (mem_univ s)
  rw [total, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ mul_nonneg (ψ_range _).1 (hn _))]
  refine le_trans ?_ (setLIntegral_le_lintegral (B radius) _)
  exact (setLIntegral_congr_fun (show MeasurableSet (B radius) from measurableSet_ball)
    fun x hx ↦ by rw [Pi.mul_apply, ψ_one (z := (x, s)) ⟨ball_subset_closedBall hx, hs⟩,
      one_mul]).le

theorem Controlled.kinetic (h : Controlled E u p) (hk : TestBound K) (hs : s ∈ innerTimes) :
    Spatial.kinetic u (B radius) s ≤ ENNReal.ofReal (energyCost K * E ^ 2) := by
  refine (weighted_inner (smooth_speed h.vel) hs (fun _ ↦ sq_nonneg _)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change total (stored ψ u) s ≤ _
  linarith only [h.energy hk (inner_sub hs), loss_integral_pos u s]

theorem Controlled.dissipation (h : Controlled E u p) (hk : TestBound K) :
    (∫⁻ t in innerTimes, Energy.dissipation u (B radius) t) ≤
      ENNReal.ofReal (energyCost K * E ^ 2) := by
  have hi : IntegrableOn (total (loss ψ u)) epoch volume :=
    ((total_continuous univ_interval (test_loss univ_interval ψ_valid.toTest h.vel)).mono
      (subset_univ epoch)).integrableOn_Icc
  have hm : MeasurableSet innerTimes := measurableSet_Icc
  have he : (∫ t in epoch, total (loss ψ u) t) ≤ energyCost K * E ^ 2 := by
    unfold epoch
    linarith only [h.energy hk (show (0 : ℝ) ∈ epoch from ⟨by norm_num, le_rfl⟩),
      stored_pos u 0, loss_integral_pos u 0]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (loss_pos u))]
  refine le_trans ?_ (lintegral_mono_set inner_sub)
  exact setLIntegral_mono' hm fun _ ht ↦ weighted_inner
    (smooth_dissipation univ_interval h.vel) ht (gradSq_nonneg u)

theorem energy_budget : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → Budget u E C := by
  obtain ⟨K, hk⟩ := test_bound
  exact ⟨energyCost K, energyCost_pos hk, fun {_ _ _} h ↦
    ⟨fun _ ht ↦ h.kinetic hk ht, h.dissipation hk⟩⟩

end DoubleExp.Smallness
