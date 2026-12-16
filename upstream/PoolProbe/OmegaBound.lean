module

public import PoolProbe.OmegaGain
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From local dissipation to a linear pointwise bound for vorticity -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Conj Conj.Cut Energy Real
open scoped ENNReal NNReal

variable {u : Velocity} {p : Pressure} {E C : ℝ}

theorem omega_sq (u : Velocity) (z : SpaceTime) : ‖curl u z‖ ^ 2 ≤ 2 * gradSq u z := by
  simp only [gradSq, curl, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp
  linarith only [sq_nonneg (dx 1 u z 2 + dx 2 u z 1), sq_nonneg (dx 2 u z 0 + dx 0 u z 2),
    sq_nonneg (dx 0 u z 1 + dx 1 u z 0), sq_nonneg (dx 0 u z 0), sq_nonneg (dx 1 u z 1),
    sq_nonneg (dx 2 u z 2)]

theorem omega_continuous (hu : Smooth univ u) : Continuous (curl u) := by
  have h := omega_smooth hu
  rw [Smooth, strip, univ_prod_univ] at h
  exact (contDiffOn_univ.mp h).continuous

theorem omega_initial (hu : Smooth univ u) (h : Budget u E C) (hc : 0 < C) (hn : 0 ≤ E) :
    omegaNorm u 2 (1 / 2) ≤ ENNReal.ofReal (√(2 * C)) * ENNReal.ofReal E := by
  have hm := (omega_continuous hu).aestronglyMeasurable (μ := volume.restrict (Q (1 / 2)))
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hm
  norm_num [ENNReal.rpow_ofNat] at he
  have hs : Q (1 / 2) ⊆ B radius ×ˢ innerTimes := by
    intro z hz
    exact ⟨ball_subset_ball (by norm_num [radius]) hz.1,
      (by norm_num [radius] : 0 - radius ^ 2 ≤ 0 - (1 / 2 : ℝ) ^ 2).trans hz.2.1.le, hz.2.2.le⟩
  have hg : Measurable (fun z ↦ ENNReal.ofReal (gradSq u z)) := by
    have hg := (smooth_dissipation univ_interval hu).continuousOn
    rw [strip, univ_prod_univ] at hg
    exact (continuousOn_univ.mp hg).measurable.ennreal_ofReal
  have hd : (∫⁻ z in Q (1 / 2), ENNReal.ofReal (gradSq u z)) ≤
      ENNReal.ofReal (C * E ^ 2) := by
    refine (lintegral_mono_set hs).trans ?_
    rw [show (volume : Measure SpaceTime) = volume.prod volume from rfl,
      setLIntegral_prod_symm _ hg.aemeasurable]
    exact h.loss
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_ofNat,
    ENNReal.rpow_ofNat, omegaNorm, he, mul_pow, ← ENNReal.ofReal_pow (sqrt_nonneg _),
    Real.sq_sqrt (by positivity), ← ENNReal.ofReal_pow hn,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← ENNReal.ofReal_mul hc.le]
  refine le_trans ?_ (mul_le_mul_right hd _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (omega_sq u z)

theorem omega_endpoint {r B₀ : ℝ} (hu : Smooth univ u) (hb : 0 ≤ B₀)
    (h : omegaNorm u ⊤ r ≤ ENNReal.ofReal B₀) : ∀ z ∈ Q r, ‖curl u z‖ ≤ B₀ := by
  have := DoubleExp.Pool.spacetime_haar
  have hv := (omega_continuous hu).norm
  rw [omegaNorm, eLpNorm_exponent_top (omega_continuous hu).aestronglyMeasurable] at h
  have he : (fun z ↦ min ‖curl u z‖ B₀) =ᵐ[volume.restrict (Q r)] (fun z ↦ ‖curl u z‖) := by
    filter_upwards [ae_le_eLpNormEssSup (f := curl u)] with z hz
    apply min_eq_left
    have hh := hz.trans h
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hb] at hh
  have ho : IsOpen (Q r) := isOpen_ball.prod isOpen_Ioo
  have hf := Measure.eqOn_open_of_ae_eq he ho (hv.min continuous_const).continuousOn hv.continuousOn
  intro z hz
  exact min_eq_left_iff.mp (hf hz)

theorem omega_iteration (ha : 0 ≤ C) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
    ∀ {u : Velocity} {p : Pressure}, Core u p → (∀ z ∈ Q (1 / 2), ‖u z‖ ≤ C) →
      omegaNorm u ⊤ (13 / 32) ≤ D * omegaNorm u 2 (1 / 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := vorticity_exponents
  obtain ⟨D₁, hd₁, H₁⟩ := omega_gain (by norm_num : (0 : ℝ) < 15 / 32)
    (by norm_num : (15 / 32 : ℝ) < 1 / 2) (by norm_num) ha (by norm_num) h₁
  obtain ⟨D₂, hd₂, H₂⟩ := omega_gain (by norm_num : (0 : ℝ) < 14 / 32)
    (by norm_num : (14 / 32 : ℝ) < 15 / 32) (by norm_num) ha (by norm_num) h₂
  obtain ⟨D₃, hd₃, H₃⟩ := omega_gain (by norm_num : (0 : ℝ) < 13 / 32)
    (by norm_num : (13 / 32 : ℝ) < 14 / 32) (by norm_num) ha le_top h₃
  refine ⟨D₃ * (D₂ * D₁), ENNReal.mul_ne_top hd₃ (ENNReal.mul_ne_top hd₂ hd₁), ?_⟩
  intro u p h hv
  have hs {r : ℝ} (hr : 0 < r) (hl : r ≤ 1 / 2) : Q r ⊆ Q (1 / 2) := fun _ hz ↦
    ⟨ball_subset_ball hl hz.1, (sub_le_sub_left (pow_le_pow_left₀ hr.le hl 2) 0).trans_lt hz.2.1,
      hz.2.2⟩
  have hv₂ := H₂ h (fun z hz ↦ hv z (hs (by norm_num) (by norm_num) hz))
  have hv₃ := H₃ h (fun z hz ↦ hv z (hs (by norm_num) (by norm_num) hz))
  rw [mul_assoc, mul_assoc]
  exact hv₃.trans (mul_le_mul_right (hv₂.trans (mul_le_mul_right (H₁ h hv) _)) _)

theorem omega_linear : ∃ ε D : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < D ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ z ∈ Q (3 / 8),
        ‖u z‖ + ‖curl u z‖ ≤ D * E := by
  obtain ⟨ε, A, hε, hε', ha, hspeed⟩ := half_speed
  obtain ⟨K, hk, henergy⟩ := energy_budget
  obtain ⟨B₀, hb, hg⟩ := omega_iteration ha.le
  let L := B₀.toReal * √(2 * K)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨ε, A + L, hε, hε', by positivity, ?_⟩
  intro u p E h hn he hy z hz
  have hu := hspeed h.solves hn he hy
  have hv := hg h (fun w hw ↦ (hu w hw).trans (mul_le_of_le_one_right ha.le (he.trans hε')))
  have hi := omega_initial h.vel (henergy (h.control hn (he.trans hε') hy)) hk hn
  have hw : omegaNorm u ⊤ (13 / 32) ≤ ENNReal.ofReal (L * E) := by
    refine (hv.trans (mul_le_mul_right hi _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hl, show L = B₀.toReal * √(2 * K) by rfl,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb, mul_assoc]
  have hs {r : ℝ} (hr : 3 / 8 ≤ r) : z ∈ Q r :=
    ⟨ball_subset_ball hr hz.1, (sub_le_sub_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 8) hr 2) 0).trans_lt hz.2.1, hz.2.2⟩
  rw [add_mul]
  exact add_le_add (hu z (hs (by norm_num)))
    (omega_endpoint h.vel (by positivity) hw z (hs (by norm_num)))

end DoubleExp.Pool.HeatKernel
