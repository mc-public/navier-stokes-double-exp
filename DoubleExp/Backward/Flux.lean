module

public import DoubleExp.Energy.Flux
public import DoubleExp.Energy.Window
public import DoubleExp.Backward.Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy propagation throughout the normalized unit time interval

The flux bound holds a.e. in time, but the resulting kinetic bound holds for every
time, including both endpoints. The pressure estimate remains an explicit input.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Backward

open Set Metric Real MeasureTheory Conj Spatial Energy
open scoped ENNReal

def fluxCost (K C : ℝ) := K * volumeFactor + 3 * K * Stopping.cost C
def bump (B : ℝ) := Energy.test (2 * D B)

structure Budget (u : Velocity) (B M : ℝ) : Prop where
  stored : ∀ t ∈ times, kinetic u (ball 0 (D B)) t ≤ ENNReal.ofReal (M / B ^ 2)
  dissipated : (∫⁻ t in times, dissipation u (ball 0 (D B)) t) ≤ ENNReal.ofReal (M / B ^ 2)

variable {B K C M t : ℝ} {v : Velocity} {p : Pressure}

theorem Trial.pressure_smooth (h : Trial B v p) : Smooth times p :=
  (h.solution (-1) 0 (by norm_num) Subset.rfl).2.1.1

theorem Trial.solves (h : Trial B v p) : SolvesOn v p times :=
  (h.solution (-1) 0 (by norm_num) Subset.rfl).2.2

theorem Trial.radius_pos (h : Trial B v p) : 0 < 2 * D B := mul_pos zero_lt_two h.small_pos

theorem Trial.cutoff (h : Trial B v p) : Test times (bump B) := test_valid h.radius_pos _

theorem fluxCost_pos (hk : Bounds K) (hc : 0 < C) : 0 < fluxCost K C := by
  have h₁ := hk.pos
  have h₂ := Stopping.cost_pos hc
  have h₃ := volumeFactor_pos
  unfold fluxCost
  positivity

theorem absorb (hB : 2 ≤ B) (hk : Bounds K) (hc : 0 < C) :
    K / (2 * D B) ^ 2 * (B ^ 2 * (2 * D B * volumeFactor)) +
      3 * (K / (2 * D B)) * (Stopping.cost C * B ^ 3) ≤ fluxCost K C / B ^ 2 := by
  have hp : 0 < B := by linarith
  have h₁ := hk.pos
  have h₂ := Stopping.cost_pos hc
  have h₃ := volumeFactor_pos
  have hm := mul_le_mul_of_nonneg_left hB h₃.le
  have hn := mul_pos hp h₂
  unfold D fluxCost
  field_simp
  linarith only [hm, hn, h₃]

theorem Trial.flux_bound (h : Trial B v p) (hk : Bounds K) (hc : 0 < C) (ht : t ∈ times)
    (hp : eLpNorm (fun x ↦ p (x, t)) (3 / 2) volume ≤
      ENNReal.ofReal C * sliceNorm v (2 * (3 / 2)) t ^ 2) :
    |total (flux (bump B) v p) t| ≤ fluxCost K C / B ^ 2 := by
  have h₁ := h.kinetic ht h.radius_pos
  have h₂ := Stopping.density_bound h.large hc h.smooth h.pressure_smooth ht (h.critical _ ht) hp
  have he := (flux_integral hk h.radius_pos h.smooth ht p).trans
    (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _))
  have hB := h.pos
  have hd := h.small_pos
  have hK := hk.pos
  have hv := volumeFactor_pos
  have hC := Stopping.cost_pos hc
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K / (2 * D B) ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * (K / (2 * D B))),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  have hb := he.trans (ENNReal.ofReal_le_ofReal (absorb h.large hk hc))
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff
    (div_nonneg (fluxCost_pos hk hc).le (sq_nonneg _))] at hb
  exact hb

theorem uniform_flux (pressure : PressureBound (3 / 2)) : ∃ F : ℝ, 0 < F ∧
    ∀ {B : ℝ} {v : Velocity} {p : Pressure}, Trial B v p →
      ∀ᵐ t ∂volume.restrict times, |total (flux (bump B) v p) t| ≤ F / B ^ 2 := by
  obtain ⟨K, hk⟩ := Energy.bounds
  obtain ⟨C, hc, he⟩ := pressure
  refine ⟨fluxCost K C, fluxCost_pos hk hc, ?_⟩
  intro B v p h
  filter_upwards [ae_restrict_mem (show MeasurableSet times from measurableSet_Icc),
    he (-1) 0 v p (by norm_num) h.solution] with s hs hp
  exact h.flux_bound hk hc hs hp

theorem Trial.flux_time (h : Trial B v p) (hm : 0 < M)
    (hf : ∀ᵐ s ∂volume.restrict times, |total (flux (bump B) v p) s| ≤ M / B ^ 2)
    (ht : t ∈ times) : (∫ s in Icc (-1) t, total (flux (bump B) v p) s) ≤ M / B ^ 2 := by
  have hi : Icc (-1) t ⊆ times := Icc_subset_Icc le_rfl ht.2
  have hu := ae_restrict_of_ae_restrict_of_subset hi hf
  have hc := (total_continuous times_ok (test_flux times_ok h.cutoff h.smooth
    h.pressure_smooth)).mono hi
  have hh : IntegrableOn (fun _ : ℝ ↦ M / B ^ 2) (Icc (-1) t) volume := integrableOn_const (by simp)
  refine (integral_mono_ae hc.integrableOn_Icc hh
    (hu.mono fun _ hs ↦ (le_abs_self _).trans hs)).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (max_le (by linarith [ht.2]) zero_le_one)

theorem Trial.integrated (h : Trial B v p) (ht : t ∈ times) :
    total (stored (bump B) v) t + 2 * (∫ s in Icc (-1) t, total (loss (bump B) v) s) =
      total (stored (bump B) v) (-1) + ∫ s in Icc (-1) t, total (flux (bump B) v p) s :=
  static_balance times_ok h.cutoff h.smooth h.pressure_smooth h.solves ht.1
    (Icc_subset_Icc le_rfl ht.2)

theorem Trial.to_budget (h : Trial B v p) (hm : 0 < M) (he : ∀ t ∈ times,
    total (stored (bump B) v) t + 2 * (∫ s in Icc (-1) t, total (loss (bump B) v) s) ≤
      M / B ^ 2) : Budget v B M := by
  have hr : 2 * D B / 2 = D B := by ring
  constructor
  · intro s hs
    have hu := kinetic_lower h.radius_pos hs h.smooth
    rw [hr] at hu
    refine hu.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (he s hs)))
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two
      (integral_nonneg fun _ ↦ loss_nonneg _ _ _))
  · have hu := dissipation_lower (by norm_num : (-1 : ℝ) < 0) h.radius_pos h.smooth
    rw [hr] at hu
    refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change (∫ t in Icc (-1) 0, total (loss (bump B) v) t) ≤ M / B ^ 2
    have hd : 0 ≤ total (stored (bump B) v) 0 := stored_nonneg _ _ _
    have hq : 0 ≤ M / B ^ 2 := by positivity
    linarith only [he 0 (right_mem_Icc.mpr (by norm_num)), hd, hq]

theorem energy_budget (pressure : PressureBound (3 / 2)) : ∃ M : ℝ, 0 < M ∧
    ∀ {B : ℝ} {v : Velocity} {p : Pressure}, Trial B v p → Budget v B M := by
  obtain ⟨I, hi, hinit⟩ := initial_energy
  obtain ⟨F, hf, hflux⟩ := uniform_flux pressure
  refine ⟨I + F, add_pos hi hf, ?_⟩
  intro B v p h
  have he := (kinetic_upper h.radius_pos initial_mem h.smooth).trans (hinit h)
  have hi' : total (stored (bump B) v) (-1) ≤ I / B ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  apply h.to_budget (add_pos hi hf)
  intro t ht
  rw [h.integrated ht, add_div]
  exact add_le_add hi' (h.flux_time hf (hflux h) ht)

end DoubleExp.Backward
