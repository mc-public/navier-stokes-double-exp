module

public import DoubleExp.Backward.Flux
public import DoubleExp.Energy.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic space-time mass on the half ball in the normalized backward test

The velocity bound in time is used once, on an L² factor. All remaining terms
are quadratic, and the bound is integrated on the whole unit time interval.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Backward

open MeasureTheory Set Metric Real Conj Spatial Energy
open scoped ENNReal

def halfBall (B : ℝ) := ball (0 : Space) (D B / 2)
def cubic (v : Velocity) (B t : ℝ) := ∫⁻ y in halfBall B, ENNReal.ofReal (‖v (y, t)‖ ^ 3)
def sobFactor : ℝ := (sobolevConstant : ℝ) ^ 2 * 4
def cubeCost (M K : ℝ) := √M * (M + sobFactor * (M + K ^ 2 * M))

def SobolevAt (K : ℝ) : Prop :=
  ∀ {B t : ℝ} {v : Velocity} {p : Pressure}, Trial B v p → t ∈ times →
    six v (halfBall B) t ≤ (sobolevConstant : ℝ≥0∞) *
      (eLpNorm (fun y ↦ gradNorm v (y, t)) 2 (volume.restrict (ball 0 (D B))) +
        ENNReal.ofReal K * eLpNorm (fun y ↦ v (y, t)) 2 (volume.restrict (ball 0 (D B))))

variable {B K M s : ℝ} {v : Velocity} {p : Pressure}

theorem D_ge (hb : 2 ≤ B) : 1 ≤ D B := one_le_pow₀ (by linarith)

theorem sobolev_at : ∃ K : ℝ, 0 < K ∧ SobolevAt K := by
  obtain ⟨K, hk, he⟩ := local_sobolev
  refine ⟨K, hk, ?_⟩
  intro B t v p h ht
  have hh := he (x := 0) (v := v) times_ok ht h.small_pos
    (h.smooth.mono fun _ hz ↦ ⟨mem_univ _, hz.2⟩)
  have hu := ENNReal.ofReal_le_ofReal (div_le_self hk.le (D_ge h.large))
  exact hh.trans (mul_le_mul_right (add_le_add_right (mul_le_mul_left hu _) _) _)

theorem sob_nonneg : 0 ≤ sobFactor := by unfold sobFactor; positivity

theorem cubeCost_pos (hm : 0 < M) (K : ℝ) : 0 < cubeCost M K := by
  have := sob_nonneg
  unfold cubeCost
  positivity

theorem Trial.six_budget (h : Trial B v p) (ht : s ∈ times) (he : Budget v B M)
    (hk : 0 < K) (hK : SobolevAt K) : Spatial.six v (halfBall B) s ^ 2 ≤
    ENNReal.ofReal sobFactor * (dissipation v (ball 0 (D B)) s +
      ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (M / B ^ 2)) := by
  refine (ENNReal.pow_le_pow_left (hK h ht)).trans ?_
  rw [mul_pow, sobFactor, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, mul_assoc]
  apply mul_le_mul_right
  refine (sq_add _ _).trans ?_
  rw [mul_pow, dissipation_sq times_ok h.smooth ht, ← kinetic_sq h.smooth ht,
    ENNReal.ofReal_pow hk.le]
  exact mul_le_mul_right (add_le_add_right (mul_le_mul_right (he.stored s ht) _) _) _

theorem Trial.cubic_bound (h : Trial B v p) (ht : s ∈ times) (hm : 0 < M) (he : Budget v B M)
    (hk : 0 < K) (hK : SobolevAt K) : cubic v B s ≤
    ENNReal.ofReal (√M / B) * (ENNReal.ofReal (M / B ^ 2) +
      ENNReal.ofReal sobFactor * (dissipation v (ball 0 (D B)) s +
        ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (M / B ^ 2))) := by
  have hb := h.pos
  have hsub : halfBall B ⊆ ball (0 : Space) (D B) :=
    ball_subset_ball (by linarith [h.small_pos])
  have hsq : ENNReal.ofReal (√M / B) ^ 2 = ENNReal.ofReal (M / B ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, sq_sqrt hm.le]
  have hu : Spatial.kinetic v (halfBall B) s ≤ ENNReal.ofReal (√M / B) ^ 2 :=
    (lintegral_mono_set hsub).trans ((he.stored s ht).trans_eq hsq.symm)
  refine (cubic_slice h.smooth ht _ hu).trans ?_
  rw [hsq]
  exact mul_le_mul_right (add_le_add_right (h.six_budget ht he hk hK) _) _

theorem unit_integral (x : ℝ≥0∞) : (∫⁻ _t in times, x) = x := by
  rw [times, setLIntegral_const, Real.volume_Icc]
  norm_num

theorem combine_cost (hb : 0 < B) (hm : 0 < M) (K : ℝ) :
    ENNReal.ofReal (√M / B) * (ENNReal.ofReal (M / B ^ 2) + ENNReal.ofReal sobFactor *
      (ENNReal.ofReal (M / B ^ 2) + ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (M / B ^ 2))) =
        ENNReal.ofReal (cubeCost M K / B ^ 3) := by
  have := sob_nonneg
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul sob_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold cubeCost
  field_simp

theorem Trial.cubic_time (h : Trial B v p) (hm : 0 < M) (he : Budget v B M)
    (hk : 0 < K) (hK : SobolevAt K) :
    (∫⁻ s in times, cubic v B s) ≤ ENNReal.ofReal (cubeCost M K / B ^ 3) := by
  refine (setLIntegral_mono' (show MeasurableSet times from measurableSet_Icc)
    (fun _ ht ↦ h.cubic_bound ht hm he hk hK)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const _,
    unit_integral, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right _ measurable_const, unit_integral, ← combine_cost h.pos hm K]
  exact mul_le_mul_right (add_le_add_right (mul_le_mul_right
    (add_le_add_left he.dissipated _) _) _) _

theorem cubic_budget (pressure : PressureBound (3 / 2)) : ∃ C : ℝ, 0 < C ∧
    ∀ {B : ℝ} {v : Velocity} {p : Pressure}, Trial B v p →
      (∫⁻ t in times, cubic v B t) ≤ ENNReal.ofReal (C / B ^ 3) := by
  obtain ⟨K, hk, hK⟩ := sobolev_at
  obtain ⟨M, hm, hM⟩ := energy_budget pressure
  exact ⟨cubeCost M K, cubeCost_pos hm K, fun h ↦ h.cubic_time hm (hM h) hk hK⟩

end DoubleExp.Backward
