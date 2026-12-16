module

public import PoolProbe.GradientPair
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption with a vanishing dependence on the provisional gradient bound

The auxiliary model is smooth on the compact closure. A finite bound there
need not be uniform in the solution: after `n` steps its coefficient is
`2^(-n)`. This argument is applied only to the auxiliary fields.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Filter Smallness Conj Conj.Cut
open scoped Topology ENNReal

def MarginBound (Z : SpaceTime → ℝ) (M : ℝ) : Prop :=
  ∀ r : ℝ, 1 / 4 ≤ r → r < 3 / 8 → ∀ z ∈ Q r, (3 / 8 - r) * Z z ≤ M

variable {Z : SpaceTime → ℝ} {A M : ℝ} {u : Velocity} {p : Pressure}

theorem margin_improve (hs : JointStep Z A) (hm : 0 ≤ M) (h : MarginBound Z M) :
    MarginBound Z (2 * A + M / 2) := by
  intro r hr hu z hz
  let R := (r + 3 / 8) / 2
  have hl : r < R := by unfold R; linarith
  have ht : R < 3 / 8 := by unfold R; linarith
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr hl
  have he (w : SpaceTime) (hw : w ∈ Q R) : Z w ≤ M / (3 / 8 - R) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact h R (hr.trans hl.le) ht w hw
  have hb := hs hr hl ht.le (div_nonneg hm hp.le) he z hz
  refine (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.le)).trans_eq ?_
  have ha : 3 / 8 - r = 2 * (R - r) := by unfold R; ring
  have hv : 3 / 8 - R = R - r := by unfold R; ring
  rw [ha, hv]
  field_simp
  ring

theorem joint_absorb (hs : JointStep Z A) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (h : ∀ z ∈ Q (3 / 8), Z z ≤ M) : ∀ z ∈ Q (1 / 4), Z z ≤ 32 * A := by
  have he (n : ℕ) : MarginBound Z (4 * A + (1 / 2 : ℝ) ^ n * M) := by
    induction n with
    | zero =>
      intro r hr hu z hz
      have hv := h z (sub_three_eighths (by linarith) hu.le hz)
      refine (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu.le)).trans ?_
      rw [pow_zero, one_mul]
      exact (mul_le_of_le_one_left hm (by linarith : 3 / 8 - r ≤ 1)).trans
        (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      rw [show 4 * A + (1 / 2 : ℝ) ^ (n + 1) * M =
        2 * A + (4 * A + (1 / 2 : ℝ) ^ n * M) / 2 by rw [pow_succ]; ring]
      exact margin_improve hs (by positivity) ih
  intro z hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hl : Tendsto (fun n : ℕ ↦ 4 * A + (1 / 2 : ℝ) ^ n * M) atTop (𝓝 (4 * A)) := by
    simpa only [zero_mul, add_zero] using (ht.mul_const M).const_add (4 * A)
  have hw := le_of_tendsto_of_tendsto' tendsto_const_nhds hl
    (fun n ↦ he n (1 / 4) le_rfl (by norm_num) z hz)
  linarith only [hw]

theorem joint_finite (hu : Smooth univ u) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Q (3 / 8), joint u z ≤ M := by
  have hc : ContinuousOn (joint u) (strip univ) :=
    (grad_continuous isOpen_univ univ_interval.unique hu).add
      (grad_continuous isOpen_univ univ_interval.unique (omega_smooth hu))
  obtain ⟨M, hm⟩ := chamber_compact.exists_bound_of_continuousOn (hc.mono (fun z _ ↦ whole z))
  refine ⟨|M|, abs_nonneg _, fun z hz ↦ (le_abs_self _).trans ?_⟩
  have hs := Q_sub (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) hz
  exact (hm z (open_in_box 0 0 1 hs)).trans (le_abs_self M)

theorem four_terms : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ z ∈ Q (1 / 4), scaledSize u 1 z ≤ C * E := by
  obtain ⟨ε, D, hε, he, hd, hω⟩ := omega_linear
  obtain ⟨K, hk, hs⟩ := joint_step hd
  refine ⟨ε, D + 32 * K, hε, by positivity, ?_⟩
  intro u p E h hn ht hy z hz
  have hb := hω h hn ht hy
  obtain ⟨M, hm, hM⟩ := joint_finite h.vel
  have hg := joint_absorb (hs h hn (ht.trans he) hb) (mul_nonneg hk.le hn) hm hM z hz
  have hv := hb z (sub_three_eighths (by norm_num) (by norm_num) hz)
  unfold joint at hg
  unfold scaledSize
  linarith only [hg, hv]

end DoubleExp.Pool.HeatKernel
