module

public import DoubleExp.Smallness.Oscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute choices in the scale iteration

The two input constants for the velocity and pressure need not be the same.
Choose θ before ε. The first and the improved pressure recursions use this
same θ. All estimates are stable at E=0, with no division by the solution size.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Real Filter
open scoped ENNReal Topology

def slow (r : ℝ) := r ^ (3 / 4 : ℝ)
def fast (r : ℝ) := r ^ (3 / 2 : ℝ)

structure Ratios (L C θ ε : ℝ) : Prop where
  velocity : 0 < L
  pressure : 0 < C
  pos : 0 < θ
  small : θ < 1 / 4
  threshold : 0 < ε
  unit : ε ≤ 1
  linear : L * θ + C * θ ^ (5 / 3 : ℝ) ≤ slow θ / 2
  improved : C * θ ^ (5 / 3 : ℝ) ≤ fast θ / 2
  nonlinear : L * θ ^ (-(2 / 3 : ℝ)) * ε ^ (1 / 11 : ℝ) + C * θ ^ (-(4 / 3 : ℝ)) * ε ≤
    slow θ / 2

variable {L C θ ε E r : ℝ}

theorem slow_pos (hr : 0 < r) : 0 < slow r := rpow_pos_of_pos hr _
theorem fast_pos (hr : 0 < r) : 0 < fast r := rpow_pos_of_pos hr _
theorem slow_mul (ht : 0 < θ) (hr : 0 < r) : slow (θ * r) = slow θ * slow r :=
  mul_rpow ht.le hr.le
theorem fast_mul (ht : 0 < θ) (hr : 0 < r) : fast (θ * r) = fast θ * fast r :=
  mul_rpow ht.le hr.le
theorem slow_square (hr : 0 < r) : slow r ^ 2 = fast r := by
  rw [slow, fast, ← rpow_mul_natCast hr.le]
  norm_num

theorem tiny_power {a : ℝ} (ha : 0 < a) : Tendsto (fun t : ℝ ↦ t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have he := (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [Real.zero_rpow ha.ne'] using he

theorem choose_ratio (L C : ℝ) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 4 ∧
    L * θ + C * θ ^ (5 / 3 : ℝ) ≤ slow θ / 2 ∧ C * θ ^ (5 / 3 : ℝ) ≤ fast θ / 2 := by
  have h₁ := ((tiny_power (by norm_num : (0 : ℝ) < 1 / 4)).const_mul L).add
    ((tiny_power (by norm_num : (0 : ℝ) < 11 / 12)).const_mul C)
  have h₂ := (tiny_power (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₃ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have ha' := h₁.eventually (gt_mem_nhds (by norm_num : L * 0 + C * 0 < 1 / 2))
  have hb' := h₂.eventually (gt_mem_nhds (by norm_num : C * 0 < 1 / 2))
  obtain ⟨θ, ht, hl, ha, hb⟩ := (h₀.and (h₃.and (ha'.and hb'))).exists
  refine ⟨θ, ht, hl, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ha.le (slow_pos ht).le
    rw [add_mul, mul_assoc L, mul_assoc C, slow, ← rpow_add ht, ← rpow_add ht] at h
    norm_num at h
    unfold slow
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right hb.le (fast_pos ht).le
    rw [mul_assoc C, fast, ← rpow_add ht] at h
    norm_num at h
    unfold fast
    linarith only [h]

theorem ratios (hL : 0 < L) (hC : 0 < C) : ∃ θ ε, Ratios L C θ ε := by
  obtain ⟨θ, ht, hl, ha, hb⟩ := choose_ratio L C
  let U := L * θ ^ (-(2 / 3 : ℝ))
  let V := C * θ ^ (-(4 / 3 : ℝ))
  have he := ((tiny_power (by norm_num : (0 : ℝ) < 1 / 11)).const_mul U).add
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul V)
  have hp : U * 0 + V * 0 < slow θ / 2 := by simpa using half_pos (slow_pos ht)
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, hε, h₁, h₂⟩ := (h₀.and (hu.and (he.eventually (gt_mem_nhds hp)))).exists
  exact ⟨θ, ε, hL, hC, ht, hl, hε, h₁.le, ha, hb, h₂.le⟩

theorem Ratios.step (h : Ratios L C θ ε) (hE : 0 ≤ E) (he : E ≤ ε) :
    L * (θ * E + θ ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ)) +
      (C * θ ^ (-(4 / 3 : ℝ)) * E ^ 2 + C * θ ^ (5 / 3 : ℝ) * E) ≤ slow θ * E := by
  have ht := h.pos
  have hL := h.velocity
  have hC := h.pressure
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE he (by norm_num : (0 : ℝ) ≤ 1 / 11))
    (by positivity : 0 ≤ L * θ ^ (-(2 / 3 : ℝ)))
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * θ ^ (-(4 / 3 : ℝ)))
  have hn := mul_le_mul_of_nonneg_right ((add_le_add h₁ h₂).trans h.nonlinear) hE
  have hl := mul_le_mul_of_nonneg_right h.linear hE
  rw [show E ^ (12 / 11 : ℝ) = E ^ (1 / 11 : ℝ) * E by
    rw [← Real.rpow_add_one' hE (by norm_num)]; norm_num]
  linarith only [hn, hl]

end DoubleExp.Smallness
