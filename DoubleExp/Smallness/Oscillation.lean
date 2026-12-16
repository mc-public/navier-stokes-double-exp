module

public import DoubleExp.Smallness.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pressure oscillation on all concentric inner cylinders

First subtract the value of the regular part at the spatial center. The actual
slice mean costs a factor at most two. The rough term carries U², the smooth
term Π. The cubic increment gain becomes the normalized factor θ^(5/3).
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Real Set Metric MeasureTheory Radial Scale
open scoped ENNReal

def PressureDecay : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure}, Core u p →
  ∀ {r θ : ℝ}, 0 < r → r ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
    pressureOscillation p 0 0 (θ * r) ≤
      ENNReal.ofReal (C * θ ^ (-(4 / 3 : ℝ))) * localVelocity u 0 0 r ^ 2 +
      ENNReal.ofReal (C * θ ^ (5 / 3 : ℝ)) * pressureOscillation p 0 0 r

variable {u : Velocity} {p : Pressure} {θ r K L : ℝ}

theorem Q_sub (hr : 0 < r) (hl : r ≤ 1) : Q r ⊆ Q 1 :=
  fun _ hz ↦ ⟨ball_subset_ball hl hz.1, time_subset hr hl hz.2⟩

theorem Q_inside (hr : 0 < r) (hl : r ≤ 1 / 2) : Q r ⊆ interiorDomain :=
  fun _ hz ↦ ⟨ball_subset_ball (by linarith : r ≤ 3 / 4) hz.1,
    time_subset hr (by linarith) hz.2⟩

theorem Core.rescale (h : Core u p) (hr : 0 < r) (hl : r ≤ 1) :
    Core (Scale.velocity 0 0 r u) (Scale.pressure 0 0 r p) := by
  have hs : LocalSolution u p 0 0 r := restrict_solution h.solves (Q_sub hr hl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨scaled_smooth h.velocity _ _ _ _, scaled_smooth h.pressure _ _ _ _, unit_solution hr hs⟩

theorem pressure_shift (p : Pressure) (hr : 0 < r) :
    eLpNorm (centered p 0 r) (3 / 2) (volume.restrict (Q r)) ≤
      2 * (eLpNorm (quadraticPart p) (3 / 2) (volume.restrict (Q r)) +
        eLpNorm (variation p) (3 / 2) (volume.restrict (Q r))) := by
  have he : gauge p (fun t ↦ regularPart p (0, t)) = quadraticPart p + variation p := by
    funext z
    simp only [quadraticPart, variation, gauge, Pi.add_apply, Pi.sub_apply]
    ring
  have h := gauge_bound p (fun t ↦ regularPart p (0, t)) 0 0 hr
  rw [he] at h
  exact h.trans (mul_le_mul_right (eLpNorm_add_le q_ge_one) _)

theorem pressure_algebra (hr : 0 < r) (hK : KernelBound K) (hL : 0 < L) (X Y : ℝ≥0∞) :
    ENNReal.ofReal (r ^ (-(4 / 3 : ℝ))) * (2 * (ENNReal.ofReal L * X ^ 2 +
      ENNReal.ofReal (regularCost K * r ^ 3) * Y)) ≤
    ENNReal.ofReal (2 * (L + regularCost K) * r ^ (-(4 / 3 : ℝ))) * X ^ 2 +
      ENNReal.ofReal (2 * (L + regularCost K) * r ^ (5 / 3 : ℝ)) * Y := by
  have hk := regularCost_pos hK
  have he : r ^ (-(4 / 3 : ℝ)) * r ^ 3 = r ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
    norm_num
  rw [mul_add, mul_add, ← mul_assoc (2 : ℝ≥0∞) _ (X ^ 2), ← mul_assoc (2 : ℝ≥0∞) _ Y,
    ← mul_assoc _ _ (X ^ 2), ← mul_assoc _ _ Y, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  · linarith only [mul_nonneg hk.le (rpow_pos_of_pos hr (-(4 / 3 : ℝ))).le]
  · rw [← he]
    linarith only [mul_nonneg hL.le (mul_pos (rpow_pos_of_pos hr (-(4 / 3 : ℝ)))
      (pow_pos hr 3)).le]

theorem unit_pressure_decay (hq : QuadraticPressure) : ∃ C : ℝ, 0 < C ∧
    ∀ {u : Velocity} {p : Pressure}, Core u p → ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      pressureOscillation p 0 0 r ≤
        ENNReal.ofReal (C * r ^ (-(4 / 3 : ℝ))) * localVelocity u 0 0 1 ^ 2 +
        ENNReal.ofReal (C * r ^ (5 / 3 : ℝ)) * pressureOscillation p 0 0 1 := by
  obtain ⟨K, hk⟩ := kernel_bound
  obtain ⟨L, hl, H⟩ := hq
  have hp := regularCost_pos hk
  refine ⟨2 * (L + regularCost K), by positivity, ?_⟩
  intro u p h r hr hu
  have h₁ := (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (Q_inside hr hu))).trans
    (H h.normalize)
  have h₂ := hk.variation_norm h.normalize.pressure hr hu
  rw [← h.oscillation 0 0 hr, unit_velocity, unit_oscillation]
  refine (mul_le_mul_right ((pressure_shift (atUnit p) hr).trans
    (mul_le_mul_right (add_le_add h₁ h₂) _)) (ENNReal.ofReal (r ^ (-(4 / 3 : ℝ))))).trans ?_
  exact pressure_algebra hr hk hl _ _

theorem pressure_decay (hq : QuadraticPressure) : PressureDecay := by
  obtain ⟨C, hc, H⟩ := unit_pressure_decay hq
  refine ⟨C, hc, ?_⟩
  intro u p h r θ hr hl ht ht'
  have he := H (h.rescale hr hl) ht ht'
  rw [oscillation_eq p _ _ ht hr, velocity_eq u _ _ zero_lt_one hr,
    oscillation_eq p _ _ zero_lt_one hr, one_mul] at he
  exact he

end DoubleExp.Smallness
