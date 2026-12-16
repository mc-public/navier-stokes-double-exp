module

public import DoubleExp.Smallness.Ratios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iteration on actual rescaled solutions

This module takes the one-step velocity inequality as an explicit input. Its
nonlinear power is 12/11. Pressure is estimated on the very same cylinders,
first at the common exponent 3/4 and then at the doubled exponent 3/2.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set MeasureTheory Real Scale
open scoped ENNReal

def VelocityStep (L : ℝ) : Prop := ∀ {u : Velocity} {p : Pressure} {E : ℝ},
  Controlled E u p → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 / 2 →
    localVelocity u 0 0 θ ≤ ENNReal.ofReal (L * (θ * E + θ ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ)))

def VelocityDecay : Prop := ∃ L : ℝ, 0 < L ∧ VelocityStep L

def PressureStep (C : ℝ) : Prop := ∀ {u : Velocity} {p : Pressure}, Core u p →
  ∀ {r θ : ℝ}, 0 < r → r ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
    pressureOscillation p 0 0 (θ * r) ≤
      ENNReal.ofReal (C * θ ^ (-(4 / 3 : ℝ))) * localVelocity u 0 0 r ^ 2 +
      ENNReal.ofReal (C * θ ^ (5 / 3 : ℝ)) * pressureOscillation p 0 0 r

structure DecayAt (θ ε M : ℝ) : Prop where
  pos : 0 < θ
  small : θ < 1 / 4
  threshold : 0 < ε
  unit : ε ≤ 1
  large : 1 ≤ M
  bound : ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
    localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ n : ℕ,
      localSize u p 0 0 (θ ^ n) ≤ ENNReal.ofReal (E * slow (θ ^ n)) ∧
      pressureOscillation p 0 0 (θ ^ n) ≤ ENNReal.ofReal (M * E * fast (θ ^ n))

def ScaleDecay : Prop := ∃ θ ε M, DecayAt θ ε M

variable {u : Velocity} {p : Pressure} {L C θ ε M E r : ℝ}

theorem velocity_at (h : VelocityStep L) (hs : Core u p) (hr : 0 < r) (hl : r ≤ 1)
    (hn : 0 ≤ E) (he : E ≤ 1) (hy : localSize u p 0 0 r ≤ ENNReal.ofReal E)
    (ht : 0 < θ) (hu : θ ≤ 1 / 2) : localVelocity u 0 0 (θ * r) ≤
      ENNReal.ofReal (L * (θ * E + θ ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ))) := by
  have hv := h ((hs.rescale hr hl).control hn he ((unit_size u p 0 0 hr).trans_le hy)) ht hu
  rwa [velocity_eq u 0 0 ht hr] at hv

theorem pressure_at (h : PressureStep C) (hc : 0 < C) (hs : Core u p) (hr : 0 < r) (hl : r ≤ 1)
    (hn : 0 ≤ E) (hm : 0 ≤ M) (hv : localVelocity u 0 0 r ≤ ENNReal.ofReal E)
    (hp : pressureOscillation p 0 0 r ≤ ENNReal.ofReal M) (ht : 0 < θ) (hu : θ ≤ 1 / 2) :
    pressureOscillation p 0 0 (θ * r) ≤ ENNReal.ofReal
      (C * θ ^ (-(4 / 3 : ℝ)) * E ^ 2 + C * θ ^ (5 / 3 : ℝ) * M) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ C * θ ^ (-(4 / 3 : ℝ))), ENNReal.ofReal_pow hn,
    ENNReal.ofReal_mul (by positivity : 0 ≤ C * θ ^ (5 / 3 : ℝ))]
  exact (h hs hr hl ht hu).trans (add_le_add (mul_le_mul_right (ENNReal.pow_le_pow_left hv) _)
    (mul_le_mul_right hp _))

theorem Ratios.contract (h : Ratios L C θ ε) (hv : VelocityStep L) (hp : PressureStep C)
    (hs : Core u p) (hr : 0 < r) (hl : r ≤ 1) (hn : 0 ≤ E) (he : E ≤ ε)
    (hy : localSize u p 0 0 r ≤ ENNReal.ofReal E) :
    localSize u p 0 0 (θ * r) ≤ ENNReal.ofReal (slow θ * E) := by
  have ht := h.pos
  have hu : θ ≤ 1 / 2 := by linarith [h.small]
  have hL := h.velocity
  have hC := h.pressure
  have h₁ := velocity_at hv hs hr hl hn (he.trans h.unit) hy ht hu
  have h₂ := pressure_at hp hC hs hr hl hn hn (le_self_add.trans hy) (le_add_self.trans hy) ht hu
  refine (add_le_add h₁ h₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h.step hn he)

theorem Ratios.iterate (h : Ratios L C θ ε) (hv : VelocityStep L) (hp : PressureStep C)
    (hs : Core u p) (hn : 0 ≤ E) (he : E ≤ ε) (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal E)
    (n : ℕ) : localSize u p 0 0 (θ ^ n) ≤ ENNReal.ofReal (E * slow (θ ^ n)) := by
  induction n with
  | zero => simpa only [pow_zero, slow, Real.one_rpow, mul_one] using hy
  | succ n ih =>
    have hr := pow_pos h.pos n
    have hl := pow_le_one₀ h.pos.le (by linarith [h.small] : θ ≤ 1) (n := n)
    have hm : E * slow (θ ^ n) ≤ ε := (mul_le_of_le_one_right hn
      (Real.rpow_le_one hr.le hl (by norm_num : (0 : ℝ) ≤ 3 / 4))).trans he
    rw [pow_succ', slow_mul h.pos hr, mul_left_comm E]
    exact h.contract hv hp hs hr hl (mul_nonneg hn (slow_pos hr).le) hm ih

def boost (C θ : ℝ) := 1 + 2 * (C * θ ^ (-(4 / 3 : ℝ))) / fast θ

theorem boost_ge (hc : 0 < C) (ht : 0 < θ) : 1 ≤ boost C θ := by
  have := fast_pos ht
  unfold boost
  exact le_add_of_nonneg_right (by positivity)

theorem Ratios.absorb (h : Ratios L C θ ε) (hn : 0 ≤ E) (he : E ≤ ε) (hr : 0 < r) :
    C * θ ^ (-(4 / 3 : ℝ)) * (E * slow r) ^ 2 +
      C * θ ^ (5 / 3 : ℝ) * (boost C θ * E * fast r) ≤ boost C θ * E * fast (θ * r) := by
  have ht := h.pos
  have hc := h.pressure
  have hf := fast_pos ht
  have hg := fast_pos hr
  have hb := zero_lt_one.trans_le (boost_ge hc ht)
  have h₁ := mul_le_mul_of_nonneg_right h.improved
    (by positivity : 0 ≤ boost C θ * E * fast r)
  have h₂ : 2 * (C * θ ^ (-(4 / 3 : ℝ))) ≤ boost C θ * fast θ := by
    rw [boost, add_mul, div_mul_cancel₀ _ hf.ne']
    linarith only [hf]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn hg.le)
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn (he.trans h.unit))
    (by positivity : 0 ≤ C * θ ^ (-(4 / 3 : ℝ)) * fast r)
  rw [mul_pow, slow_square hr, fast_mul ht hr]
  linarith only [h₁, h₃, h₄]

theorem Ratios.doubled (h : Ratios L C θ ε) (hv : VelocityStep L) (hp : PressureStep C)
    (hs : Core u p) (hn : 0 ≤ E) (he : E ≤ ε) (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal E)
    (n : ℕ) : pressureOscillation p 0 0 (θ ^ n) ≤
      ENNReal.ofReal (boost C θ * E * fast (θ ^ n)) := by
  have hb := boost_ge h.pressure h.pos
  induction n with
  | zero =>
    rw [pow_zero, fast, Real.one_rpow, mul_one]
    exact (le_add_self.trans hy).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hn hb))
  | succ n ih =>
    have hr := pow_pos h.pos n
    have hl := pow_le_one₀ h.pos.le (by linarith [h.small] : θ ≤ 1) (n := n)
    have hu : θ ≤ 1 / 2 := by linarith [h.small]
    have hu' := h.iterate hv hp hs hn he hy n
    rw [pow_succ']
    refine (pressure_at hp h.pressure hs hr hl (mul_nonneg hn (slow_pos hr).le)
      (mul_nonneg (mul_nonneg (zero_le_one.trans hb) hn) (fast_pos hr).le)
      (le_self_add.trans hu') ih h.pos hu).trans ?_
    exact ENNReal.ofReal_le_ofReal (h.absorb hn he hr)

theorem scale_decay (hv : VelocityDecay) (hp : PressureDecay) : ScaleDecay := by
  obtain ⟨L, hl, h₁⟩ := hv
  obtain ⟨C, hc, h₂⟩ := hp
  obtain ⟨θ, ε, h⟩ := ratios hl hc
  refine ⟨θ, ε, boost C θ, h.pos, h.small, h.threshold, h.unit, boost_ge hc h.pos, ?_⟩
  intro u p E hs hn he hy n
  exact ⟨h.iterate h₁ h₂ hs hn he hy n, h.doubled h₁ h₂ hs hn he hy n⟩

end DoubleExp.Smallness
