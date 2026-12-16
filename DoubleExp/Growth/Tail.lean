module

public import DoubleExp.Growth.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Apply the precise bound after the first late-time threshold

The estimate on [a,t] follows by time translation, not by assuming a strong L³
bound on the early compact interval. A second threshold will be used for continuation.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Growth

open Set Real Filter MeasureTheory
open scoped ENNReal Topology

variable {E : Type} {T a b c t A₀ : ℝ} {u : Velocity} {p : Pressure} {I J : Set ℝ}

def shift (a : ℝ) (f : SpaceTime → E) (z : SpaceTime) := f (z.1, a + z.2)

theorem shift_classical (hs : ClassicalOn u p I) (hm : MapsTo (fun s ↦ a + s) J I) :
    ClassicalOn (shift a u) (shift a p) J := by
  have he : MapsTo (Scale.clock a 1) J I := by
    intro s hs'
    simpa [Scale.clock] using hm hs'
  have hv := Scale.classical 0 zero_lt_one he hs
  have eq (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SpaceTime → F) :
      Scale.scaled 0 a 1 1 f = shift a f := by
    funext z
    simp [Scale.scaled_apply, shift, Scale.place, Scale.clock]
  simpa only [Scale.velocity, Scale.pressure, one_pow, eq] using hv

theorem shift_norm (u : Velocity) (a : ℝ) (q : ℝ≥0∞) (t : ℝ) :
    sliceNorm (shift a u) q t = sliceNorm u q (a + t) := rfl

theorem tail_start (ht : 0 < T) {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[<] T, p t) :
    ∃ a ∈ Ioo 0 T, ∀ t ∈ Ico a T, p t := by
  obtain ⟨d, hd, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_mem_set.mp h)
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt ht hd)
  exact ⟨a, ⟨(le_max_left _ _).trans_lt ha, ha'⟩,
    fun t hm ↦ he ⟨((le_max_right _ _).trans_lt ha).trans_le hm.1, hm.2⟩⟩

def Precise (A₀ : ℝ) : Prop :=
  ∀ (T A : ℝ) (u : Velocity) (p : Pressure), 0 < T → A₀ ≤ A →
    ClassicalOn u p (Icc 0 T) → CriticalBound u (Icc 0 T) A →
    ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal (preciseBound A)

theorem precise_of_regular (reg : Regularity) : ∃ A₀, 2 ≤ A₀ ∧ Precise A₀ := by
  obtain ⟨A₀, _, h₀, _, h⟩ := reg
  exact ⟨A₀, h₀, fun T A u p ht ha hs hb ↦ (h T A u p ht (h₀.trans ha) hs hb).2 ha⟩

theorem shifted_precise (hr : Precise A₀) (ht : 0 < T) (hs : ClassicalOn u p (Ico 0 T))
    (hc : 0 < c) (ha : a ∈ Ioo 0 T)
    (hb : ∀ s ∈ Ico a T, sliceNorm u 3 s ≤ ENNReal.ofReal (level T c s))
    (hl : a < t) (hu : t < T) (hm : A₀ ≤ level T c t) :
    ENNReal.ofReal (√(t - a)) * sliceNorm u ⊤ t ≤ ENNReal.ofReal (preciseBound (level T c t)) := by
  have hx : MapsTo (fun s ↦ a + s) (Icc 0 (t - a)) (Ico 0 T) := by
    intro s h
    constructor <;> linarith [h.1, h.2, ha.1]
  have hcrit : CriticalBound (shift a u) (Icc 0 (t - a)) (level T c t) := by
    intro s h
    have he : a + s ≤ t := by linarith [h.2]
    exact (hb _ ⟨by linarith [h.1], he.trans_lt hu⟩).trans
      (ENNReal.ofReal_le_ofReal (level_mono ht hc he hu))
  have hd := hr _ _ _ _ (sub_pos.mpr hl) hm (shift_classical hs hx) hcrit
  rwa [shift_norm, add_sub_cancel] at hd

def prefactor (T a : ℝ) := 2 * √2 / √((T - a) / 2)

theorem prefactor_pos (h : a < T) : 0 < prefactor T a := by
  have := sub_pos.mpr h
  unfold prefactor
  positivity

theorem tail_bound (reg : Regularity) (ht : 0 < T) (hs : ClassicalOn u p (Ico 0 T))
    (hf : ¬ Critical u T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[<] T,
      sliceNorm u ⊤ t ≤ ENNReal.ofReal (K * exp (H T t / 4)) := by
  obtain ⟨c, hc, hu, he⟩ := failure ht hf
  obtain ⟨a, ha, hb⟩ := tail_start ht he
  obtain ⟨A₀, _, hr⟩ := precise_of_regular reg
  refine ⟨prefactor T a, prefactor_pos ha.2, ?_⟩
  have hmid : (T + a) / 2 < T := by linarith [ha.2]
  filter_upwards [Ioo_mem_nhdsLT hmid, (level_limit ht hc).eventually_ge_atTop A₀,
    precise_margin ht hc hu] with t hm h₀ h₁
  have hd := shifted_precise hr ht hs hc ha hb (by linarith [ha.2, hm.1]) hm.2 h₀
  have hp : 0 < √((T - a) / 2) := sqrt_pos.mpr (half_pos (sub_pos.mpr ha.2))
  have hw : √((T - a) / 2) ≤ √(t - a) := sqrt_le_sqrt (by linarith [hm.1])
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _).trans
    (hd.trans ((ENNReal.ofReal_le_ofReal h₁).trans_eq ?_))
  rw [← ENNReal.ofReal_mul hp.le, prefactor, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

end DoubleExp.Growth
