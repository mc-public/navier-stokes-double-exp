module

public import DoubleExp.LogChecks
public import DoubleExp.Scale.Selection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The critical and subcritical double-logarithmic quotients

All filters at T are left filters. We use frequency, not an eventual lower bound,
to pass from the critical statement to divergence of every subcritical limsup.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Growth

open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def exponent : ℝ := 1 / (Q₀ : ℝ)
def argument (T t : ℝ) := exp (exp 1) + T / (T - t)
def H (T t : ℝ) := log (argument T t)
def level (T c t : ℝ) := c * logScale T t ^ exponent
def Critical (u : Velocity) (T : ℝ) : Prop :=
  1 ≤ limsup (growthRatio u T exponent) (𝓝[<] T)

variable {T t s c γ : ℝ} {u : Velocity}

theorem exponent_pos : 0 < exponent := div_pos zero_lt_one (Nat.cast_pos.mpr Q₀_pos)

theorem argument_pos (ht : 0 < T) (hs : s < T) : 0 < argument T s :=
  add_pos (exp_pos _) (div_pos ht (sub_pos.mpr hs))

theorem H_pos (ht : 0 < T) (hs : s < T) : 0 < H T s := by
  have hi : 1 < argument T s := lt_trans (one_lt_exp_iff.mpr (exp_pos _))
    (lt_add_of_pos_right _ (div_pos ht (sub_pos.mpr hs)))
  exact log_pos hi

theorem H_exp (ht : 0 < T) (hs : s < T) : exp (logScale T s) = H T s := exp_log (H_pos ht hs)

theorem logScale_mono (ht : 0 < T) : MonotoneOn (logScale T) (Iio T) := by
  intro x hx y hy hxy
  have hv := div_le_div_of_nonneg_left ht.le (sub_pos.mpr hy) (sub_le_sub_left hxy T)
  exact log_le_log (H_pos ht hx) (log_le_log (argument_pos ht hx) (add_le_add_right hv _))

theorem logScale_limit (ht : 0 < T) : Tendsto (logScale T) (𝓝[<] T) atTop := by
  have hg : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := T)).sub
        (tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T))
    · filter_upwards [self_mem_nhdsWithin] with t h using sub_pos.mpr h
  have hd : Tendsto (fun t ↦ T / (T - t)) (𝓝[<] T) atTop := by
    simp only [div_eq_mul_inv]
    exact Tendsto.pos_mul_atTop ht tendsto_const_nhds (tendsto_inv_nhdsGT_zero.comp hg)
  have ha : Tendsto (argument T) (𝓝[<] T) atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left (exp_pos _).le) hd
  exact tendsto_log_atTop.comp (tendsto_log_atTop.comp ha)

theorem level_mono (ht : 0 < T) (hc : 0 < c) (hs : s ≤ t) (hu : t < T) :
    level T c s ≤ level T c t :=
  mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans (one_lt_logScale ht (hs.trans_lt hu)).le)
      (logScale_mono ht (hs.trans_lt hu) hu hs) exponent_pos.le) hc.le

theorem level_limit (ht : 0 < T) (hc : 0 < c) : Tendsto (level T c) (𝓝[<] T) atTop :=
  Tendsto.pos_mul_atTop hc tendsto_const_nhds ((tendsto_rpow_atTop exponent_pos).comp
    (logScale_limit ht))

theorem failure (ht : 0 < T) (hf : ¬ Critical u T) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ t in 𝓝[<] T, sliceNorm u 3 t ≤ ENNReal.ofReal (level T c t) := by
  obtain ⟨b, hb, h₁⟩ := exists_between (lt_of_not_ge hf)
  have hfin := h₁.trans ENNReal.one_lt_top
  have hp := ENNReal.toReal_pos (zero_le.trans_lt hb).ne' hfin.ne
  have hu := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.one_ne_top).mpr h₁
  refine ⟨b.toReal, hp, by simpa using hu, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hb, self_mem_nhdsWithin] with t h hlt
  rw [level, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hfin.ne]
  exact (ENNReal.div_le_iff (logScale_rpow_ofReal_pos ht hlt exponent).ne'
    ENNReal.ofReal_ne_top).mp h.le

theorem subcritical (ht : 0 < T) (h : Critical u T) (hg : γ < exponent) :
    limsup (growthRatio u T γ) (𝓝[<] T) = ⊤ := by
  have hhalf : ENNReal.ofReal (1 / 2) < 1 := by norm_num
  have hf : ∃ᶠ t in 𝓝[<] T, ENNReal.ofReal (1 / 2) < growthRatio u T exponent t :=
    frequently_lt_of_lt_limsup (h := hhalf.trans_le h)
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hg)).comp (logScale_limit ht)
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro b
  refine le_limsup_of_frequently_le ?_
  refine (hf.and_eventually ((hp.eventually_ge_atTop (2 * b)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin))).mono ?_
  intro t hboth
  obtain ⟨hc, hb, hlt⟩ := hboth
  have ha := zero_lt_one.trans (one_lt_logScale ht hlt)
  have hw : (b : ℝ) * logScale T t ^ γ ≤ 1 / 2 * logScale T t ^ exponent := by
    change 2 * (b : ℝ) ≤ logScale T t ^ (exponent - γ) at hb
    rw [rpow_sub ha, le_div_iff₀ (rpow_pos_of_pos ha _)] at hb
    linarith only [hb]
  rw [growthRatio, ENNReal.le_div_iff_mul_le (.inl (logScale_rpow_ofReal_pos ht hlt γ).ne')
    (.inl ENNReal.ofReal_ne_top)]
  have hu := (ENNReal.le_div_iff_mul_le
    (.inl (logScale_rpow_ofReal_pos ht hlt exponent).ne') (.inl ENNReal.ofReal_ne_top)).mp hc.le
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (by norm_num)] at hu
  exact (ENNReal.ofReal_le_ofReal hw).trans hu

end DoubleExp.Growth
