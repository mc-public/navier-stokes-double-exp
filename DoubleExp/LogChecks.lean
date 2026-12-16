module

public import DoubleExp.Targets

/-! # Positivity and finiteness checks for the denominator in the growth ratio -/

public section
namespace DoubleExp

open scoped ENNReal

/-- The logarithmic scale exceeds one at every time strictly before a positive final time. -/
theorem one_lt_logScale {T t : ℝ} (hT : 0 < T) (ht : t < T) : 1 < logScale T t := by
  have hratio : 0 < T / (T - t) := div_pos hT (sub_pos.mpr ht)
  have harg : Real.exp (Real.exp 1) < Real.exp (Real.exp 1) + T / (T - t) :=
    lt_add_of_pos_right _ hratio
  have hlog : Real.exp 1 < Real.log (Real.exp (Real.exp 1) + T / (T - t)) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) harg
  unfold logScale
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlog

/-- The denominator in `growthRatio` is strictly positive for every real exponent. -/
theorem logScale_rpow_ofReal_pos {T t : ℝ} (hT : 0 < T) (ht : t < T) (γ : ℝ) :
    0 < ENNReal.ofReal (logScale T t ^ γ) :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_logScale hT ht)) γ)

/-- The denominator in `growthRatio` is finite, since it is obtained from a real value. -/
theorem logScale_rpow_ofReal_lt_top (T t γ : ℝ) :
    ENNReal.ofReal (logScale T t ^ γ) < ⊤ :=
  ENNReal.ofReal_lt_top

/-- The fixed exponent in the blowup bound is positive. -/
theorem Q₀_pos : 0 < Q₀ := by decide

end DoubleExp
