module

public import DoubleExp.FiniteSlab
public import DoubleExp.Targets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Independent checks on the geometry and weights, without PDE assumptions -/

public section
namespace DoubleExp

/-- The fixed number of steps in §5 fits in both spatial margins. -/
theorem reserve_exponents : 4 + 72 * 2 ^ 43 < D₀ ∧ 1 + 468 * 2 ^ 43 < D₀ := by
  decide

/-- The actual weight comparison in (5.12), with `r` and `r'` denoting squared radii.
No upper bound for the next squared radius is needed for this direction. -/
theorem restart_weight {U r r' z : ℝ} (hU : 0 ≤ U) (hr : 0 < r) (hz : 0 ≤ z)
    (hstep : (1 - δ / 4) * r ≤ r') :
    Real.exp ((η * U / 128) * z / r') ≤ Real.exp (η * U * z / (32 * r)) := by
  have hscale : r ≤ 4 * r' := by
    unfold δ at hstep
    linarith
  have hr' : 0 < r' := by linarith
  have hη : 0 < η := by unfold η; positivity
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ hr' (by positivity : 0 < 32 * r)).mpr
  linarith only [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ η * U * z)]

/-- Distinct geometric scales in §6 give disjoint open slabs about a common plane.
`q` will be `A ^ P₀`, `r` will be `2 / M` and `c` will be the observed first coordinate. -/
theorem scale_slabs_disjoint {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (c : ℝ)
    {i j : ℕ} (hij : i < j) :
    Disjoint (slab (c + r * q ^ i) (c + r * q ^ (i + 1)))
      (slab (c + r * q ^ j) (c + r * q ^ (j + 1))) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.succ_le_of_lt hij)) hr
  exact (not_lt_of_ge (add_le_add_right h c)) (hj.1.trans hi.2)

end DoubleExp
