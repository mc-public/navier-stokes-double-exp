module

public import DoubleExp.Smallness.Slice
public import DoubleExp.Slab.Cutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A radial probability density and a compact primitive

Choose the profile and its primitive together, so ∂ᵢG(x) = -xᵢ k(x).
This realizes a scale derivative of the normalized weight as a Laplacian of
a compactly supported test, without needing a pointwise harmonic representative.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness.Radial

open MeasureTheory Set Metric Real Filter Elliptic
open scoped ENNReal Topology

def arg (x : Space) := 1 - 1024 * ‖x‖ ^ 2
def raw (x : Space) := 2048 * deriv smoothTransition (arg x)
def mass := ∫ x, raw x
def k (x : Space) := mass⁻¹ * raw x
def G (x : Space) := mass⁻¹ * smoothTransition (arg x)

theorem arg_smooth : ContDiff ℝ (⊤ : ℕ∞) arg :=
  contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem raw_smooth : ContDiff ℝ (⊤ : ℕ∞) raw :=
  contDiff_const.mul ((Slab.deriv_smooth smoothTransition.contDiff).comp arg_smooth)

theorem k_smooth : ContDiff ℝ (⊤ : ℕ∞) k := contDiff_const.mul raw_smooth

theorem G_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
  contDiff_const.mul (smoothTransition.contDiff.comp arg_smooth)

theorem outside_arg {x : Space} (hx : 1 / 32 < ‖x‖) : arg x < 0 := by
  unfold arg
  nlinarith

theorem outside_raw {x : Space} (hx : 1 / 32 < ‖x‖) : raw x = 0 := by
  have he : smoothTransition =ᶠ[𝓝 (arg x)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds (outside_arg hx)] with t ht
    exact smoothTransition.zero_of_nonpos (le_of_lt ht)
  rw [raw, he.deriv_eq, deriv_const, mul_zero]

theorem outside_k {x : Space} (hx : 1 / 32 < ‖x‖) : k x = 0 := by rw [k, outside_raw hx, mul_zero]

theorem outside_G {x : Space} (hx : 1 / 32 < ‖x‖) : G x = 0 := by
  rw [G, smoothTransition.zero_of_nonpos (outside_arg hx).le, mul_zero]

theorem raw_compact : HasCompactSupport raw := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (1 / 32)) fun x hx ↦ outside_raw ?_
  rwa [mem_closedBall_zero_iff, not_le] at hx

theorem k_compact : HasCompactSupport k := raw_compact.mul_left

theorem raw_nonneg (x : Space) : 0 ≤ raw x :=
  mul_nonneg (by norm_num) smoothTransition.monotone.deriv_nonneg

theorem raw_pos : ∃ x : Space, 0 < raw x := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope smoothTransition zero_lt_one
    smoothTransition.continuous.continuousOn
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)).differentiableOn
  let a := √((1 - t) / 1024)
  have ha : 0 ≤ (1 - t) / 1024 := by linarith [ht.2]
  let x : Space := EuclideanSpace.single 0 a
  have hx : arg x = t := by
    rw [arg, show ‖x‖ = a by simp [x, a, Real.norm_of_nonneg (sqrt_nonneg _)],
      show a ^ 2 = (1 - t) / 1024 from sq_sqrt ha]
    ring
  exact ⟨x, by rw [raw, hx, he, smoothTransition.one, smoothTransition.zero]; norm_num⟩

theorem mass_pos : 0 < mass := by
  obtain ⟨x, hx⟩ := raw_pos
  exact raw_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    raw_compact raw_nonneg hx.ne'

theorem probability : Heat.Probability k := by
  refine ⟨k_smooth.continuous, fun y ↦ mul_nonneg (inv_pos.mpr mass_pos).le (raw_nonneg y),
    k_smooth.continuous.integrable_of_hasCompactSupport k_compact, ?_⟩
  unfold k
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem primitive (i : Fin 3) (x : Space) : partialAt i G x = -(x i * k x) := by
  have ha := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (1024 : ℝ)).const_sub 1
  have hd := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (arg x)).hasDerivAt
  have hh := (hd.comp_hasFDerivAt x ha).const_mul mass⁻¹
  have he : fderiv ℝ G x = _ := hh.fderiv
  rw [partialAt, he]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, k, raw]
  ring

end DoubleExp.Smallness.Radial
