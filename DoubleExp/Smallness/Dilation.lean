module

public import DoubleExp.Smallness.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivative of radial averages in inverse radius

The kernel a³ k(a(y-x)) has derivative -Δᵧ[G(a(y-x))]. For a > 1/2 and
x in the 3/4 ball, this Laplacian tests weak harmonicity strictly inside B₇/₈.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness.Radial

open Set Metric Real MeasureTheory Elliptic

def region := B (3 / 4)
def zoom (x : Space) (a : ℝ) (y : Space) := a • (y - x)
def density (x : Space) (a : ℝ) (y : Space) := a ^ 3 * k (zoom x a y)
def probe (x : Space) (a : ℝ) : Space → ℝ := G ∘ zoom x a
def change (x : Space) (a : ℝ) (y : Space) :=
  3 * a ^ 2 * k (zoom x a y) + a ^ 3 * fderiv ℝ k (zoom x a y) (y - x)

variable {x y : Space} {a : ℝ}

theorem second_G (i : Fin 3) (y : Space) :
    mixed G i i y = -(y i * partialAt i k y + k y) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have he : partialAt i G = -(⇑L * k) := funext (primitive i)
  have hd := (L.hasFDerivAt.mul (k_smooth.differentiable (by simp) y).hasFDerivAt).neg
  rw [mixed, he, partialAt, hd.fderiv]
  simp [L, partialAt, EuclideanSpace.single]

theorem trace_G (y : Space) : laplace G y = -(3 * k y + fderiv ℝ k y y) := by
  have he : fderiv ℝ k y y = ∑ i, y i * partialAt i k y := by
    let L := fderiv ℝ k y
    change L y = _
    conv_lhs => rw [Spatial.expand y, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L _ _
  simp only [laplace, second_G, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, he, add_comm]

theorem probe_smooth (x : Space) (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (probe x a) :=
  G_smooth.comp (by unfold zoom; fun_prop)

theorem zoom_diff {f : Space → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Space) (a : ℝ) (i : Fin 3) :
    partialAt i (f ∘ zoom x a) = a • (partialAt i f ∘ zoom x a) := by
  funext y
  have hz : HasFDerivAt (zoom x a) (a • ContinuousLinearMap.id ℝ Space) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul a
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp y hz
  rw [partialAt, hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rfl

theorem probe_laplace (x : Space) (a : ℝ) (y : Space) :
    laplace (probe x a) y = a ^ 2 * laplace G (zoom x a y) := by
  rw [laplace, laplace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := partial_smooth G_smooth i
  have hd := ((hh.differentiable (by simp)).comp
    (show Differentiable ℝ (zoom x a) by unfold zoom; fun_prop) y).hasFDerivAt.const_smul a
  rw [mixed, probe, zoom_diff G_smooth, partialAt, hd.fderiv, smul_apply]
  change a * partialAt i (partialAt i G ∘ zoom x a) y = _
  rw [zoom_diff hh, Pi.smul_apply, Function.comp_apply, smul_eq_mul, pow_two, mul_assoc]
  rfl

theorem change_eq (x : Space) (a : ℝ) (y : Space) :
    change x a y = -laplace (probe x a) y := by
  rw [change, probe_laplace, trace_G]
  have he : fderiv ℝ k (zoom x a y) (zoom x a y) = a * fderiv ℝ k (zoom x a y) (y - x) :=
    map_smul _ _ _
  rw [he]
  ring

theorem density_deriv (x y : Space) (a : ℝ) :
    HasDerivAt (fun b ↦ density x b y) (change x a y) a := by
  have hz := (hasDerivAt_id' a).smul_const (y - x)
  rw [one_smul] at hz
  have hd := (k_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hz
  have he := ((hasDerivAt_id' a).pow 3).mul hd
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub,
    mul_one] at he
  exact he

theorem zoom_large (ha : 1 / 2 < a) (hy : y ∉ closedBall x (1 / 16)) : 1 / 32 < ‖zoom x a y‖ := by
  have hp : 0 < a := by linarith
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  rw [zoom, norm_smul_of_nonneg hp.le]
  nlinarith

theorem inside (hx : x ∈ region) : closedBall x (1 / 16) ⊆ B inner := by
  intro y hy
  have hh := (dist_triangle y x 0).trans_lt (add_lt_add_of_le_of_lt (mem_closedBall.mp hy)
    (mem_ball.mp hx))
  exact mem_ball.mpr (hh.trans (by norm_num [inner]))

theorem probe_support (x : Space) (ha : 1 / 2 < a) :
    tsupport (probe x a) ⊆ closedBall x (1 / 16) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra he
  exact hy (outside_G (zoom_large ha he))

theorem probe_compact (x : Space) (ha : 1 / 2 < a) : HasCompactSupport (probe x a) :=
  (isCompact_closedBall x (1 / 16)).of_isClosed_subset (isClosed_tsupport _) (probe_support x ha)

theorem density_outside (ha : 1 / 2 < a) (hy : y ∉ closedBall x (1 / 16)) : density x a y = 0 := by
  rw [density, outside_k (zoom_large ha hy), mul_zero]

theorem change_outside (ha : 1 / 2 < a) (hy : y ∉ closedBall x (1 / 16)) : change x a y = 0 := by
  rw [change_eq, laplace_zero (fun he ↦ hy (probe_support x ha he)), neg_zero]

end DoubleExp.Smallness.Radial
