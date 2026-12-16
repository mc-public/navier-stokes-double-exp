module

public import DoubleExp.Energy.Balance
public import DoubleExp.Analysis.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fixed spatial test at radius r and the two distinct derivative costs -/

@[expose] public section
noncomputable section
namespace DoubleExp.Energy

open MeasureTheory Set Metric Real Conj Conj.Cut Spatial
open scoped Topology

def test (r : ℝ) := static (ballCut 0 r)

structure Bounds (K : ℝ) : Prop where
  pos : 0 < K
  grad : ∀ {r : ℝ}, 0 < r → ∀ z, √(gradSq (test r) z) ≤ K / r
  laplacian : ∀ {r : ℝ}, 0 < r → ∀ z, |lap (test r) z| ≤ K / r ^ 2

variable {J : Set ℝ} {u : Velocity} {p : Pressure} {r s : ℝ} {y : Space}

theorem test_range (r : ℝ) (z : SpaceTime) : 0 ≤ test r z ∧ test r z ≤ 1 := ballCut_bounds _ _ _

theorem test_inner (hr : 0 < r) (hy : y ∈ ball (0 : Space) (r / 2)) (s : ℝ) :
    test r (y, s) = 1 := (ballCut_inner hr hy).eq_of_nhds

theorem test_outer (hr : 0 < r) (hy : y ∉ ball (0 : Space) r) (s : ℝ) :
    test r (y, s) = 0 := (ballCut_outer hr hy).eq_of_nhds

theorem test_valid (hr : 0 < r) (J : Set ℝ) : Test J (test r) := by
  refine ⟨((ballCut_smooth 0 r).comp contDiff_fst).contDiffOn,
    closedBall 0 r, isCompact_closedBall _ _, ?_⟩
  exact fun t _ x hx ↦ test_outer hr (fun h ↦ hx (ball_subset_closedBall h)) t

theorem test_lap : ∃ L : ℝ, 0 < L ∧ ∀ {r : ℝ}, 0 < r → ∀ z, |lap (test r) z| ≤ L / r ^ 2 := by
  obtain ⟨A, ha, hd⟩ := Gauss.source_bounds
  have hp : 0 < A := zero_lt_one.trans_le ha
  refine ⟨3 * A, by positivity, ?_⟩
  intro r hr z
  let S := Gauss.shrink .radial r
  have he : test r = static (fun x ↦ Gauss.source (S x)) := by
    funext w
    simp [test, ballCut, Gauss.cutoff, static, S]
  rw [he, lap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin 3, A / r ^ 2) (Finset.sum_le_sum ?_) ?_
  · intro i _
    rw [Gauss.pull_twice, ← Real.norm_eq_abs]
    let L := fderiv ℝ (fderiv ℝ Gauss.source) (S z.1)
    let w := S (EuclideanSpace.single i 1)
    have hw : ‖w‖ = 1 / r := by
      rw [show w = Gauss.shrink .radial r (EuclideanSpace.single i 1) from rfl,
        Gauss.shrink_norm .radial hr]
      simp [Geometry.radius, EuclideanSpace.single]
    have h₁ := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right (hd _).2 (norm_nonneg _))
    refine ((L w).le_opNorm w).trans ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq ?_)
    rw [hw]
    ring
  · simp [mul_div_assoc]

theorem bounds : ∃ K : ℝ, Bounds K := by
  obtain ⟨G, hg, h₁⟩ := ballCut_grad
  obtain ⟨L, _, h₂⟩ := test_lap
  refine ⟨max G L, hg.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro r hr z
    exact (h₁ 0 hr z).trans (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
  · intro r hr z
    exact (h₂ hr z).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem derivatives_outer (hr : 0 < r) (hy : y ∉ ball (0 : Space) r) (s : ℝ) :
    (∀ i, dx i (test r) (y, s) = 0) ∧ lap (test r) (y, s) = 0 := by
  have he : (fun x ↦ test r (x, s)) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := ballCut_outer hr hy
  have hd (i : Fin 3) : (fun x ↦ dx i (test r) (x, s)) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
    simp [dx, hx]
  refine ⟨fun i ↦ (hd i).eq_of_nhds, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  rw [dx, (hd i).fderiv_eq, fderiv_fun_const]
  rfl

theorem flux_outer (hr : 0 < r) (hy : y ∉ ball (0 : Space) r) (s : ℝ) (u : Velocity)
    (p : Pressure) : flux (test r) u p (y, s) = 0 := by
  obtain ⟨hg, hl⟩ := derivatives_outer hr hy s
  simp [flux, advect, hg, hl]

end DoubleExp.Energy
