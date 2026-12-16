module

public import DoubleExp.Weights.Integrated
public import DoubleExp.Calculus.Parabolic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial exhaustion for the transverse limit

Rather than truncate only the two transverse coordinates we truncate all of space by
expanding balls. This requires the same first-derivative control, since the product rule
already uses the full gradient. The original field has already been localized longitudinally.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Filter Metric Real
open scoped Topology

def bump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
def factor (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def base (z : SpaceTime) : ℝ := bump z.1
def cutoff (n : ℕ) (y : Space) : ℝ := bump (factor n • y)
def mask (n : ℕ) (z : SpaceTime) : ℝ := cutoff n z.1

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

theorem factor_le (n : ℕ) : factor n ≤ 1 :=
  div_le_self zero_le_one (by simp)

theorem factor_limit : Tendsto factor atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff n) :=
  bump.contDiff.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun y : Space ↦ factor n • y) by fun_prop)

theorem mask_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mask n) :=
  (cutoff_smooth n).comp contDiff_fst

theorem bounds (n : ℕ) (z : SpaceTime) : 0 ≤ mask n z ∧ mask n z ≤ 1 :=
  ⟨bump.nonneg, bump.le_one⟩

theorem eventually_one (y : Space) : ∀ᶠ n in atTop, cutoff n =ᶠ[𝓝 y] 1 := by
  have hv : Tendsto (fun n ↦ factor n • y) atTop (𝓝 (0 : Space)) := by
    simpa using factor_limit.smul (tendsto_const_nhds (x := y))
  filter_upwards [hv.eventually (ball_mem_nhds (0 : Space) bump.rIn_pos)] with n hn
  have hc : ContinuousAt (fun x : Space ↦ factor n • x) y := by fun_prop
  exact (bump.eventuallyEq_one_of_mem_ball hn).comp_tendsto hc

theorem base_test : Test univ base := by
  refine ⟨(bump.contDiff.comp contDiff_fst).contDiffOn, closedBall 0 2,
    isCompact_closedBall _ _, ?_⟩
  intro _ _ y hy
  exact bump.zero_of_le_dist (le_of_not_ge hy)

theorem univ_interval : IntervalOK univ :=
  ⟨ordConnected_univ, 0, mem_univ _, 1, mem_univ _, zero_ne_one⟩

theorem pull_mask (n : ℕ) : mask n = Parabolic.pull 0 (factor n) (fun _ ↦ 0) base := by
  funext z
  simp [Parabolic.pull, Parabolic.point, base, cutoff, mask]

theorem dx_mask (n : ℕ) (z : SpaceTime) (i : Fin 3) :
    dx i (mask n) z = factor n * dx i base (factor n • z.1, 0) := by
  rw [pull_mask, Parabolic.space (τ := fun _ ↦ 0) i _ _ base_test.smooth (mem_univ _)]
  simp [Parabolic.point]

theorem lap_mask (n : ℕ) (z : SpaceTime) :
    lap (mask n) z = factor n ^ 2 * lap base (factor n • z.1, 0) := by
  rw [pull_mask, Parabolic.laplacian (τ := fun _ ↦ 0) _ _ univ_interval.unique
    base_test.smooth (mem_univ _)]
  simp [Parabolic.point]

theorem derivative_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : SpaceTime),
    √(gradSq (mask n) z) ≤ C * factor n ∧ |lap (mask n) z| ≤ C * factor n ^ 2 := by
  have hg := base_test.grad_sq univ_interval
  have hl := base_test.lap univ_interval
  obtain ⟨G, hG⟩ := (hg.supp.slice (mem_univ 0)).exists_bound_of_continuous
    (slice_continuous hg.smooth (mem_univ 0))
  obtain ⟨L, hL⟩ := (hl.supp.slice (mem_univ 0)).exists_bound_of_continuous
    (slice_continuous hl.smooth (mem_univ 0))
  refine ⟨1 + √G + |L|, by positivity, fun n z ↦ ?_⟩
  have hn := factor_pos n
  let y := factor n • z.1
  have h₁ : gradSq base (y, 0) ≤ G := (le_abs_self _).trans (hG y)
  have h₂ : |lap base (y, 0)| ≤ L := hL y
  constructor
  · have he : gradSq (mask n) z = factor n ^ 2 * gradSq base (y, 0) := by
      unfold gradSq
      simp only [dx_mask, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
      rfl
    rw [he, sqrt_mul (sq_nonneg _), sqrt_sq hn.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [sqrt_le_sqrt h₁, abs_nonneg L]) hn.le
  · rw [lap_mask, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (h₂.trans (by linarith [sqrt_nonneg G, le_abs_self L]))
      (sq_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {V : SpaceTime → E}

def trunc (n : ℕ) (V : SpaceTime → E) : SpaceTime → E := mask n • V

theorem trunc_test (n : ℕ) (hV : Smooth J V) : Test J (trunc n V) := by
  have hc : HasCompactSupport (cutoff n) :=
    bump.hasCompactSupport.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr
      (factor_pos n).ne').unit)
  refine ⟨(mask_smooth n).contDiffOn.smul hV, tsupport (cutoff n), hc, ?_⟩
  intro s _ x hx
  change cutoff n x • V (x, s) = 0
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

theorem heat_product (n : ℕ) (h : IntervalOK J) (hV : Smooth J V) {z : SpaceTime}
    (hz : z ∈ strip J) : backwardHeat J (trunc n V) z =
      mask n z • backwardHeat J V z + lap (mask n) z • V z +
        (2 : ℝ) • ∑ i : Fin 3, dx i (mask n) z • dx i V z :=
  heat_smul_static (cutoff n) isOpen_univ h.unique (cutoff_smooth n) hV hz

end DoubleExp.Conj.Cut
