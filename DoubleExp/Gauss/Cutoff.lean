module

public import DoubleExp.Gauss.Spatial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A single choice of cutoff and constant for both Gaussian geometries

The multiplier is a fixed smooth bump after a linear contraction. Its outer support
radius is 3/4, strictly smaller than 1, so no boundary trace is used.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open Set Metric Real Conj.Cut
open scoped Topology

def source : ContDiffBump (0 : Space) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

def project : Geometry → Space →L[ℝ] Space
  | .axial => (proj 0).smulRight (EuclideanSpace.single 0 1)
  | .radial => ContinuousLinearMap.id ℝ Space

def shrink (m : Geometry) (r : ℝ) : Space →L[ℝ] Space := r⁻¹ • project m

def cutoff (m : Geometry) (r : ℝ) (x : Space) : ℝ := source (shrink m r x)

theorem project_norm (m : Geometry) (x : Space) : ‖project m x‖ = m.radius x := by
  cases m with
  | radial => rfl
  | axial =>
    simp [project, proj, ContinuousLinearMap.smulRight_apply, Geometry.radius, norm_smul,
      EuclideanSpace.single, EuclideanSpace.proj, Real.norm_eq_abs]

theorem radius_le (m : Geometry) (x : Space) : m.radius x ≤ ‖x‖ := by
  cases m with
  | radial => exact le_rfl
  | axial => exact PiLp.norm_apply_le x 0

theorem shrink_norm (m : Geometry) {r : ℝ} (hr : 0 < r) (x : Space) :
    ‖shrink m r x‖ = m.radius x / r := by
  rw [shrink, smul_apply, norm_smul_of_nonneg (inv_pos.mpr hr).le, project_norm, div_eq_inv_mul]

theorem shrink_axis (m : Geometry) {r : ℝ} (hr : 100 ≤ r) (i : Fin 3) :
    ‖shrink m r (EuclideanSpace.single i 1)‖ ≤ 1 := by
  have hr' : 0 < r := by linarith
  rw [shrink_norm m hr', div_le_iff₀ hr', one_mul]
  refine (radius_le m _).trans ?_
  simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
  linarith

theorem cutoff_mem (m : Geometry) (r : ℝ) (x : Space) :
    0 ≤ cutoff m r x ∧ cutoff m r x ≤ 1 := ⟨source.nonneg, source.le_one⟩

theorem cutoff_inner (m : Geometry) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : x ∈ m.region (r / 2)) : cutoff m r =ᶠ[𝓝 x] 1 := by
  have he : shrink m r x ∈ ball 0 source.rIn := by
    rw [mem_ball_zero_iff, shrink_norm m hr, div_lt_iff₀ hr]
    change m.radius x < 1 / 2 * r
    change m.radius x < r / 2 at hx
    linarith
  exact (source.eventuallyEq_one_of_mem_ball he).comp_tendsto (shrink m r).continuous.continuousAt

theorem cutoff_outer (m : Geometry) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : x ∉ m.region r) : cutoff m r =ᶠ[𝓝 x] 0 := by
  have he : shrink m r x ∉ tsupport source := by
    rw [source.tsupport_eq, mem_closedBall_zero_iff, shrink_norm m hr, not_le, lt_div_iff₀ hr]
    change 3 / 4 * r < m.radius x
    change ¬m.radius x < r at hx
    linarith
  exact (notMem_tsupport_iff_eventuallyEq.mp he).comp_tendsto (shrink m r).continuous.continuousAt

theorem source_smooth : ContDiff ℝ (⊤ : ℕ∞) source := source.contDiff

theorem first_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ source) :=
  source_smooth.fderiv_right (by simp)

theorem derivative_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hc : HasCompactSupport f)
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) : ∃ A : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ A := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hs.fderiv_right (by simp)
  exact (hc.fderiv ℝ).exists_bound_of_continuous hd.continuous

theorem source_bounds : ∃ A : ℝ, 1 ≤ A ∧ ∀ x : Space,
    ‖fderiv ℝ source x‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ source) x‖ ≤ A := by
  obtain ⟨C, hC⟩ := derivative_bound source.hasCompactSupport source_smooth
  obtain ⟨D, hD⟩ := derivative_bound (source.hasCompactSupport.fderiv ℝ) first_smooth
  exact ⟨max 1 (max C D), le_max_left _ _, fun x ↦
    ⟨(hC x).trans (le_max_of_le_right (le_max_left _ _)),
      (hD x).trans (le_max_of_le_right (le_max_right _ _))⟩⟩

theorem pull_dx (S : Space →L[ℝ] Space) (i : Fin 3) :
    dx i (static (fun x ↦ source (S x))) =
    fun p ↦ fderiv ℝ source (S p.1) (S (EuclideanSpace.single i 1)) := by
  funext p
  have hd := (source_smooth.differentiable (by simp) (S p.1)).hasFDerivAt.comp p.1 S.hasFDerivAt
  exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hd.fderiv

theorem pull_twice (S : Space →L[ℝ] Space) (i : Fin 3) (p : SpaceTime) :
    dx i (dx i (static (fun x ↦ source (S x)))) p =
    fderiv ℝ (fderiv ℝ source) (S p.1) (S (EuclideanSpace.single i 1))
      (S (EuclideanSpace.single i 1)) := by
  let v := S (EuclideanSpace.single i 1)
  have hd := (first_smooth.differentiable (by simp) (S p.1)).hasFDerivAt.comp p.1 S.hasFDerivAt
  have he := hd.clm_apply (hasFDerivAt_const v p.1)
  rw [pull_dx]
  refine (congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) he.fderiv).trans ?_
  simp [v]

theorem uniform_cutoff : ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : Geometry) (r : ℝ), 100 ≤ r →
    Localization (m.region r) (cutoff m r) K := by
  obtain ⟨A, hA, h⟩ := source_bounds
  have ha : 0 ≤ A := by linarith
  refine ⟨3 * A, by linarith, fun m r hr ↦ ?_⟩
  have hr' : 0 < r := by linarith
  let S := shrink m r
  have hs (x : Space) (i : Fin 3) : ‖fderiv ℝ source (S x) (S (EuclideanSpace.single i 1))‖ ≤ A :=
    ((fderiv ℝ source (S x)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (shrink_axis m hr i)).trans (h _).1)
  refine ⟨source_smooth.comp S.contDiff, fun _ hx ↦ cutoff_outer m hr' hx, ?_, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (cutoff_mem m r x).1]
    exact (cutoff_mem m r x).2.trans (by linarith)
  · intro p
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin 3, A ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        unfold cutoff
        rw [pull_dx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hs _ i) 2
      _ ≤ _ := by simp; nlinarith [sq_nonneg A]
  · intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, A := by
        apply Finset.sum_le_sum
        intro i _
        unfold cutoff
        rw [pull_twice, ← Real.norm_eq_abs]
        let L := fderiv ℝ (fderiv ℝ source) (S p.1)
        let v := S (EuclideanSpace.single i 1)
        have h₁ : ‖v‖ ≤ 1 := shrink_axis m hr i
        have h₂ := (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) h₁)
        exact ((L v).le_opNorm v).trans
          ((mul_le_of_le_one_right (norm_nonneg _) h₁).trans (h₂.trans (h _).2))
      _ ≤ _ := by simp

end DoubleExp.Gauss
