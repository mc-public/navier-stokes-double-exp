module

public import DoubleExp.Calculus.Parabolic

/-! # Parabolic scaling without a spatial extension

The scaled point only has to lie in the open domain of the original solution.
For the second spatial derivative we use a neighborhood of that point, not an identity
of functions on all space. Time derivatives are taken within their actual intervals.
-/

public section
noncomputable section
namespace DoubleExp.Parabolic

open Set Filter Real
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : SpaceTime → E}
  {D : Set Space} {J I : Set ℝ} {x : Space} {ρ t : ℝ} {p : SpaceTime} {τ : ℝ → ℝ}

theorem space_local (i : Fin 3) (hD : IsOpen D) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J))
    (hp : point x ρ τ p ∈ D ×ˢ J) :
    dx i (pull x ρ τ v) p = ρ • dx i v (point x ρ τ p) := by
  have hx : HasFDerivAt (fun y : Space ↦ x + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ Space) p.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).const_smul ρ).const_add x
  have hd := (slice_differentiable hD hv hp).hasFDerivAt.comp p.1 hx
  refine (congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hd.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rfl

theorem twice_local (i : Fin 3) (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J)) (hp : point x ρ τ p ∈ D ×ˢ J) :
    dx i (dx i (pull x ρ τ v)) p = ρ ^ 2 • dx i (dx i v) (point x ρ τ p) := by
  have hg := smooth_dx i hD hJ hv
  have ha : DifferentiableAt ℝ (fun y : Space ↦ x + ρ • y) p.1 := by fun_prop
  have hy : ∀ᶠ y in 𝓝 p.1, x + ρ • y ∈ D := ha.continuousAt (hD.mem_nhds hp.1)
  have he : (fun y : Space ↦ dx i (pull x ρ τ v) (y, p.2)) =ᶠ[𝓝 p.1]
      (fun y ↦ ρ • pull x ρ τ (dx i v) (y, p.2)) := by
    filter_upwards [hy] with y h
    exact space_local i hD hv (show point x ρ τ (y, p.2) ∈ D ×ˢ J from ⟨h, hp.2⟩)
  have hd : DifferentiableAt ℝ (fun y : Space ↦ pull x ρ τ (dx i v) (y, p.2)) p.1 := by
    have hs := (slice_differentiable hD hg hp).comp p.1 ha
    exact hs
  rw [dx, he.fderiv_eq, pow_two, mul_smul, ← space_local i hD hg hp]
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1))
    (hd.hasFDerivAt.const_smul ρ).fderiv

theorem gradSq_local (hD : IsOpen D) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J))
    (hp : point x ρ τ p ∈ D ×ˢ J) :
    gradSq (pull x ρ τ v) p = ρ ^ 2 * gradSq v (point x ρ τ p) := by
  simp only [gradSq, space_local _ hD hv hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum]

theorem heat_local (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J)) (hp : point x ρ τ p ∈ D ×ˢ J)
    (hm : MapsTo τ I J) (ht : HasDerivAt τ (ρ ^ 2) p.2) (hs : p.2 ∈ I) :
    backwardHeat I (pull x ρ τ v) p = ρ ^ 2 • backwardHeat J v (point x ρ τ p) := by
  have hd : dt I (pull x ρ τ v) p = ρ ^ 2 • dt J v (point x ρ τ p) :=
    ((has_dt hJ hv hp).scomp p.2 ht.hasDerivWithinAt hm).derivWithin (hI _ hs)
  rw [backwardHeat, hd, backwardHeat, smul_add]
  simp only [lap, twice_local _ hD hJ hv hp, Finset.smul_sum]

theorem scaled_energy (hD : IsOpen D) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (D ×ˢ J))
    (hp : point x ρ τ p ∈ D ×ˢ J) (he : ρ ^ 2 = t) :
    energy (pull x ρ τ v) p = ‖v (point x ρ τ p)‖ ^ 2 + t * gradSq v (point x ρ τ p) := by
  rw [energy, gradSq_local hD hv hp, he]
  rfl

end DoubleExp.Parabolic
