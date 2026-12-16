module

public import DoubleExp.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-! # Affine spatial dilation and reverse parabolic time

The derivative in time is evaluated with respect to each of the two time domains. In
particular the field need not solve any equation past its terminal time.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Parabolic

open Real Set

def point (x : Space) (ρ : ℝ) (τ : ℝ → ℝ) (z : SpaceTime) : SpaceTime :=
  (x + ρ • z.1, τ z.2)

def pull {E : Type} (x : Space) (ρ : ℝ) (τ : ℝ → ℝ) (f : SpaceTime → E) : SpaceTime → E :=
  f ∘ point x ρ τ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
  {τ : ℝ → ℝ} {J I : Set ℝ} {z : SpaceTime}

theorem smooth (x : Space) (ρ : ℝ) (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hm : MapsTo τ I J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pull x ρ τ f) (strip I) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (point x ρ τ) := by unfold point; fun_prop
  exact hf.comp hp.contDiffOn fun _ hz ↦ ⟨mem_univ _, hm hz.2⟩

theorem space (i : Fin 3) (x : Space) (ρ : ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hz : τ z.2 ∈ J) : dx i (pull x ρ τ f) z = ρ • dx i f (point x ρ τ z) := by
  have hx : HasFDerivAt (fun y : Space ↦ x + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ Space) z.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) z.1).const_smul ρ).const_add x
  have hy : point x ρ τ z ∈ univ ×ˢ J := ⟨mem_univ _, hz⟩
  have h := (slice_differentiable isOpen_univ hf hy).hasFDerivAt.comp z.1 hx
  have e := congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) h.fderiv
  refine e.trans ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rfl

theorem time (x : Space) (ρ k : ℝ) (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) (hm : MapsTo τ I J)
    (hτ : HasDerivAt τ k z.2) (hz : z.2 ∈ I) :
    dt I (pull x ρ τ f) z = k • dt J f (point x ρ τ z) := by
  have hy : point x ρ τ z ∈ univ ×ˢ J := ⟨mem_univ _, hm hz⟩
  have h := (has_dt hj hf hy).scomp z.2 hτ.hasDerivWithinAt hm
  exact h.derivWithin (hi _ hz)

theorem spatial_twice (i : Fin 3) (x : Space) (ρ : ℝ) (hj : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) (hz : τ z.2 ∈ J) :
    dx i (dx i (pull x ρ τ f)) z = ρ ^ 2 • dx i (dx i f) (point x ρ τ z) := by
  have hi := smooth_dx i isOpen_univ hj hf
  have hfirst : (fun y : Space ↦ dx i (pull x ρ τ f) (y, z.2)) =
      fun y ↦ ρ • pull x ρ τ (dx i f) (y, z.2) := funext fun _ ↦ space i x ρ hf hz
  have hder : DifferentiableAt ℝ (fun y : Space ↦ pull x ρ τ (dx i f) (y, z.2)) z.1 := by
    have hy : point x ρ τ z ∈ univ ×ˢ J := ⟨mem_univ _, hz⟩
    have ha : DifferentiableAt ℝ (fun y ↦ x + ρ • y) z.1 := by fun_prop
    have hs := (slice_differentiable isOpen_univ hi hy).comp z.1 ha
    exact hs
  have h := hder.hasFDerivAt.const_smul ρ
  rw [dx, hfirst, pow_two, mul_smul, ← space i x ρ hi hz]
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) h.fderiv

theorem laplacian (x : Space) (ρ : ℝ) (hj : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) (hz : τ z.2 ∈ J) :
    lap (pull x ρ τ f) z = ρ ^ 2 • lap f (point x ρ τ z) := by
  unfold lap
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ spatial_twice i x ρ hj hf hz

theorem gradient {w : Velocity} (x : Space) {ρ : ℝ} (hρ : 0 < ρ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (strip J)) (hz : τ z.2 ∈ J) :
    gradNorm (pull x ρ τ w) z = ρ * gradNorm w (point x ρ τ z) := by
  have he : gradientColumns (pull x ρ τ w) z = ρ • gradientColumns w (point x ρ τ z) :=
    PiLp.ext fun i ↦ space i x ρ hw hz
  rw [← gradientColumns_norm, ← gradientColumns_norm, he, norm_smul_of_nonneg hρ.le]

theorem reverse_heat (x : Space) (ρ : ℝ) (hi : UniqueDiffOn ℝ I) (hj : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) (hm : MapsTo τ I J)
    (hτ : HasDerivAt τ (-(ρ ^ 2)) z.2) (hz : z.2 ∈ I) :
    backwardHeat I (pull x ρ τ f) z =
      ρ ^ 2 • (lap f (point x ρ τ z) - dt J f (point x ρ τ z)) := by
  rw [backwardHeat, time x ρ _ hi hj hf hm hτ hz, laplacian x ρ hj hf (hm hz),
    neg_smul, smul_sub]
  abel

end DoubleExp.Parabolic
