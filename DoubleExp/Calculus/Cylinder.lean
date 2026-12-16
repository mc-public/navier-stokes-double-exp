module

public import DoubleExp.FiniteSlab
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Abel

/-! # Calculus on cylinders with possibly included time endpoints

All spatial derivatives are ordinary derivatives of slices. Derivatives in time only use
the prescribed set. In particular a product rule at an included endpoint cannot depend
on the values of either field outside the cylinder.
-/

public section
noncomputable section
namespace DoubleExp

open Set Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set Space} {J : Set ℝ} {z : SpaceTime} {f : SpaceTime → E}

theorem isOpen_slab (a b : ℝ) : IsOpen (slab a b) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous

theorem slice_fderiv (hD : IsOpen D) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) :
    HasFDerivAt (fun x ↦ f (x, z.2))
      ((fderivWithin ℝ f (D ×ˢ J) z).comp
        ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ))) z.1 := by
  have h := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
  refine h.comp_hasFDerivAt_of_eq z.1 hi ?_ rfl
  filter_upwards [hD.mem_nhds hz.1] with x hx using ⟨hx, hz.2⟩

theorem slice_differentiable (hD : IsOpen D) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : DifferentiableAt ℝ (fun x ↦ f (x, z.2)) z.1 :=
  (slice_fderiv hD hf hz).differentiableAt

theorem dx_within (i : Fin 3) (hD : IsOpen D) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) :
    dx i f z = fderivWithin ℝ f (D ×ˢ J) z (EuclideanSpace.single i 1, 0) := by
  rw [dx, (slice_fderiv hD hf hz).fderiv]
  rfl

theorem time_hasDeriv (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J)) (hz : z ∈ D ×ˢ J) :
    HasDerivWithinAt (fun s ↦ f (z.1, s)) (fderivWithin ℝ f (D ×ˢ J) z (0, 1)) J z.2 := by
  have h := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hi := (hasDerivWithinAt_const z.2 J z.1).prodMk (hasDerivWithinAt_id z.2 J)
  exact h.comp_hasDerivWithinAt (f := fun s ↦ (z.1, s)) z.2 hi fun _ hs ↦ ⟨hz.1, hs⟩

theorem dt_within (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : dt J f z = fderivWithin ℝ f (D ×ˢ J) z (0, 1) :=
  (time_hasDeriv hf hz).derivWithin (hJ z.2 hz.2)

theorem has_dt (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : HasDerivWithinAt (fun s ↦ f (z.1, s)) (dt J f z) J z.2 := by
  rw [dt_within hJ hf hz]
  exact time_hasDeriv hf hz

theorem smooth_dx (i : Fin 3) (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J)) : ContDiffOn ℝ (⊤ : ℕ∞) (dx i f) (D ×ˢ J) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f (D ×ˢ J)) (D ×ˢ J) :=
    hf.fderivWithin (hD.uniqueDiffOn.prod hJ) (by simp)
  exact (h.clm_apply (contDiffOn_const (c := (EuclideanSpace.single i 1, (0 : ℝ))))).congr
    fun _ hz ↦ dx_within i hD hf hz

theorem smooth_dt (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J)) : ContDiffOn ℝ (⊤ : ℕ∞) (dt J f) (D ×ˢ J) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f (D ×ˢ J)) (D ×ˢ J) :=
    hf.fderivWithin (hD.uniqueDiffOn.prod hJ) (by simp)
  exact (h.clm_apply (contDiffOn_const (c := ((0 : Space), (1 : ℝ))))).congr
    fun _ hz ↦ dt_within hJ hf hz

theorem dx_congr {g : SpaceTime → E} (hD : IsOpen D) (h : EqOn f g (D ×ˢ J))
    (i : Fin 3) : EqOn (dx i f) (dx i g) (D ×ˢ J) := by
  intro z hz
  have he : (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] (fun x ↦ g (x, z.2)) := by
    filter_upwards [hD.mem_nhds hz.1] with x hx using h ⟨hx, hz.2⟩
  rw [dx, dx, he.fderiv_eq]

theorem dx_add {g : SpaceTime → E} (i : Fin 3) (hD : IsOpen D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J)) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : dx i (f + g) z = dx i f z + dx i g z := by
  have hh := (slice_differentiable hD hf hz).hasFDerivAt.fun_add
    (slice_differentiable hD hg hz).hasFDerivAt
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hh.fderiv

theorem dx_smul {a : SpaceTime → ℝ} (i : Fin 3) (hD : IsOpen D)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (D ×ˢ J)) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : dx i (a • f) z = a z • dx i f z + dx i a z • f z := by
  have hh := (slice_differentiable hD ha hz).hasFDerivAt.fun_smul
    (slice_differentiable hD hf hz).hasFDerivAt
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hh.fderiv

theorem dx_dx_smul {a : SpaceTime → ℝ} (i : Fin 3) (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (D ×ˢ J)) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) :
    dx i (dx i (a • f)) z = a z • dx i (dx i f) z + dx i (dx i a) z • f z +
      (2 : ℝ) • (dx i a z • dx i f z) := by
  have he : EqOn (dx i (a • f)) (a • dx i f + dx i a • f) (D ×ˢ J) :=
    fun _ hx ↦ dx_smul i hD ha hf hx
  have ha' := smooth_dx i hD hJ ha
  have hf' := smooth_dx i hD hJ hf
  rw [dx_congr hD he i hz, dx_add i hD (ha.smul hf') (ha'.smul hf) hz,
    dx_smul i hD ha hf' hz, dx_smul i hD ha' hf hz, two_smul]
  abel

theorem lap_smul {a : SpaceTime → ℝ} (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (D ×ˢ J)) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : lap (a • f) z = a z • lap f z + lap a z • f z +
      (2 : ℝ) • ∑ i : Fin 3, dx i a z • dx i f z := by
  simp only [lap, dx_dx_smul _ hD hJ ha hf hz, Finset.sum_add_distrib, Finset.smul_sum,
    Finset.sum_smul]

theorem heat_smul_static (a : Space → ℝ) (hD : IsOpen D) (hJ : UniqueDiffOn ℝ J)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ J))
    (hz : z ∈ D ×ˢ J) : backwardHeat J ((fun q : SpaceTime ↦ a q.1) • f) z =
      a z.1 • backwardHeat J f z + lap (fun q ↦ a q.1) z • f z +
      (2 : ℝ) • ∑ i : Fin 3, dx i (fun q ↦ a q.1) z • dx i f z := by
  have htime : dt J ((fun q : SpaceTime ↦ a q.1) • f) z = a z.1 • dt J f z :=
    ((has_dt hJ hf hz).const_smul (a z.1)).derivWithin (hJ _ hz.2)
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : SpaceTime ↦ a q.1) (D ×ˢ J) :=
    (ha.comp contDiff_fst).contDiffOn
  rw [backwardHeat, htime, lap_smul hD hJ hsm hf hz, backwardHeat, smul_add]
  simp only [add_assoc]

end DoubleExp
