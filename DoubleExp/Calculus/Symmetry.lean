module

public import DoubleExp.Calculus.Cylinder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Commuting partial derivatives up to the included time faces

The symmetry theorem is used within the actual cylinder. No smooth extension of the
solution through a temporal endpoint is needed.
-/

public section
noncomputable section
namespace DoubleExp

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : SpaceTime → E} {s : Set SpaceTime} {z : SpaceTime} {D : Set Space} {a b : ℝ}

theorem within_constant_direction (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (v w : SpaceTime)
    (hg : EqOn g (fun q ↦ fderivWithin ℝ f s q v) s) :
    fderivWithin ℝ g s z w = fderivWithin ℝ (fderivWithin ℝ f s) s z w v := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f s) s := hf.fderivWithin hs (by simp)
  have h' := (h.differentiableOn (by simp) z hz).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const v z s)
  rw [fderivWithin_congr' hg hz, h'.fderivWithin (hs z hz)]
  simp

theorem cylinder_symmetry (hD : IsOpen D) (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ Icc a b)) (hz : z ∈ D ×ˢ Icc a b) :
    IsSymmSndFDerivWithinAt ℝ f (D ×ˢ Icc a b) z := by
  have hc : z ∈ closure (interior (D ×ˢ Icc a b)) := by
    rw [interior_prod_eq, hD.interior_eq, interior_Icc, closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨subset_closure hz.1, hz.2⟩
  exact (hf z hz).isSymmSndFDerivWithinAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
    (hD.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)) hc hz

theorem dx_comm (i j : Fin 3) (hD : IsOpen D) (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ Icc a b)) (hz : z ∈ D ×ˢ Icc a b) :
    dx i (dx j f) z = dx j (dx i f) z := by
  have hu := uniqueDiffOn_Icc hab
  have hs : UniqueDiffOn ℝ (D ×ˢ Icc a b) := hD.uniqueDiffOn.prod hu
  have h (k : Fin 3) : EqOn (dx k f) (fun q ↦ fderivWithin ℝ f (D ×ˢ Icc a b) q
      (EuclideanSpace.single k 1, 0)) (D ×ˢ Icc a b) := fun _ hq ↦ dx_within k hD hf hq
  rw [dx_within i hD (smooth_dx j hD hu hf) hz, dx_within j hD (smooth_dx i hD hu hf) hz,
    within_constant_direction hs hz hf _ _ (h j), within_constant_direction hs hz hf _ _ (h i)]
  exact cylinder_symmetry hD hab hf hz _ _

theorem dt_dx_comm (i : Fin 3) (hD : IsOpen D) (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D ×ˢ Icc a b)) (hz : z ∈ D ×ˢ Icc a b) :
    dt (Icc a b) (dx i f) z = dx i (dt (Icc a b) f) z := by
  have hu := uniqueDiffOn_Icc hab
  have hs : UniqueDiffOn ℝ (D ×ˢ Icc a b) := hD.uniqueDiffOn.prod hu
  have hx : EqOn (dx i f) (fun q ↦ fderivWithin ℝ f (D ×ˢ Icc a b) q
      (EuclideanSpace.single i 1, 0)) (D ×ˢ Icc a b) := fun _ hq ↦ dx_within i hD hf hq
  have ht : EqOn (dt (Icc a b) f) (fun q ↦ fderivWithin ℝ f (D ×ˢ Icc a b) q (0, 1))
      (D ×ˢ Icc a b) := fun _ hq ↦ dt_within hu hf hq
  rw [dt_within hu (smooth_dx i hD hu hf) hz, dx_within i hD (smooth_dt hD hu hf) hz,
    within_constant_direction hs hz hf _ _ hx, within_constant_direction hs hz hf _ _ ht]
  exact cylinder_symmetry hD hab hf hz _ _

end DoubleExp
