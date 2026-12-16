module

public import DoubleExp.Weights.Limit
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Uniform bounds for phases independent of the transverse coordinates

The phase is only compared on the given time interval. Invariance survives spatial and
time differentiation, so each coefficient can be evaluated on a compact line segment
times the time interval, even when the field has no transverse support bound.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Real

def Axial (J : Set ℝ) (g : Scalar) : Prop :=
  ∀ s ∈ J, ∀ x y : Space, x 0 = y 0 → g (x, s) = g (y, s)

variable {J : Set ℝ} {g v W : Scalar} {l r : ℝ}

theorem Axial.space (hg : Axial J g) (i : Fin 3) : Axial J (dx i g) := by
  intro s hs x y he
  have hp : (fun u : Space ↦ g (u + (y - x), s)) = fun u ↦ g (u, s) := by
    funext u
    apply hg s hs
    rw [PiLp.add_apply, PiLp.sub_apply, he, sub_self, add_zero]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun u ↦ g (u, s)) (x := x) (y - x)
  rw [hp, add_sub_cancel] at hd
  exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hd

theorem Axial.time (hg : Axial J g) : Axial J (dt J g) := by
  intro s hs x y he
  exact derivWithin_congr (fun t ht ↦ hg t ht x y he) (hg s hs x y he)

theorem Axial.gradient (hg : Axial J g) : Axial J (gradSq g) := by
  intro s hs x y he
  apply Finset.sum_congr rfl
  intro i _
  rw [hg.space i s hs x y he]

theorem Axial.laplacian (hg : Axial J g) : Axial J (lap g) := by
  intro s hs x y he
  exact Finset.sum_congr rfl fun i _ ↦ (hg.space i).space i s hs x y he

theorem Axial.transport (hg : Axial J g) (hv : Axial J v) : Axial J (drift g v) := by
  intro s hs x y he
  apply Finset.sum_congr rfl
  intro i _
  rw [hg.space i s hs x y he, hv.space i s hs x y he]

theorem Axial.pot (hg : Axial J g) : Axial J (q J g) := by
  intro s hs x y he
  rw [q, q, hg.time s hs x y he, hg.gradient s hs x y he]

theorem Axial.reduced (hg : Axial J g) : Axial J (F J g) := by
  intro s hs x y he
  rw [F, F, hg.time s hs x y he, hg.laplacian s hs x y he, hg.gradient s hs x y he]

theorem Axial.residual (hg : Axial J g) : Axial J (remainder J g) := by
  intro s hs x y he
  rw [remainder, Pi.sub_apply, Pi.sub_apply, hg.pot.time s hs x y he,
    hg.transport hg.pot s hs x y he]

theorem Axial.heat (hg : Axial J g) : Axial J (backwardHeat J g) := by
  intro s hs x y he
  rw [backwardHeat, backwardHeat, hg.time s hs x y he, hg.laplacian s hs x y he]

theorem Axial.coeff (hg : Axial J g) (hc : IsCompact J) (hs : Smooth J g)
    (hw : ∀ z ∈ strip J, W z ≠ 0 → z.1 0 ∈ Icc l r) : Coeff J W g := by
  let line := fun t : ℝ ↦ t • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space)
  have hl : Continuous line := continuous_id.smul continuous_const
  have hK := (isCompact_Icc.image (s := Icc l r) hl).prod hc
  have hsub : (line '' Icc l r) ×ˢ J ⊆ strip J := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hs.continuousOn.mono hsub)
  refine ⟨|C|, abs_nonneg _, ?_⟩
  rintro ⟨x, s⟩ hz hne
  have ht : x 0 = line (x 0) 0 := by simp [line]
  rw [hg s hz.2 x _ ht]
  exact (hC (line (x 0), s) ⟨mem_image_of_mem line (hw _ hz hne), hz.2⟩).trans (le_abs_self _)

theorem phase_bounds_of_axial (h : IntervalOK J) (hc : IsCompact J) (hg : Smooth J g)
    (ha : Axial J g) (hw : ∀ z ∈ strip J, W z ≠ 0 → z.1 0 ∈ Icc l r) : PhaseBounds J W g := by
  have he : Axial J (fun y ↦ exp (g y)) :=
    fun s hs x y hxy ↦ congrArg exp (ha s hs x y hxy)
  have hp : Axial J (weight g) :=
    fun s hs x y hxy ↦ congrArg (fun t ↦ exp (t / 2)) (ha s hs x y hxy)
  have hF := h.smooth_F hg
  exact ⟨he.coeff hc hg.exp hw, hp.coeff hc (smooth_weight hg) hw,
    fun i ↦ (ha.space i).coeff hc (h.spatial hg i) hw,
    fun i j ↦ ((ha.space j).space i).coeff hc (h.spatial (h.spatial hg j) i) hw,
    ha.pot.coeff hc (h.smooth_q hg) hw, ha.reduced.coeff hc hF hw,
    ha.residual.coeff hc (smooth_remainder h hg) hw,
    ha.reduced.heat.coeff hc ((h.temporal hF).add (h.laplacian hF)) hw⟩

end DoubleExp.Conj.Cut
