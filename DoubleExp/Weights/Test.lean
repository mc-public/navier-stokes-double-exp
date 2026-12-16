module

public import DoubleExp.Weights.Pointwise
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Smooth fields supported in a fixed compact spatial set

The class below is closed under the operators of Lemma 4.1. It makes no decay or
vanishing assumption in time. All integrals involving its members are genuine integrals.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set MeasureTheory

variable {J : Set ℝ} {s : ℝ} {g : Scalar}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f v : SpaceTime → E}

structure Test (J : Set ℝ) (f : SpaceTime → E) : Prop where
  smooth : Smooth J f
  supp : SpatialSupport J f

theorem slice_continuous (hf : Smooth J f) (hs : s ∈ J) : Continuous (fun x ↦ f (x, s)) :=
  hf.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ ↦ ⟨mem_univ _, hs⟩)

omit [InnerProductSpace ℝ E] in
theorem SpatialSupport.slice (hf : SpatialSupport J f) (hs : s ∈ J) :
    HasCompactSupport (fun x ↦ f (x, s)) := by
  obtain ⟨K, hK, h⟩ := hf
  exact HasCompactSupport.intro hK (h s hs)

theorem Test.integrable (hf : Test J f) (hs : s ∈ J) : Integrable (fun x ↦ f (x, s)) volume :=
  (slice_continuous hf.smooth hs).integrable_of_hasCompactSupport (hf.supp.slice hs)

theorem Test.dx (hf : Test J f) (h : IntervalOK J) (i : Fin 3) : Test J (DoubleExp.dx i f) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  refine ⟨h.spatial hf.smooth i, K, hK, ?_⟩
  intro s hs x hx
  have he : EqOn f 0 (Kᶜ ×ˢ J) := fun y hy ↦ hk y.2 hy.2 y.1 hy.1
  rw [dx_congr hK.isClosed.isOpen_compl he i (show (x, s) ∈ Kᶜ ×ˢ J from ⟨hx, hs⟩)]
  simp [DoubleExp.dx]

theorem Test.dt (hf : Test J f) (h : IntervalOK J) : Test J (DoubleExp.dt J f) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  refine ⟨h.temporal hf.smooth, K, hK, ?_⟩
  intro s hs x hx
  have hd : HasDerivWithinAt (fun t ↦ f (x, t)) 0 J s :=
    (hasDerivWithinAt_const s J (0 : E)).congr_of_mem (fun t ht ↦ hk t ht x hx) hs
  exact hd.derivWithin (h.unique _ hs)

theorem Test.add (hf : Test J f) (hv : Test J v) : Test J (f + v) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  obtain ⟨L, hL, hl⟩ := hv.supp
  refine ⟨hf.smooth.add hv.smooth, K ∪ L, hK.union hL, ?_⟩
  intro s hs x hx
  rw [Pi.add_apply, hk s hs x (fun h ↦ hx (Or.inl h)), hl s hs x (fun h ↦ hx (Or.inr h)),
    add_zero]

theorem Test.neg (hf : Test J f) : Test J (-f) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  refine ⟨hf.smooth.neg, K, hK, ?_⟩
  intro s hs x hx
  rw [Pi.neg_apply, hk s hs x hx, neg_zero]

theorem Test.sub (hf : Test J f) (hv : Test J v) : Test J (f - v) := by
  rw [sub_eq_add_neg]
  exact hf.add hv.neg

theorem Test.smul (hf : Test J f) (hg : Smooth J g) : Test J (g • f) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  refine ⟨hg.smul hf.smooth, K, hK, ?_⟩
  intro s hs x hx
  change g (x, s) • f (x, s) = 0
  rw [hk s hs x hx, smul_zero]

theorem Test.sum {ι : Type} [Fintype ι] (F : ι → SpaceTime → E) (h : ∀ i, Test J (F i)) :
    Test J (fun z ↦ ∑ i, F i z) := by
  choose K hK hk using fun i ↦ (h i).supp
  refine ⟨ContDiffOn.sum (f := F) (fun i _ ↦ (h i).smooth), ⋃ i, K i, isCompact_iUnion hK, ?_⟩
  intro s hs x hx
  exact Finset.sum_eq_zero fun i _ ↦ hk i s hs x (fun hi ↦ hx (mem_iUnion.mpr ⟨i, hi⟩))

theorem Test.lap (hf : Test J f) (h : IntervalOK J) : Test J (DoubleExp.lap f) :=
  Test.sum (fun i ↦ DoubleExp.dx i (DoubleExp.dx i f)) fun i ↦ ((hf.dx h i).dx h i)

theorem Test.drift (hf : Test J f) (h : IntervalOK J) (hg : Smooth J g) :
    Test J (Conj.drift g f) :=
  Test.sum (fun i ↦ DoubleExp.dx i g • DoubleExp.dx i f) fun i ↦
    (hf.dx h i).smul (h.spatial hg i)

theorem Test.conjugate (hf : Test J f) (hg : Smooth J g) : Test J (Conj.conjugate g f) :=
  hf.smul (smooth_weight hg)

theorem Test.apply_A (hf : Test J f) (h : IntervalOK J) (hg : Smooth J g) :
    Test J (A J g f) := (hf.lap h).neg.add (hf.smul (h.smooth_q hg))

theorem Test.apply_D (hf : Test J f) (h : IntervalOK J) (hg : Smooth J g) :
    Test J (D J g f) :=
  ((hf.dt h).sub (hf.drift h hg)).sub (hf.smul ((h.laplacian hg).div_const 2))

theorem Test.heat (hf : Test J f) (h : IntervalOK J) : Test J (backwardHeat J f) :=
  (hf.dt h).add (hf.lap h)

theorem Test.pair (hf : Test J f) (hv : Smooth J v) :
    Test J (fun z ↦ inner ℝ (f z) (v z)) := by
  obtain ⟨K, hK, hk⟩ := hf.supp
  refine ⟨hf.smooth.inner ℝ hv, K, hK, ?_⟩
  intro s hs x hx
  change inner ℝ (f (x, s)) (v (x, s)) = 0
  rw [hk s hs x hx, inner_zero_left]

theorem Test.norm_sq (hf : Test J f) : Test J (fun z ↦ ‖f z‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hf.pair hf.smooth

theorem Test.grad_sq (hf : Test J f) (h : IntervalOK J) : Test J (gradSq f) :=
  Test.sum (fun i z ↦ ‖DoubleExp.dx i f z‖ ^ 2) fun i ↦ (hf.dx h i).norm_sq

end DoubleExp.Conj
