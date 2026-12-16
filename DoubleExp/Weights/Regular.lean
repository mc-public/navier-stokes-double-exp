module

public import DoubleExp.Conjugation
public import DoubleExp.Calculus.Symmetry
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The interval and smoothness conventions of Lemma 4.1

The interval may be open, closed, half-open or unbounded. Only the two interval facts
in the frozen statement are used. In particular no time extension is imposed on g or V.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set Real

structure IntervalOK (J : Set ℝ) : Prop where
  connected : OrdConnected J
  nontrivial : J.Nontrivial

abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (f : SpaceTime → E) := ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)

variable {J : Set ℝ} {g : Scalar} {z : SpaceTime}

theorem IntervalOK.convex (h : IntervalOK J) : Convex ℝ J := h.connected.convex

theorem IntervalOK.interior (h : IntervalOK J) : (interior J).Nonempty :=
  h.convex.nontrivial_iff_nonempty_interior.mp h.nontrivial

theorem IntervalOK.unique (h : IntervalOK J) : UniqueDiffOn ℝ J :=
  uniqueDiffOn_convex h.convex h.interior

theorem IntervalOK.strip_unique (h : IntervalOK J) : UniqueDiffOn ℝ (strip J) :=
  isOpen_univ.uniqueDiffOn.prod h.unique

theorem IntervalOK.approx (h : IntervalOK J) (hz : z ∈ strip J) :
    z ∈ closure (_root_.interior (strip J)) := by
  rw [strip, interior_prod_eq, interior_univ, closure_prod_eq, closure_univ,
    h.convex.closure_interior_eq_closure_of_nonempty_interior h.interior]
  exact ⟨mem_univ _, subset_closure hz.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}

theorem IntervalOK.symmetry (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J) :
    IsSymmSndFDerivWithinAt ℝ f (strip J) z :=
  (hf z hz).isSymmSndFDerivWithinAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
    h.strip_unique (h.approx hz) hz

theorem IntervalOK.spatial (h : IntervalOK J) (hf : Smooth J f) (i : Fin 3) :
    Smooth J (dx i f) := smooth_dx i isOpen_univ h.unique hf

theorem IntervalOK.temporal (h : IntervalOK J) (hf : Smooth J f) :
    Smooth J (dt J f) := smooth_dt isOpen_univ h.unique hf

theorem IntervalOK.dx_swap (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J)
    (i j : Fin 3) : dx i (dx j f) z = dx j (dx i f) z := by
  have hv (k : Fin 3) : EqOn (dx k f) (fun q ↦ fderivWithin ℝ f (strip J) q
      (EuclideanSpace.single k 1, 0)) (strip J) := fun _ hq ↦ dx_within k isOpen_univ hf hq
  rw [dx_within i isOpen_univ (h.spatial hf j) hz, dx_within j isOpen_univ (h.spatial hf i) hz,
    ← strip,
    within_constant_direction h.strip_unique hz hf _ _ (hv j),
    within_constant_direction h.strip_unique hz hf _ _ (hv i)]
  exact h.symmetry hf hz _ _

theorem IntervalOK.dt_swap (h : IntervalOK J) (hf : Smooth J f) (hz : z ∈ strip J)
    (i : Fin 3) : dt J (dx i f) z = dx i (dt J f) z := by
  have hx : EqOn (dx i f) (fun q ↦ fderivWithin ℝ f (strip J) q
      (EuclideanSpace.single i 1, 0)) (strip J) := fun _ hq ↦ dx_within i isOpen_univ hf hq
  have ht : EqOn (dt J f) (fun q ↦ fderivWithin ℝ f (strip J) q (0, 1)) (strip J) :=
    fun _ hq ↦ dt_within h.unique hf hq
  rw [dt_within h.unique (h.spatial hf i) hz, dx_within i isOpen_univ (h.temporal hf) hz,
    ← strip,
    within_constant_direction h.strip_unique hz hf _ _ hx,
    within_constant_direction h.strip_unique hz hf _ _ ht]
  exact h.symmetry hf hz _ _

theorem IntervalOK.laplacian (h : IntervalOK J) (hf : Smooth J f) : Smooth J (lap f) :=
  ContDiffOn.sum (f := fun i ↦ dx i (dx i f)) fun i _ ↦ h.spatial (h.spatial hf i) i

theorem IntervalOK.grad_sq (h : IntervalOK J) (hg : Smooth J g) : Smooth J (gradSq g) := by
  have he : gradSq g = fun q ↦ ∑ i, dx i g q ^ 2 := by
    funext q
    simp only [gradSq, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact ContDiffOn.sum (f := fun i q ↦ dx i g q ^ 2) fun i _ ↦ (h.spatial hg i).pow 2

theorem IntervalOK.smooth_q (h : IntervalOK J) (hg : Smooth J g) : Smooth J (q J g) :=
  ((h.temporal hg).div_const 2).sub ((h.grad_sq hg).div_const 4)

theorem IntervalOK.smooth_F (h : IntervalOK J) (hg : Smooth J g) : Smooth J (F J g) :=
  ((h.temporal hg).sub (h.laplacian hg)).sub (h.grad_sq hg)

theorem Quadratic.smooth (hg : Quadratic J g) : Smooth J g := by
  obtain ⟨a, b, c, ha, hb, hc, he⟩ := hg
  have hs {d : ℝ → ℝ} (hd : ContDiffOn ℝ (⊤ : ℕ∞) d J) :
      Smooth J (fun z ↦ d z.2) := hd.comp contDiffOn_snd (fun _ hz ↦ hz.2)
  have hx (i : Fin 3) : Smooth J (fun z ↦ z.1 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).contDiffOn
  have h₁ : Smooth J (fun z ↦ ∑ i, b i z.2 * z.1 i) :=
    ContDiffOn.sum (f := fun i (z : SpaceTime) ↦ b i z.2 * z.1 i) fun i _ ↦ (hs (hb i)).mul (hx i)
  have h₂ : Smooth J (fun z ↦ ∑ i, ∑ j, c i j z.2 * z.1 i * z.1 j) := by
    apply ContDiffOn.sum (f := fun i (z : SpaceTime) ↦ ∑ j, c i j z.2 * z.1 i * z.1 j)
    intro i _
    exact ContDiffOn.sum (f := fun j (z : SpaceTime) ↦ c i j z.2 * z.1 i * z.1 j)
      fun j _ ↦ ((hs (hc i j)).mul (hx i)).mul (hx j)
  exact (((hs ha).add h₁).add h₂).congr fun y hy ↦ he y.2 hy.2 y.1

end DoubleExp.Conj
