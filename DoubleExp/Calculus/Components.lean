module

public import DoubleExp.Calculus.Symmetry
public import DoubleExp.Calculus.Gradient
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases

/-! # Componentwise operations on the whole-space strip

The scalar and vector operators agree even at the two time faces. Every derivative of
a local identity is taken by congruence on the strip, not on all of space-time.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set

abbrev ScalarField := SpaceTime → ℝ

def component (u : Velocity) (k : Fin 3) : ScalarField := fun z ↦ u z k

variable {J : Set ℝ} {a b : ℝ} {z : SpaceTime} {u : Velocity} {f g : ScalarField}

theorem smooth_component (k : Fin 3) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (component u k) (strip J) := (contDiffOn_piLp 2).mp hu k

theorem dx_component (i k : Fin 3) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J))
    (hz : z ∈ strip J) : dx i (component u k) z = dx i u z k := by
  have h := (slice_differentiable isOpen_univ hu hz).hasFDerivAt
  have he := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z.1 h
  exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) he.fderiv

theorem dt_component (k : Fin 3) (hJ : UniqueDiffOn ℝ J)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) (hz : z ∈ strip J) :
    dt J (component u k) z = dt J u z k := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt z.2
    (has_dt hJ hu hz)
  exact h.derivWithin (hJ _ hz.2)

theorem lap_component (k : Fin 3) (hJ : UniqueDiffOn ℝ J)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) (hz : z ∈ strip J) :
    lap (component u k) z = lap u z k := by
  change (∑ i, dx i (dx i (component u k)) z) =
    (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ i, dx i (dx i u) z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx i (component u k)) (component (dx i u) k) (strip J) :=
    fun _ hx ↦ dx_component i k hu hx
  rw [dx_congr isOpen_univ he i hz]
  exact dx_component i k (smooth_dx i isOpen_univ hJ hu) hz

theorem dx_sub (i : Fin 3) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (strip J)) (hz : z ∈ strip J) :
    dx i (f - g) z = dx i f z - dx i g z := by
  have h := (slice_differentiable isOpen_univ hf hz).hasFDerivAt.fun_sub
    (slice_differentiable isOpen_univ hg hz).hasFDerivAt
  exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h.fderiv

theorem dt_sub (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (strip J)) (hz : z ∈ strip J) :
    dt J (f - g) z = dt J f z - dt J g z :=
  ((has_dt hJ hf hz).fun_sub (has_dt hJ hg hz)).derivWithin (hJ _ hz.2)

theorem dt_congr (h : EqOn f g (strip J)) (hz : z ∈ strip J) : dt J f z = dt J g z :=
  derivWithin_congr (fun _ ht ↦ h ⟨mem_univ _, ht⟩) (h hz)

theorem lap_congr (h : EqOn f g (strip J)) (hz : z ∈ strip J) : lap f z = lap g z :=
  Finset.sum_congr rfl fun i _ ↦ dx_congr isOpen_univ (dx_congr isOpen_univ h i) i hz

theorem lap_sub (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (strip J)) (hz : z ∈ strip J) :
    lap (f - g) z = lap f z - lap g z := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx i (f - g)) (dx i f - dx i g) (strip J) := fun _ hx ↦ dx_sub i hf hg hx
  rw [dx_congr isOpen_univ he i hz]
  exact dx_sub i (smooth_dx i isOpen_univ hJ hf) (smooth_dx i isOpen_univ hJ hg) hz

theorem dx_sum (i : Fin 3) (F : Fin 3 → ScalarField)
    (hF : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (F j) (strip J)) (hz : z ∈ strip J) :
    dx i (fun y ↦ ∑ j, F j y) z = ∑ j, dx i (F j) z := by
  have he := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun j x ↦ F j (x, z.2)) (fun j _ ↦
      (slice_differentiable isOpen_univ (hF j) hz).hasFDerivAt)
  have h := congrArg (fun L : Space →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) he.fderiv
  rw [sum_apply] at h
  exact h

theorem smooth_lap (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lap f) (strip J) :=
  ContDiffOn.sum (f := fun i ↦ dx i (dx i f)) fun i _ ↦
    smooth_dx i isOpen_univ hJ (smooth_dx i isOpen_univ hJ hf)

theorem dx_lap (k : Fin 3) (hab : a < b) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip (Icc a b)))
    (hz : z ∈ strip (Icc a b)) : dx k (lap f) z = lap (dx k f) z := by
  have h i := smooth_dx i isOpen_univ (uniqueDiffOn_Icc hab) hf
  refine (dx_sum k (fun i ↦ dx i (dx i f)) (fun i ↦
    smooth_dx i isOpen_univ (uniqueDiffOn_Icc hab) (h i)) hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have he : EqOn (dx k (dx i f)) (dx i (dx k f)) (strip (Icc a b)) :=
    fun _ hx ↦ dx_comm k i isOpen_univ hab hf hx
  exact (dx_comm k i isOpen_univ hab (h i) hz).trans (dx_congr isOpen_univ he i hz)

theorem curl_component (k : Fin 3) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) :
    EqOn (component (curl u) k)
      (dx (k + 1) (component u (k + 2)) - dx (k + 2) (component u (k + 1))) (strip J) := by
  intro z hz
  rw [Pi.sub_apply, dx_component _ _ hu hz, dx_component _ _ hu hz]
  fin_cases k <;> rfl

theorem smooth_curl (hJ : UniqueDiffOn ℝ J) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (curl u) (strip J) := by
  apply (contDiffOn_piLp 2).mpr
  intro k
  have h i j := smooth_dx i isOpen_univ hJ (smooth_component j hu)
  exact ((h (k + 1) (k + 2)).sub (h (k + 2) (k + 1))).congr (curl_component k hu)

end DoubleExp
