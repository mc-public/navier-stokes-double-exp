module

public import DoubleExp.Energy.Pointwise
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Local integration by parts with only the test factor compactly supported -/

public section
noncomputable section
namespace DoubleExp.Energy

open Set Conj MeasureTheory

variable {J : Set ℝ} {u : Velocity} {p : Pressure} {f g φ : ScalarField} {s : ℝ}

theorem test_mul (hf : Test J f) (hg : Smooth J g) : Test J (f * g) := by
  rw [mul_comm]
  exact hf.smul hg

theorem test_advect (h : IntervalOK J) (hu : Smooth J u) (hf : Test J f) :
    Test J (advect u f) :=
  Test.sum (fun i ↦ component u i * dx i f) fun i ↦ (hf.dx h i).smul (smooth_component i hu)

theorem total_add (hf : Test J f) (hg : Test J g) (hs : s ∈ J) :
    total (f + g) s = total f s + total g s := integral_add (hf.integrable hs) (hg.integrable hs)

theorem total_sub (hf : Test J f) (hg : Test J g) (hs : s ∈ J) :
    total (f - g) s = total f s - total g s := integral_sub (hf.integrable hs) (hg.integrable hs)

theorem total_sum (F : Fin 3 → ScalarField) (hf : ∀ i, Test J (F i)) (hs : s ∈ J) :
    total (fun z ↦ ∑ i, F i z) s = ∑ i, total (F i) s :=
  integral_finsetSum _ (fun i _ ↦ (hf i).integrable hs)

theorem total_eq (he : EqOn f g (strip J)) (hs : s ∈ J) : total f s = total g s :=
  integral_congr_ae (ae_of_all _ fun x ↦ he (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩))

theorem parts (h : IntervalOK J) (hf : Test J f) (hg : Smooth J g) (hs : s ∈ J) (i : Fin 3) :
    total (f * dx i g) s = -total (dx i f * g) s := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun y : Space ↦ f (y, s)) (g := fun y ↦ g (y, s)) (v := EuclideanSpace.single i 1)
    ((test_mul (hf.dx h i) hg).integrable hs) ((test_mul hf (h.spatial hg i)).integrable hs)
    ((test_mul hf hg).integrable hs)
    (fun x _ ↦ slice_differentiable (z := (x, s)) isOpen_univ hf.smooth ⟨mem_univ _, hs⟩)
    (fun x _ ↦ slice_differentiable (z := (x, s)) isOpen_univ hg ⟨mem_univ _, hs⟩)

theorem lap_parts (h : IntervalOK J) (hf : Test J f) (hg : Smooth J g) (hs : s ∈ J) :
    total (f * lap g) s = total (lap f * g) s := by
  have he : f * lap g = fun z ↦ ∑ i, (f * dx i (dx i g)) z := by
    funext z
    simp only [Pi.mul_apply, lap, Finset.mul_sum]
  have hu : lap f * g = fun z ↦ ∑ i, (dx i (dx i f) * g) z := by
    funext z
    simp only [Pi.mul_apply, lap, Finset.sum_mul]
  rw [he, hu, total_sum _ (fun i ↦ test_mul hf (h.spatial (h.spatial hg i) i)) hs,
    total_sum _ (fun i ↦ test_mul ((hf.dx h i).dx h i) hg) hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [parts h hf (h.spatial hg i) hs, parts h (hf.dx h i) hg hs, neg_neg]

theorem divergence_product (hf : Smooth J f) (hu : Smooth J u)
    (hdiv : ∀ z ∈ strip J, Spatial.div u z = 0) :
    EqOn (fun z ↦ ∑ i, dx i (f * component u i) z) (advect u f) (strip J) := by
  intro z hz
  have hd : (∑ i, dx i (component u i) z) = 0 := hdiv z hz
  simp only [dx_mul _ hf (smooth_component _ hu) hz, Finset.sum_add_distrib,
    ← Finset.mul_sum, hd, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem cutoff_div (hf : Smooth J f) (hu : Smooth J u) (hns : SolvesOn u p J) :
    EqOn (fun z ↦ ∑ i, dx i (f * component u i) z) (advect u f) (strip J) :=
  divergence_product hf hu fun z hz ↦ (hns z hz).1

theorem transport_parts (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hg : Smooth J g)
    (hdiv : ∀ z ∈ strip J, Spatial.div u z = 0) (hs : s ∈ J) :
    total (φ * advect u g) s = -total (advect u φ * g) s := by
  have ht (i) := test_mul hφ (smooth_component i hu)
  have he : φ * advect u g = fun z ↦ ∑ i, (φ * component u i * dx i g) z := by
    funext z
    simp only [advect, Pi.mul_apply, Finset.mul_sum, mul_assoc]
  have hw : EqOn (advect u φ * g) (fun z ↦ ∑ i, (dx i (φ * component u i) * g) z) (strip J) := by
    intro z hz
    simp only [Pi.mul_apply, ← Finset.sum_mul]
    exact congrArg (fun r ↦ r * g z) (divergence_product hφ.smooth hu hdiv hz).symm
  rw [he, total_eq hw hs, total_sum _ (fun i ↦ test_mul (ht i) (h.spatial hg i)) hs,
    total_sum _ (fun i ↦ test_mul ((ht i).dx h i) hg) hs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ parts h (ht i) hg hs i

theorem advect_parts (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hg : Smooth J g)
    (hns : SolvesOn u p J) (hs : s ∈ J) :
    total (φ * advect u g) s = -total (advect u φ * g) s :=
  transport_parts h hφ hu hg (fun z hz ↦ (hns z hz).1) hs

end DoubleExp.Energy
