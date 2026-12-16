module

public import DoubleExp.Weights.Pairing
public import DoubleExp.Calculus.Momentum
import Mathlib.Tactic.Ring

/-! # The div-curl identity in Appendix A.1

All first derivatives use the same three coordinate directions as the equation. We
integrate each mixed product by parts twice and commute the two derivatives between
these operations. Compact support is spatial only. A stationary field is a special case.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open Set Real Conj MeasureTheory

def div (v : Velocity) (z : SpaceTime) := ∑ i : Fin 3, dx i (component v i) z
def crossTerm (v : Velocity) (z : SpaceTime) :=
  ∑ i : Fin 3, ∑ j : Fin 3, dx i (component v j) z * dx j (component v i) z

variable {J : Set ℝ} {s : ℝ} {v : Velocity} {f g : ScalarField}

theorem test_component (hv : Test J v) (i : Fin 3) : Test J (component v i) := by
  obtain ⟨K, hk, he⟩ := hv.supp
  refine ⟨smooth_component i hv.smooth, K, hk, fun t ht y hy ↦ ?_⟩
  simp [component, he t ht y hy]

theorem test_div (h : IntervalOK J) (hv : Test J v) : Test J (div v) :=
  Test.sum (fun i ↦ dx i (component v i)) fun i ↦ (test_component hv i).dx h i

theorem test_curl (h : IntervalOK J) (hv : Test J v) : Test J (curl v) := by
  obtain ⟨K, hk, he⟩ := hv.supp
  refine ⟨smooth_curl h.unique hv.smooth, K, hk, ?_⟩
  intro t ht y hy
  have eq : EqOn v 0 (Kᶜ ×ˢ J) := fun z hz ↦ he z.2 hz.2 z.1 hz.1
  have hd (i : Fin 3) : dx i v (y, t) = 0 := by
    rw [dx_congr hk.isClosed.isOpen_compl eq i (show (y, t) ∈ Kᶜ ×ˢ J from ⟨hy, ht⟩)]
    simp [dx]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [curl, hd]

theorem mixed_integrable (h : IntervalOK J) (hf : Test J f) (hg : Test J g) (hs : s ∈ J)
    (i j : Fin 3) : Integrable (fun y ↦ dx i f (y, s) * dx j g (y, s)) volume :=
  ((hg.dx h j).smul (hf.dx h i).smooth).integrable hs

theorem mixed_swap (h : IntervalOK J) (hf : Test J f) (hg : Test J g) (hs : s ∈ J)
    (i j : Fin 3) :
    (∫ y, dx i f (y, s) * dx j g (y, s)) = ∫ y, dx j f (y, s) * dx i g (y, s) := by
  have ht : pairing (dx i f) (dx j g) s = pairing (dx j f) (dx i g) s := by
    rw [pairing_dx h (hf.dx h i) hg hs, pairing_dx h (hf.dx h j) hg hs]
    exact congrArg Neg.neg (pairing_congr (fun _ hz ↦ h.dx_swap hf.smooth hz j i) hs g)
  simpa only [pairing, Real.inner_apply, mul_comm] using ht

theorem gradient_identity {z : SpaceTime} (hv : Smooth J v) (hz : z ∈ strip J) :
    gradSq v z = ‖curl v z‖ ^ 2 + crossTerm v z := by
  simp only [crossTerm, gradSq, dx_component _ _ hv hz, curl, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp
  ring

theorem row_integrable (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) (i : Fin 3) :
    Integrable (fun y ↦ ∑ j, dx i (component v j) (y, s) * dx j (component v i) (y, s)) volume :=
  integrable_finsetSum _ fun j _ ↦ mixed_integrable h (test_component hv j)
    (test_component hv i) hs i j

theorem cross_integrable (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    Integrable (fun y ↦ crossTerm v (y, s)) volume :=
  integrable_finsetSum _ fun i _ ↦ row_integrable h hv hs i

theorem cross_integral (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    (∫ y, crossTerm v (y, s)) = ∫ y, div v (y, s) ^ 2 := by
  have hi (i j : Fin 3) := mixed_integrable h (test_component hv j) (test_component hv i) hs
  have he (z : SpaceTime) : div v z ^ 2 =
      ∑ i, ∑ j, dx j (component v j) z * dx i (component v i) z := by
    simp only [div, pow_two, Finset.mul_sum, Finset.sum_mul]
  simp_rw [he]
  unfold crossTerm
  rw [integral_finsetSum _ (fun i _ ↦ row_integrable h hv hs i),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j j i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hi i j i j), integral_finsetSum _ (fun j _ ↦ hi i j j i)]
  exact Finset.sum_congr rfl fun j _ ↦
    mixed_swap h (test_component hv j) (test_component hv i) hs i j

theorem div_curl (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    (∫ y, gradSq v (y, s)) = (∫ y, ‖curl v (y, s)‖ ^ 2) + ∫ y, div v (y, s) ^ 2 := by
  have he (y : Space) := gradient_identity hv.smooth (show (y, s) ∈ strip J from ⟨mem_univ _, hs⟩)
  simp_rw [he]
  rw [integral_add ((test_curl h hv).norm_sq.integrable hs) (cross_integrable h hv hs),
    cross_integral h hv hs]

end DoubleExp.Spatial
