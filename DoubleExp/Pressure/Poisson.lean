module

public import DoubleExp.Energy.Parts
public import DoubleExp.Weights.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed pressure equation for the original classical solution

This does not identify a pressure multiplier by definition. Taking the divergence
of the actual equation gives Δp = -∑ᵢⱼ ∂ᵢ∂ⱼ(uᵢuⱼ), also at the included time endpoints.
The second derivatives are transferred to a compactly supported spatial test below.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open Set MeasureTheory Conj Energy

def partialAt (i : Fin 3) (f : Space → ℝ) (x : Space) :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def mixed (f : Space → ℝ) (i j : Fin 3) := partialAt i (partialAt j f)
def laplace (f : Space → ℝ) (x : Space) := ∑ i, mixed f i i x

def Poisson (v : Space → Space) (q : Space → ℝ) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∫ x, q x * laplace ψ x) = -∑ i, ∑ j, ∫ x, v x i * v x j * mixed ψ i j x

def Harmonic (D : Set Space) (q : Space → ℝ) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
    (∫ x, q x * laplace ψ x) = 0

def tensor (u : Velocity) (i j : Fin 3) := component u i * component u j
def row (u : Velocity) (i : Fin 3) (z : SpaceTime) := ∑ j, dx j (tensor u i j) z
def source (u : Velocity) (z : SpaceTime) := ∑ i, ∑ j, dx i (dx j (tensor u i j)) z

variable {J : Set ℝ} {s : ℝ} {z : SpaceTime} {u : Velocity} {p : Pressure}
  {φ f : ScalarField}

theorem tensor_smooth (hu : Smooth J u) (i j : Fin 3) : Smooth J (tensor u i j) :=
  (smooth_component i hu).mul (smooth_component j hu)

theorem row_smooth (h : IntervalOK J) (hu : Smooth J u) (i : Fin 3) : Smooth J (row u i) :=
  ContDiffOn.sum (f := fun j ↦ dx j (tensor u i j)) fun j _ ↦ h.spatial (tensor_smooth hu i j) j

theorem differentiated (h : IntervalOK J) (hu : Smooth J u) (hp : Smooth J p)
    (he : SolvesOn u p J) (hz : z ∈ strip J) (i : Fin 3) :
    lap (dx i (component u i)) z - dt J (dx i (component u i)) z =
      (∑ j, dx i (dx j (tensor u i j)) z) + dx i (dx i p) z := by
  have heq : EqOn (lap (component u i) - dt J (component u i)) (row u i + dx i p) (strip J) := by
    intro y hy
    have hm : dt J (component u i) y - lap (component u i) y + row u i y + dx i p y = 0 :=
      (he y hy).2 i
    rw [Pi.sub_apply, Pi.add_apply]
    linarith only [hm]
  have hc := smooth_component i hu
  have hd := dx_congr isOpen_univ heq i hz
  rw [dx_sub i (h.laplacian hc) (h.temporal hc) hz, h.dx_lap hc hz i, ← h.dt_swap hc hz i,
    dx_add i isOpen_univ (row_smooth h hu i) (h.spatial hp i) hz] at hd
  unfold row at hd
  rw [dx_sum i (fun j ↦ dx j (tensor u i j)) (fun j ↦ h.spatial (tensor_smooth hu i j) j) hz] at hd
  exact hd

theorem pointwise (h : IntervalOK J) (hu : Smooth J u) (hp : Smooth J p)
    (he : SolvesOn u p J) : EqOn (lap p) (-source u) (strip J) := by
  intro z hz
  have hd : EqOn (Spatial.div u) 0 (strip J) := fun _ hy ↦ (he _ hy).1
  have hl := lap_congr hd hz
  have ht := dt_congr hd hz
  have hc (i : Fin 3) := h.spatial (smooth_component i hu) i
  unfold Spatial.div at hl ht
  rw [lap_sum h _ hc hz] at hl
  rw [time_sum h _ hc hz] at ht
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ differentiated h hu hp he hz i)
  rw [Finset.sum_sub_distrib, hl, ht, Finset.sum_add_distrib] at hh
  have hzero : lap (0 : ScalarField) z = 0 := by simp [lap, dx]
  have htzero : dt J (0 : ScalarField) z = 0 := by simp [dt]
  rw [hzero, htzero, sub_zero] at hh
  rw [Pi.neg_apply, source, lap]
  linarith only [hh]

theorem mixed_parts (h : IntervalOK J) (hφ : Test J φ) (hf : Smooth J f)
    (hs : s ∈ J) (i j : Fin 3) :
    total (φ * dx i (dx j f)) s = total (f * dx i (dx j φ)) s := by
  rw [parts h hφ (h.spatial hf j) hs i, parts h (hφ.dx h i) hf hs j, neg_neg,
    mul_comm f]
  apply total_eq _ hs
  intro y hy
  simp only [Pi.mul_apply, h.dx_swap hφ.smooth hy j i]

theorem test_source (h : IntervalOK J) (hφ : Test J φ) (hu : Smooth J u) (hs : s ∈ J) :
    total (φ * source u) s = ∑ i, ∑ j, total (tensor u i j * dx i (dx j φ)) s := by
  let F := fun i j ↦ φ * dx i (dx j (tensor u i j))
  have ht (i j) : Test J (F i j) := test_mul hφ (h.spatial (h.spatial (tensor_smooth hu i j) j) i)
  have he : φ * source u = fun z ↦ ∑ i, ∑ j, F i j z := by
    funext z
    simp only [source, Pi.mul_apply, Finset.mul_sum, F]
  rw [he, total_sum _ (fun i ↦ Test.sum (F i) (ht i)) hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [total_sum (F i) (ht i) hs]
  exact Finset.sum_congr rfl fun j _ ↦ mixed_parts h hφ (tensor_smooth hu i j) hs i j

theorem poisson (h : IntervalOK J) (hu : Smooth J u) (hp : Smooth J p) (he : SolvesOn u p J)
    (hs : s ∈ J) : Poisson (fun x ↦ u (x, s)) (fun x ↦ p (x, s)) := by
  intro ψ hψ hk
  let φ := Cut.static ψ
  have ht : Test J φ := ⟨(hψ.comp contDiff_fst).contDiffOn, tsupport ψ, hk,
    fun _ _ y hx ↦ show ψ y = 0 from image_eq_zero_of_notMem_tsupport hx⟩
  have heq : EqOn (φ * lap p) (-(φ * source u)) (strip J) := by
    intro z hz
    rw [Pi.mul_apply, pointwise h hu hp he hz, Pi.neg_apply, Pi.neg_apply, Pi.mul_apply, mul_neg]
  have hh := total_eq heq hs
  rw [lap_parts h ht hp hs, mul_comm (lap φ) p] at hh
  change total (p * lap φ) s = -∑ i, ∑ j, total (tensor u i j * dx i (dx j φ)) s
  rw [hh, ← test_source h ht hu hs]
  simp only [total, Pi.neg_apply, integral_neg]

end DoubleExp.Elliptic
