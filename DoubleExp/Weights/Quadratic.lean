module

public import DoubleExp.Weights.Regular
import Mathlib.Tactic.Ring

/-! # Spatial derivatives of a general quadratic phase

No symmetrization of the input coefficient array is needed. At a fixed time the
directional derivative is a constant plus a continuous linear functional. Applying the
second spatial derivative thus gives a spatial constant, including at time endpoints.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set

namespace Polynomial

abbrev Index := Fin 3
abbrev Form := Space →L[ℝ] ℝ

def axis (i : Index) : Space := EuclideanSpace.single i 1
def coord (i : Index) : Form := EuclideanSpace.proj i

def polynomial (a : ℝ) (b : Index → ℝ) (c : Index → Index → ℝ) (x : Space) : ℝ :=
  a + (∑ i, b i * x i) + ∑ i, ∑ j, c i j * x i * x j

def linear (b : Index → ℝ) : Form := ∑ i, b i • coord i

def bilinear (c : Index → Index → ℝ) (x : Space) : Form :=
  ∑ i, ∑ j, c i j • (x i • coord j + x j • coord i)

theorem bilinear_swap (c : Index → Index → ℝ) (x y : Space) :
    bilinear c x y = bilinear c y x := by
  simp only [bilinear, sum_apply, smul_apply, add_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change c i j * (x i * y j + x j * y i) = c i j * (y i * x j + y j * x i)
  ring

theorem derivative (a : ℝ) (b : Index → ℝ) (c : Index → Index → ℝ) (x : Space) :
    HasFDerivAt (polynomial a b c) (linear b + bilinear c x) x := by
  have hp (i : Index) : HasFDerivAt (coord i) (coord i) x := (coord i).hasFDerivAt
  have hl : HasFDerivAt (fun y : Space ↦ ∑ i, b i * y i) (linear b) x :=
    HasFDerivAt.fun_sum (A := fun i (y : Space) ↦ b i * y i) (A' := fun i ↦ b i • coord i)
      fun i _ ↦ (hp i).const_mul (b i)
  have hq : HasFDerivAt (fun y : Space ↦ ∑ i, ∑ j, c i j * (y i * y j)) (bilinear c x) x := by
    unfold bilinear
    exact HasFDerivAt.fun_sum (A := fun i (y : Space) ↦ ∑ j, c i j * (y i * y j)) fun i _ ↦
      HasFDerivAt.fun_sum (A := fun j (y : Space) ↦ c i j * (y i * y j)) fun j _ ↦
        ((hp i).fun_mul (hp j)).const_mul (c i j)
  change HasFDerivAt (fun y : Space ↦ a + (∑ i, b i * y i) +
    ∑ i, ∑ j, c i j * y i * y j) _ x
  simp only [mul_assoc]
  exact (hl.const_add a).fun_add hq

end Polynomial

open DoubleExp.Conj.Polynomial

variable {J : Set ℝ} {g : Scalar} {s : ℝ}

theorem Quadratic.hessian_constant (hg : Quadratic J g) (hs : s ∈ J) (i j : Fin 3) :
    ∃ C : ℝ, ∀ x : Space, dx i (dx j g) (x, s) = C := by
  obtain ⟨a, b, c, _, _, _, h⟩ := hg
  let b₀ := fun k ↦ b k s
  let c₀ := fun k l ↦ c k l s
  have he : (fun y ↦ g (y, s)) = polynomial (a s) b₀ c₀ := funext (h s hs)
  have hd : (fun y ↦ dx j g (y, s)) = fun y ↦ linear b₀ (axis j) + bilinear c₀ (axis j) y := by
    funext y
    change fderiv ℝ (fun x ↦ g (x, s)) y (axis j) = _
    rw [he, (derivative _ _ _ _).fderiv, add_apply, bilinear_swap]
  refine ⟨bilinear c₀ (axis j) (axis i), fun x ↦ ?_⟩
  change fderiv ℝ (fun y ↦ dx j g (y, s)) x (axis i) = _
  have hlin : HasFDerivAt (bilinear c₀ (axis j)) (bilinear c₀ (axis j)) x :=
    (bilinear c₀ (axis j)).hasFDerivAt
  rw [hd, (hlin.const_add (linear b₀ (axis j))).fderiv]

theorem Quadratic.lap_constant (hg : Quadratic J g) (hs : s ∈ J) :
    ∃ C : ℝ, ∀ x : Space, lap g (x, s) = C := by
  choose C hC using fun i ↦ hg.hessian_constant hs i i
  exact ⟨∑ i, C i, fun _ ↦ Finset.sum_congr rfl fun i _ ↦ hC i _⟩

theorem Quadratic.third (hg : Quadratic J g) {z : SpaceTime} (hz : z ∈ strip J)
    (i j k : Fin 3) : dx i (dx j (dx k g)) z = 0 := by
  obtain ⟨C, hC⟩ := hg.hessian_constant hz.2 j k
  rw [dx, funext hC, fderiv_fun_const]
  rfl

theorem Quadratic.dx_lap (hg : Quadratic J g) {z : SpaceTime} (hz : z ∈ strip J)
    (i : Fin 3) : dx i (lap g) z = 0 := by
  obtain ⟨C, hC⟩ := hg.lap_constant hz.2
  rw [dx, funext hC, fderiv_fun_const]
  rfl

theorem Quadratic.lap_dx (hg : Quadratic J g) {z : SpaceTime} (hz : z ∈ strip J)
    (i : Fin 3) : lap (dx i g) z = 0 := by
  exact Finset.sum_eq_zero fun j _ ↦ hg.third hz j j i

end DoubleExp.Conj
