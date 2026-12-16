module

public import DoubleExp.Gauss.Phase
import Mathlib.Tactic.Ring

/-! # Spatial derivatives of the axial and radial Gaussians

Only the active spatial coordinates enter the Hessian. We keep the full gradient in
the energy throughout, including the other two derivatives in the axial case.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open Real Conj

def proj (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

def radiusDiff (m : Geometry) (y : Space) : Space →L[ℝ] ℝ :=
  ∑ i, flag m i • (y i • proj i + y i • proj i)

theorem radius_derivative (m : Geometry) (y : Space) :
    HasFDerivAt (fun x ↦ m.radius x ^ 2) (radiusDiff m y) y := by
  have h (i : Fin 3) : HasFDerivAt (proj i) (proj i) y := (proj i).hasFDerivAt
  simp_rw [radius_sq]
  unfold radiusDiff
  exact HasFDerivAt.fun_sum (A := fun i (x : Space) ↦ flag m i * (x i * x i))
    fun i _ ↦ ((h i).fun_mul (h i)).const_mul (flag m i)

theorem proj_single (i j : Fin 3) :
    proj j (EuclideanSpace.single i 1) = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem radiusDiff_axis (m : Geometry) (y : Space) (i : Fin 3) :
    radiusDiff m y (EuclideanSpace.single i 1) = 2 * flag m i * y i := by
  simp only [radiusDiff, sum_apply, smul_apply, add_apply, smul_eq_mul, proj_single]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp; ring
  · intro j _ hji
    simp [hji]

theorem phase_dx (m : Geometry) (r σ : ℝ) (i : Fin 3) :
    dx i (phase m r σ) = fun p ↦ (2 * coeff σ p.2 * flag m i) * p.1 i := by
  funext p
  have he := ((radius_derivative m p.1).const_mul (coeff σ p.2)).const_add (scalar m r σ p.2)
  change fderiv ℝ (fun x ↦ scalar m r σ p.2 + coeff σ p.2 * m.radius x ^ 2) p.1
    (EuclideanSpace.single i 1) = _
  rw [he.fderiv, smul_apply, smul_eq_mul, radiusDiff_axis]
  ring

theorem phase_hessian (m : Geometry) (r σ : ℝ) (i j : Fin 3) (p : SpaceTime) :
    dx i (dx j (phase m r σ)) p = if j = i then 2 * coeff σ p.2 * flag m i else 0 := by
  rw [phase_dx]
  have hp : HasFDerivAt (proj j) (proj j) p.1 := (proj j).hasFDerivAt
  have he := hp.const_mul (2 * coeff σ p.2 * flag m j)
  change fderiv ℝ (fun x ↦ (2 * coeff σ p.2 * flag m j) * proj j x) p.1
    (EuclideanSpace.single i 1) = _
  rw [he.fderiv, smul_apply, smul_eq_mul, proj_single]
  by_cases hij : j = i <;> simp [hij]

theorem phase_lap (m : Geometry) (r σ : ℝ) (p : SpaceTime) :
    lap (phase m r σ) p = -(dim m) / (2 * z σ p.2) := by
  simp only [lap, phase_hessian, ↓reduceIte, ← Finset.mul_sum, flag_sum]
  unfold coeff
  ring

theorem phase_grad (m : Geometry) (r σ : ℝ) (p : SpaceTime) :
    gradSq (phase m r σ) p = m.radius p.1 ^ 2 / (4 * z σ p.2 ^ 2) := by
  rw [gradSq, radius_sq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [phase_dx, Real.norm_eq_abs, sq_abs]
  simp only [mul_pow, flag_sq, coeff]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def activeGrad (m : Geometry) (V : SpaceTime → E) (p : SpaceTime) : ℝ :=
  ∑ i, flag m i * ‖dx i V p‖ ^ 2

theorem activeGrad_le (m : Geometry) (V : SpaceTime → E) (p : SpaceTime) :
    activeGrad m V p ≤ gradSq V p :=
  Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sq_nonneg _) (flag_range m i).2

theorem hessian_term (m : Geometry) (r σ : ℝ) (V : SpaceTime → E) (p : SpaceTime) :
    hessianTerm (phase m r σ) V p = -(activeGrad m V p) / z σ p.2 := by
  rw [hessianTerm, activeGrad, ← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [phase_hessian, ite_eq_left rfl, real_inner_self_eq_norm_sq, coeff]
    ring
  · intro j _ hji
    rw [phase_hessian, ite_eq_right hji, mul_zero, zero_mul]

end DoubleExp.Gauss
