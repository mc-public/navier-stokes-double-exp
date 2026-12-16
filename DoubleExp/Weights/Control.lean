module

public import DoubleExp.Weights.Majorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Domination by the unweighted energy and the backward heat residual

All estimates here are uniform in the exhaustion index, not in the parameters of the
phase. We never take a supremum of a growing phase over the whole axial line.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {V : SpaceTime → E} {W g : Scalar} {z : SpaceTime} {U : ℕ → SpaceTime → E}

def envelope (J : Set ℝ) (V : SpaceTime → E) (z : SpaceTime) : ℝ :=
  energy V z + ‖backwardHeat J V z‖ ^ 2

structure PhaseBounds (J : Set ℝ) (W g : Scalar) : Prop where
  exponential : Coeff J W (fun z ↦ exp (g z))
  amplitude : Coeff J W (weight g)
  gradient : ∀ i, Coeff J W (dx i g)
  hessian : ∀ i j, Coeff J W (dx i (dx j g))
  pot : Coeff J W (q J g)
  reduced : Coeff J W (F J g)
  residual : Coeff J W (remainder J g)
  heat : Coeff J W (backwardHeat J (F J g))

structure FirstOrder (J : Set ℝ) (W : Scalar) (U : ℕ → SpaceTime → E) : Prop where
  value : SqBound J W U
  spatial : ∀ i, SqBound J W (fun n ↦ dx i (U n))

theorem mask_smul (hu : SqBound J W U) : SqBound J W (fun n z ↦ mask n z • U n z) :=
  hu.smul (A := 1) fun n z _ _ ↦ by rw [abs_of_nonneg (bounds n z).1]; exact (bounds n z).2

theorem dx_sq_le (V : SpaceTime → E) (z : SpaceTime) (i : Fin 3) :
    ‖dx i V z‖ ^ 2 ≤ gradSq V z :=
  Finset.single_le_sum (f := fun j ↦ ‖dx j V z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem dx_mask_le (i : Fin 3) : ∃ C : ℝ, ∀ n : ℕ, ∀ z, |dx i (mask n) z| ≤ C := by
  obtain ⟨C, hc, h⟩ := derivative_bounds
  refine ⟨C, fun n z ↦ ?_⟩
  have hd := sqrt_le_sqrt (dx_sq_le (mask n) z i)
  rw [sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hd
  exact (hd.trans (h n z).1).trans (mul_le_of_le_one_right hc.le (factor_le n))

theorem energy_nonneg (V : SpaceTime → E) (z : SpaceTime) : 0 ≤ energy V z :=
  add_nonneg (sq_nonneg _) (gradSq_nonneg _ _)

theorem energy_le (J : Set ℝ) (V : SpaceTime → E) (z : SpaceTime) :
    energy V z ≤ envelope J V z := le_add_of_nonneg_right (sq_nonneg _)

theorem envelope_nonneg (J : Set ℝ) (V : SpaceTime → E) (z : SpaceTime) :
    0 ≤ envelope J V z := (energy_nonneg V z).trans (energy_le J V z)

theorem trunc_order (hV : Smooth J V) : FirstOrder J (envelope J V) (fun n ↦ trunc n V) := by
  have hv : SqBound J (envelope J V) (fun _ ↦ V) := by
    refine ⟨1, zero_le_one, fun _ z _ ↦ ?_⟩
    rw [one_mul]
    exact (le_add_of_nonneg_right (gradSq_nonneg V z)).trans (energy_le J V z)
  refine ⟨mask_smul hv, fun i ↦ ?_⟩
  have hd : SqBound J (envelope J V) (fun _ ↦ dx i V) := by
    refine ⟨1, zero_le_one, fun _ z _ ↦ ?_⟩
    rw [one_mul]
    exact (dx_sq_le V z i).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (energy_le J V z))
  obtain ⟨C, hc⟩ := dx_mask_le i
  have hm := hv.smul (c := fun n ↦ dx i (mask n)) (A := C) (fun n z _ _ ↦ hc n z)
  exact ((mask_smul hd).add hm).congr fun n _ hz ↦
    dx_smul i isOpen_univ (mask_smooth n).contDiffOn hV hz

theorem trunc_heat (h : IntervalOK J) (hV : Smooth J V) :
    SqBound J (envelope J V) (fun n ↦ backwardHeat J (trunc n V)) := by
  have ht : SqBound J (envelope J V) (fun _ ↦ backwardHeat J V) := by
    refine ⟨1, zero_le_one, fun _ z _ ↦ ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left (energy_nonneg _ _)
  have he : SqBound J (envelope J V) (fun n ↦ error J n V) := by
    obtain ⟨C, hc, hb⟩ := error_sq_bound h hV
    refine ⟨C, hc.le, fun n z hz ↦ (hb n z hz).trans ?_⟩
    have h₁ := factor_pos n
    have h₂ := factor_le n
    exact mul_le_mul (mul_le_of_le_one_right hc.le (by nlinarith)) (energy_le J V z)
      (energy_nonneg _ _) hc.le
  apply (he.add (mask_smul ht)).congr
  intro n y _
  exact (sub_add_cancel (backwardHeat J (trunc n V) y) (mask n y • backwardHeat J V y)).symm

theorem FirstOrder.weighted (hu : FirstOrder J W U) (hs : ∀ n, Smooth J (U n))
    (hg : Smooth J g) (hp : PhaseBounds J W g) :
    FirstOrder J W (fun n ↦ conjugate g (U n)) := by
  refine ⟨hu.value.scale hp.amplitude, fun i ↦ ?_⟩
  have ht := hu.value.scale (hp.amplitude.mul (hp.gradient i).half)
  exact (((hu.spatial i).scale hp.amplitude).add ht).congr fun n _ hz ↦
    dx_conjugate hg (hs n) hz i

theorem FirstOrder.grad (hu : FirstOrder J W U) : Majorized J W (fun n ↦ gradSq (U n)) :=
  Majorized.sum (fun i n z ↦ ‖dx i (U n) z‖ ^ 2) fun i ↦ (hu.spatial i).square

theorem FirstOrder.hess (hu : FirstOrder J W U) (hp : PhaseBounds J W g) :
    Majorized J W (fun n ↦ hessianTerm g (U n)) := by
  let term := fun i j n z ↦
    2 * dx i (dx j g) z * inner ℝ (dx i (U n) z) (dx j (U n) z)
  refine Majorized.sum (fun i n z ↦ ∑ j, term i j n z) fun i ↦ ?_
  exact Majorized.sum (term i) fun j ↦ ((hu.spatial i).inner (hu.spatial j)).mul
    ((coeff_const J W 2).mul (hp.hessian i j))

theorem density_bound (m : Mode) (hV : Smooth J V) (hg : Smooth J g)
    (hp : PhaseBounds J (envelope J V) g) :
    Majorized J (envelope J V) (fun n ↦ m.density J g (trunc n V)) := by
  have hv := trunc_order hV
  cases m with
  | first =>
    have hf := hv.weighted (fun n ↦ (trunc_test n hV).smooth) hg hp
    exact hf.grad.add (hf.value.square.mul hp.pot)
  | second => exact (hv.grad.add (hv.value.square.mul hp.reduced.half)).mul hp.exponential

theorem exchange_bound (m : Mode) (hV : Smooth J V) (hg : Smooth J g)
    (hp : PhaseBounds J (envelope J V) g) :
    Majorized J (envelope J V) (fun n ↦ m.exchange J g (trunc n V)) := by
  have hv := trunc_order hV
  cases m with
  | first =>
    have hf := hv.weighted (fun n ↦ (trunc_test n hV).smooth) hg hp
    exact (hf.hess hp).add (hf.value.square.mul hp.residual)
  | second => exact ((hv.hess hp).add (hv.value.square.mul hp.heat.half)).mul hp.exponential

theorem time_coeff {k : ℝ → ℝ} (hc : IsCompact J) (hk : ContinuousOn k J) (W : Scalar) :
    Coeff J W (fun z ↦ k z.2) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hk
  exact ⟨|C|, abs_nonneg _, fun _ hz _ ↦ (hC _ hz.2).trans (le_abs_self _)⟩

theorem bulk_bound (m : Mode) (h : IntervalOK J) (hc : IsCompact J) (hV : Smooth J V)
    (hg : Smooth J g) (hp : PhaseBounds J (envelope J V) g) {k k' : ℝ → ℝ}
    (hk : TimeWeight J k k') :
    Majorized J (envelope J V) (fun n ↦ m.bulk J g (trunc n V) k k') := by
  have hk₀ : ContinuousOn k J := fun t ht ↦ (hk.deriv t ht).continuousWithinAt
  have ht := (trunc_heat h hV).square.mul hp.exponential
  have hd := (density_bound m hV hg hp).mul (time_coeff hc hk.continuous _)
  exact hd.add (((exchange_bound m hV hg hp).sub ht.half).mul (time_coeff hc hk₀ _))

end DoubleExp.Conj.Cut
