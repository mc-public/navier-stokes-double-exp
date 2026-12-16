module

public import DoubleExp.Weights.Commutator
public import DoubleExp.Weights.Correction
import Mathlib.Tactic.Ring

/-! # The scalar correction in the second commutator form

After the time derivatives cancel, the change in potential is exactly
`Δ|∇g|²/2 + (∇g · ∇|∇g|²)/4`. We evaluate both terms algebraically, using only that
the phase has no third spatial derivatives.
-/

public section
noncomputable section
namespace DoubleExp.Conj

open Set Real

variable {J : Set ℝ} {z : SpaceTime} {g a : Scalar}

theorem q_eq (J : Set ℝ) (g : Scalar) :
    q J g = (1 / 2 : ℝ) • dt J g - (1 / 4 : ℝ) • gradSq g := by
  funext y
  change dt J g y / 2 - gradSq g y / 4 = 1 / 2 * dt J g y - 1 / 4 * gradSq g y
  ring

theorem F_eq (J : Set ℝ) (g : Scalar) : F J g = dt J g - lap g - gradSq g := rfl

theorem grad_eq (g : Scalar) : gradSq g = fun y ↦ ∑ j, (dx j g • dx j g) y := by
  funext y
  change (∑ j, ‖dx j g y‖ ^ 2) = ∑ j, dx j g y * dx j g y
  simp only [Real.norm_eq_abs, sq_abs, ← pow_two]

theorem dt_grad (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) :
    dt J (gradSq g) z = 2 * drift g (dt J g) z := by
  rw [grad_eq, time_sum h (fun j ↦ dx j g • dx j g)
    (fun j ↦ (h.spatial hg j).smul (h.spatial hg j)) hz, drift, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [time_smul h (h.spatial hg j) (h.spatial hg j) hz, h.dt_swap hg hz j]
  simp only [smul_eq_mul]
  ring

theorem dx_grad (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) (i : Fin 3) :
    dx i (gradSq g) z = ∑ j, 2 * dx j g z * dx i (dx j g) z := by
  rw [grad_eq, space_sum (fun j ↦ dx j g • dx j g)
    (fun j ↦ (h.spatial hg j).smul (h.spatial hg j)) hz i]
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_smul i isOpen_univ (h.spatial hg j) (h.spatial hg j) hz]
  simp only [smul_eq_mul]
  ring

theorem lap_grad (h : IntervalOK J) (hg : Quadratic J g) (hz : z ∈ strip J) :
    lap (gradSq g) z = ∑ i, ∑ j, 2 * dx i (dx j g) z ^ 2 := by
  have hp := h.spatial hg.smooth
  rw [grad_eq, lap_sum h (fun j ↦ dx j g • dx j g) (fun j ↦ (hp j).smul (hp j)) hz]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [lap_smul isOpen_univ h.unique (hp j) (hp j) hz, hg.lap_dx hz j]
  simp only [smul_eq_mul, mul_zero, zero_mul, zero_add, Finset.mul_sum, pow_two]

theorem lap_lap_zero (hg : Quadratic J g) (hz : z ∈ strip J) : lap (lap g) z = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : EqOn (dx i (lap g)) 0 (strip J) := fun _ hy ↦ hg.dx_lap hy i
  rw [dx_congr isOpen_univ he i hz]
  simp [dx]

theorem drift_const (r : ℝ) (g : Scalar) (ha : Smooth J a) (hz : z ∈ strip J) :
    drift g (r • a) z = r * drift g a z := by
  unfold drift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [space_const r ha hz i]
  simp only [smul_eq_mul]
  ring

theorem remainder_expand (h : IntervalOK J) (hg : Smooth J g) (hz : z ∈ strip J) :
    remainder J g z = dt J (dt J g) z / 2 - dt J (gradSq g) z / 4 -
      (drift g (dt J g) z / 2 - drift g (gradSq g) z / 4) := by
  have hl : Smooth J ((1 / 2 : ℝ) • dt J g) := contDiffOn_const.smul (h.temporal hg)
  have hr : Smooth J ((1 / 4 : ℝ) • gradSq g) := contDiffOn_const.smul (h.grad_sq hg)
  rw [remainder, Pi.sub_apply, q_eq, time_sub h hl hr hz, drift_sub g hl hr hz,
    time_const _ h (h.temporal hg) hz, time_const _ h (h.grad_sq hg) hz,
    drift_const _ g (h.temporal hg) hz, drift_const _ g (h.grad_sq hg) hz]
  simp only [smul_eq_mul]
  ring

theorem heat_F_expand (h : IntervalOK J) (hg : Quadratic J g) (hz : z ∈ strip J) :
    backwardHeat J (F J g) z =
      dt J (dt J g) z - dt J (gradSq g) z - lap (gradSq g) z := by
  have ht := h.temporal hg.smooth
  have hl := h.laplacian hg.smooth
  have hd : Smooth J (dt J g - lap g) := ht.sub hl
  have hp := h.grad_sq hg.smooth
  rw [backwardHeat, F_eq, time_sub h hd hp hz, time_sub h ht hl hz,
    lap_difference h hd hp hz, lap_difference h ht hl hz, h.dt_lap hg.smooth hz,
    lap_lap_zero hg hz]
  ring

theorem correction_contraction (h : IntervalOK J) (hg : Quadratic J g) (hz : z ∈ strip J) :
    (∑ k : Fin 3 × Fin 3, twiceH g z.2 k * correction g k.1 k.2 z) =
      lap (gradSq g) z / 2 + drift g (gradSq g) z / 4 := by
  rw [Fintype.sum_prod_type, lap_grad h hg hz, drift, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx_grad h hg.smooth hz i, smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [twiceH_at hg hz i j, correction]
  ring

theorem corrected_potential (h : IntervalOK J) (hg : Quadratic J g) (hz : z ∈ strip J) :
    remainder J g z - (∑ k : Fin 3 × Fin 3, twiceH g z.2 k * correction g k.1 k.2 z) =
      backwardHeat J (F J g) z / 2 := by
  rw [remainder_expand h hg.smooth hz, correction_contraction h hg hz, heat_F_expand h hg hz,
    dt_grad h hg.smooth hz]
  ring

end DoubleExp.Conj
