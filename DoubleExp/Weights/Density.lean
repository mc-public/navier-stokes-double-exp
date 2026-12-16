module

public import DoubleExp.Weights.Identity
import Mathlib.Tactic.Ring

/-! # Two local forms of the weighted estimate

The raw energy densities are not equal pointwise. Only their spatial integrals agree.
The resulting first-order densities can be used after dropping the positive square.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set MeasureTheory Real

inductive Mode where
  | first
  | second

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Mode.density (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) : Scalar :=
  match m with
  | .first => fun z ↦ gradSq (conjugate g V) z + q J g z * ‖conjugate g V z‖ ^ 2
  | .second => fun z ↦ exp (g z) * (gradSq V z + F J g z / 2 * ‖V z‖ ^ 2)

def Mode.exchange (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) : Scalar :=
  match m with
  | .first => fun z ↦ hessianTerm g (conjugate g V) z +
      remainder J g z * ‖conjugate g V z‖ ^ 2
  | .second => fun z ↦ exp (g z) *
      (hessianTerm g V z + backwardHeat J (F J g) z / 2 * ‖V z‖ ^ 2)

def heatCost (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) : Scalar :=
  fun z ↦ exp (g z) * ‖backwardHeat J V z‖ ^ 2

def Mode.bulk (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E)
    (h h' : ℝ → ℝ) (z : SpaceTime) : ℝ :=
  h' z.2 * m.density J g V z + h z.2 * (m.exchange J g V z - heatCost J g V z / 2)

def total (v : Scalar) (s : ℝ) : ℝ := ∫ y : Space, v (y, s)

variable {J : Set ℝ} {s : ℝ} {g : Scalar} {f V : SpaceTime → E}

theorem Test.hessian (hf : Test J f) (h : IntervalOK J) (hg : Smooth J g) :
    Test J (hessianTerm g f) := by
  apply Test.sum (fun i z ↦ ∑ j, 2 * DoubleExp.dx i (DoubleExp.dx j g) z *
    inner ℝ (DoubleExp.dx i f z) (DoubleExp.dx j f z))
  intro i
  apply Test.sum (fun j z ↦ 2 * DoubleExp.dx i (DoubleExp.dx j g) z *
    inner ℝ (DoubleExp.dx i f z) (DoubleExp.dx j f z))
  intro j
  have hm : Smooth J (fun z ↦ 2 * DoubleExp.dx i (DoubleExp.dx j g) z) :=
    contDiffOn_const.mul (h.spatial (h.spatial hg j) i)
  exact ((hf.dx h i).pair (hf.dx h j).smooth).smul hm

theorem test_density (m : Mode) (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) :
    Test J (m.density J g V) := by
  cases m with
  | first =>
    have hf := hV.conjugate hg
    exact (hf.grad_sq h).add (hf.norm_sq.smul (h.smooth_q hg))
  | second =>
    have hp := hV.norm_sq.smul ((h.smooth_F hg).div_const 2)
    exact ((hV.grad_sq h).add hp).smul hg.exp

theorem test_exchange (m : Mode) (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) :
    Test J (m.exchange J g V) := by
  cases m with
  | first =>
    have hf := hV.conjugate hg
    exact (hf.hessian h hg).add (hf.norm_sq.smul (smooth_remainder h hg))
  | second =>
    have hF := h.smooth_F hg
    have ht : Smooth J (backwardHeat J (F J g)) := (h.temporal hF).add (h.laplacian hF)
    exact ((hV.hessian h hg).add (hV.norm_sq.smul (ht.div_const 2))).smul hg.exp

theorem test_heatCost (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) :
    Test J (heatCost J g V) := (hV.heat h).norm_sq.smul hg.exp

theorem density_first (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hs : s ∈ J) :
    pairing (A J g f) f s = ∫ x : Space, gradSq f (x, s) + q J g (x, s) * ‖f (x, s)‖ ^ 2 := by
  have he := integrate_form (fun _ : Fin 3 ↦ (1 : ℝ)) _ _ (hf.dx h) (hf.dx h) hf
    (h.smooth_q hg) hs
  simp only [one_mul, real_inner_self_eq_norm_sq] at he
  change pairing (-lap f + q J g • f) f s = _
  rw [pairing_add (hf.lap h).neg (hf.smul (h.smooth_q hg)) hf hs, pairing_neg,
    pairing_lap h hf hf hs, neg_neg]
  exact he.symm

theorem total_density (m : Mode) (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V)
    (hs : s ∈ J) : total (m.density J g V) s =
      pairing (A J g (conjugate g V)) (conjugate g V) s := by
  cases m with
  | first => exact (density_first h hg (hV.conjugate hg) hs).symm
  | second => exact (energy_eq h hg hV hs).symm

theorem total_exchange (m : Mode) (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hs : s ∈ J) : total (m.exchange J g V) s =
      pairing (commutator J g (conjugate g V)) (conjugate g V) s := by
  cases m with
  | first => exact (first_representation h hg (hV.conjugate hg.smooth) hs).symm
  | second => exact (second_representation h hg hV hs).symm

theorem total_heatCost (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) (s : ℝ) :
    total (heatCost J g V) s = square (conjugate g (backwardHeat J V)) s := by
  unfold total heatCost square
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change exp (g (x, s)) * ‖backwardHeat J V (x, s)‖ ^ 2 =
    ‖weight g (x, s) • backwardHeat J V (x, s)‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, weight_sq]

theorem integrate_bulk (m : Mode) (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hs : s ∈ J) (k k' : ℝ → ℝ) :
    let f := conjugate g V
    total (m.bulk J g V k k') s = k' s * pairing (A J g f) f s +
      k s * (pairing (commutator J g f) f s - square (conjugate g (backwardHeat J V)) s / 2) := by
  have he := (test_density m h hg.smooth hV).integrable hs
  have hc := (test_exchange m h hg.smooth hV).integrable hs
  have ht := (test_heatCost h hg.smooth hV).integrable hs
  dsimp only
  rw [← total_density m h hg.smooth hV hs, ← total_exchange m h hg hV hs,
    ← total_heatCost]
  unfold total Mode.bulk
  have hd : Integrable (fun x ↦ m.exchange J g V (x, s) - heatCost J g V (x, s) / 2) volume :=
    hc.sub (ht.div_const 2)
  dsimp only
  rw [integral_add (he.const_mul _) (hd.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hc (ht.div_const 2), integral_div]

end DoubleExp.Conj
