module

public import DoubleExp.Weights.Correction
import Mathlib.Tactic.Ring

/-! # Finite contractions of the derivative-pair identity

The diagonal contraction yields the energy. A second application, with coefficients
given by twice the (spatially constant) Hessian, will yield the second commutator form.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open MeasureTheory Set Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {g a : Scalar} {f V : SpaceTime → E}
  {ι : Type} [Fintype ι]

theorem integrate_form (c : ι → ℝ) (U W : ι → SpaceTime → E)
    (hU : ∀ k, Test J (U k)) (hW : ∀ k, Test J (W k)) (hf : Test J f)
    (ha : Smooth J a) (hs : s ∈ J) :
    (∫ x : Space, (∑ k, c k * inner ℝ (U k (x, s)) (W k (x, s))) +
      a (x, s) * ‖f (x, s)‖ ^ 2) =
      (∑ k, c k * pairing (U k) (W k) s) + potential a f s := by
  let terms := fun k (x : Space) ↦ c k * inner ℝ (U k (x, s)) (W k (x, s))
  have hi (k : ι) : Integrable (terms k) volume :=
    (((hU k).pair (hW k).smooth).integrable hs).const_mul (c k)
  have hp : Integrable (fun x : Space ↦ a (x, s) * ‖f (x, s)‖ ^ 2) volume :=
    (hf.norm_sq.smul ha).integrable hs
  rw [integral_add (integrable_finsetSum _ (fun k _ ↦ hi k)) hp, potential_eq,
    integral_finsetSum _ (fun k _ ↦ hi k)]
  simp only [terms, pairing, integral_const_mul]

theorem weighted_form (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V)
    (ha : Smooth J a) (hs : s ∈ J) (i j : ι → Fin 3) (c : ι → ℝ) :
    let f := conjugate g V
    (∑ k, c k * pairing (dx (i k) f) (dx (j k) f) s) + potential a f s =
    ∫ x : Space, exp (g (x, s)) *
      ((∑ k, c k * inner ℝ (dx (i k) V (x, s)) (dx (j k) V (x, s))) +
        (a (x, s) - ∑ k, c k * correction g (i k) (j k) (x, s)) * ‖V (x, s)‖ ^ 2) := by
  let f := conjugate g V
  let R := fun k ↦ c k • correction g (i k) (j k)
  let r : Scalar := fun z ↦ ∑ k, R k z
  have hf : Test J f := hV.conjugate hg
  have hR (k : ι) : Smooth J (R k) :=
    contDiffOn_const.smul (smooth_correction h hg (i k) (j k))
  have hr : Smooth J r := ContDiffOn.sum (f := R) fun k _ ↦ hR k
  have hv (k : Fin 3) := (hV.dx h k).conjugate hg
  have hm := integrate_form (a := a - r) c _ _ (fun k ↦ hv (i k)) (fun k ↦ hv (j k))
    hf (ha.sub hr) hs
  dsimp only
  simp_rw [pairing_derivatives h hg hV hs, mul_sub]
  rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, add_sub_assoc]
  have hp : (∑ k, c k * potential (correction g (i k) (j k)) f s) = potential r f s := by
    rw [potential_sum R hR hf hs]
    exact Finset.sum_congr rfl fun k _ ↦ (potential_const (c k) _ _ _).symm
  rw [hp, ← potential_sub ha hr hf hs, ← hm]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change (∑ k, c k * inner ℝ (weight g (x, s) • dx (i k) V (x, s))
      (weight g (x, s) • dx (j k) V (x, s))) +
    (a (x, s) - ∑ k, c k * correction g (i k) (j k) (x, s)) *
      ‖weight g (x, s) • V (x, s)‖ ^ 2 = _
  dsimp only
  rw [mul_add (exp _), Finset.mul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, weight_sq]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (weight g _) (weight g _),
      ← pow_two, weight_sq]
    ring
  · ring

theorem energy_coeff (J : Set ℝ) (g : Scalar) (z : SpaceTime) :
    q J g z - ∑ i, correction g i i z = F J g z / 2 := by
  simp only [q, correction, F, gradSq, lap, Real.norm_eq_abs, sq_abs, ← pow_two,
    Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- The weighted energy formula, valid before the quadratic specialization. -/
theorem energy_eq (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) (hs : s ∈ J) :
    let f := conjugate g V
    pairing (A J g f) f s = energyForm J g V s := by
  let f := conjugate g V
  have hf : Test J f := hV.conjugate hg
  have he := weighted_form h hg hV (h.smooth_q hg) hs id id (fun _ ↦ 1)
  simp only [id, one_mul, real_inner_self_eq_norm_sq, energy_coeff] at he
  change pairing (-lap f + q J g • f) f s = _
  rw [pairing_add (hf.lap h).neg (hf.smul (h.smooth_q hg)) hf hs, pairing_neg,
    pairing_lap h hf hf hs, neg_neg]
  exact he

end DoubleExp.Conj
