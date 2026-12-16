module

public import DoubleExp.Weights.Evolution
public import DoubleExp.Weights.Forms
public import DoubleExp.Weights.Potential
import Mathlib.Tactic.Ring

/-! # Lemma 4.1: the energy identity and the two commutator forms -/

public section
noncomputable section
namespace DoubleExp

open Set MeasureTheory

namespace Conj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {g : Scalar} {f V : SpaceTime → E}

theorem hessianTerm_at (hg : Quadratic J g) (hs : s ∈ J) (V : SpaceTime → E) (x : Space) :
    hessianTerm g V (x, s) = ∑ k : Fin 3 × Fin 3,
      twiceH g s k * inner ℝ (dx k.1 V (x, s)) (dx k.2 V (x, s)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun r : ℝ ↦ r * inner ℝ (dx i V (x, s)) (dx j V (x, s)))
    (twiceH_at hg (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩) i j).symm

/-- Pair the actual commutator with f, integrating the second derivatives by parts.
The Hessian coefficients are frozen at s only inside this spatial integral. -/
theorem commutator_pairing (h : IntervalOK J) (hg : Quadratic J g) (hf : Test J f)
    (hs : s ∈ J) : pairing (commutator J g f) f s =
      (∑ k : Fin 3 × Fin 3, twiceH g s k * pairing (dx k.1 f) (dx k.2 f) s) +
      potential (remainder J g) f s := by
  let B := fun k : Fin 3 × Fin 3 ↦ twiceH g s k • dx k.1 (dx k.2 f)
  have ht (k : Fin 3 × Fin 3) : Test J (B k) :=
    ((hf.dx h k.2).dx h k.1).const_smul _
  have hr := hf.smul (smooth_remainder h hg.smooth)
  have he : pairing (commutator J g f) f s =
      pairing (remainder J g • f - fun y ↦ ∑ k, B k y) f s := by
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    exact congrArg (fun a ↦ inner ℝ a (f (x, s)))
      (commutator_eq h hg hf.smooth (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩))
  rw [he, pairing_sub hr (Test.sum B ht) hf hs, pairing_sum B ht hf hs, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold B
  rw [pairing_const, pairing_comm _ f, pairing_dx h hf (hf.dx h k.2) hs k.1, mul_neg, neg_neg]

theorem first_representation (h : IntervalOK J) (hg : Quadratic J g) (hf : Test J f)
    (hs : s ∈ J) : pairing (commutator J g f) f s = firstForm J g f s := by
  have he := integrate_form (twiceH g s) (fun k ↦ dx k.1 f) (fun k ↦ dx k.2 f)
    (fun k ↦ hf.dx h k.1) (fun k ↦ hf.dx h k.2) hf (smooth_remainder h hg.smooth) hs
  rw [commutator_pairing h hg hf hs, ← he]
  unfold firstForm
  simp_rw [hessianTerm_at hg hs]
  rfl

theorem second_representation (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hs : s ∈ J) : pairing (commutator J g (conjugate g V)) (conjugate g V) s =
      secondForm J g V s := by
  have hw := weighted_form h hg.smooth hV (smooth_remainder h hg.smooth) hs
    Prod.fst Prod.snd (twiceH g s)
  rw [commutator_pairing h hg (hV.conjugate hg.smooth) hs]
  refine hw.trans ?_
  have he (x : Space) : remainder J g (x, s) -
      (∑ k : Fin 3 × Fin 3, twiceH g s k * correction g k.1 k.2 (x, s)) =
        backwardHeat J (F J g) (x, s) / 2 :=
    corrected_potential h hg (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩)
  unfold secondForm
  simp_rw [he, hessianTerm_at hg hs]

theorem identity_at (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V) (hs : s ∈ J) :
    IdentityAt J g V s :=
  ⟨energy_eq h hg.smooth hV hs, evolution h hg.smooth hV hs,
    first_representation h hg (hV.conjugate hg.smooth) hs, second_representation h hg hV hs⟩

end Conj

/-- Lemma 4.1 with exactly the frozen statement, including arbitrary component count,
nondegenerate time interval, fixed compact spatial support and general quadratic phase. -/
theorem conjugation_identity : ConjugationIdentity := by
  intro n J g V hJ hne hV hK hg s hs
  exact Conj.identity_at ⟨hJ, hne⟩ hg ⟨hV, hK⟩ hs

end DoubleExp
