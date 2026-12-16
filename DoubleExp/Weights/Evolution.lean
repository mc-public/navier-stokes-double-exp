module

public import DoubleExp.Weights.Time
public import DoubleExp.Weights.Pairing
import Mathlib.Tactic.Ring

/-! # Evolution of the weighted energy, including the two endpoint derivatives -/

public section
noncomputable section
namespace DoubleExp.Conj

open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {f v V : SpaceTime → E} {g : Scalar}

theorem polarization (hf : Test J f) (hv : Test J v) (hs : s ∈ J) :
    square (f + v) s / 2 - square (f - v) s / 2 = 2 * pairing f v s := by
  rw [← pairing_self, ← pairing_self, pairing_add hf hv (hf.add hv) hs,
    pairing_sub hf hv (hf.sub hv) hs, pairing_comm f (f + v), pairing_comm v (f + v),
    pairing_comm f (f - v), pairing_comm v (f - v), pairing_add hf hv hf hs,
    pairing_add hf hv hv hs, pairing_sub hf hv hf hs, pairing_sub hf hv hv hs,
    pairing_comm v f]
  ring

theorem comm_pair (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hs : s ∈ J) :
    pairing (commutator J g f) f s =
      pairing (dt J (A J g f)) f s + pairing (A J g f) (dt J f) s -
      2 * pairing (D J g f) (A J g f) s := by
  have ha := hf.apply_A h hg
  have hd := hf.apply_D h hg
  rw [commutator, pairing_sub (ha.apply_D h hg) (hd.apply_A h hg) hf hs,
    A_symmetric h hg hd hf hs, pairing_comm (A J g f) (dt J f)]
  have he := D_skew h hg ha hf hs
  exact sub_eq_iff_eq_add.mpr (by rw [← he]; ring)

theorem difference_square (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) (hs : s ∈ J) :
    square (D J g (conjugate g V) - A J g (conjugate g V)) s =
      square (conjugate g (backwardHeat J V)) s := by
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  exact congrArg (fun w : E ↦ ‖w‖ ^ 2)
    (pointwise h hg hV.smooth (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩))

/-- This part of Lemma 4.1 does not use the polynomial degree of the weight. -/
theorem evolution (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V) (hs : s ∈ J) :
    let f := conjugate g V
    HasDerivWithinAt (pairing (A J g f) f) (pairing (commutator J g f) f s +
      square (D J g f + A J g f) s / 2 - square (conjugate g (backwardHeat J V)) s / 2) J s := by
  have hf := hV.conjugate hg
  have ha := hf.apply_A h hg
  have hd := hf.apply_D h hg
  dsimp only
  rw [← difference_square h hg hV hs, add_sub_assoc, polarization hd ha hs,
    comm_pair h hg hf hs, sub_add_cancel]
  exact pairing_derivative h ha hf hs

end DoubleExp.Conj
