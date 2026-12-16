module

public import DoubleExp.Growth.Overlap
import Mathlib.Tactic.Linarith

/-! # Returning a translated extension to the original maximal interval

On a genuine overlap the translated extension gives the same velocity and pressure
at every point. We use the old representatives before T and the new ones from T on.
The new representatives already solve the equations on a neighborhood of T.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Growth

open Set

variable {E : Type} {T S b : ℝ} {u v : Velocity} {p q : Pressure}

theorem classical_overlap (hb : b < T) (h₁ : ClassicalOn u p (Ico 0 T))
    (h₂ : ClassicalOn u p (Ico b S)) : ClassicalOn u p (Ico 0 S) := by
  intro a e hae hsub
  have ha := (hsub (left_mem_Icc.mpr hae.le)).1
  have he := (hsub (right_mem_Icc.mpr hae.le)).2
  by_cases h : e < T
  · exact h₁ _ _ hae fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt h⟩
  by_cases h' : b ≤ a
  · exact h₂ _ _ hae fun _ hx ↦ ⟨h'.trans hx.1, hx.2.trans_lt he⟩
  have hab := lt_of_not_ge h'
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  have hde := hd'.trans_le (le_of_not_gt h)
  obtain ⟨hu, hp, hns⟩ := h₁ a d (hab.trans hd) fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt hd'⟩
  obtain ⟨hv, hq, hns'⟩ := h₂ b e (hd.trans hde) fun _ hx ↦ ⟨hx.1, hx.2.trans_lt he⟩
  have hvel := smoothL2_overlap hab hd hde hu hv
  exact ⟨hvel, smoothL2_overlap hab hd hde hp hq, solves_overlap hab hd hde hvel.1 hns hns'⟩

def splice (T : ℝ) (f g : SpaceTime → E) (z : SpaceTime) := if z.2 < T then f z else g z

theorem splice_early (T : ℝ) (f g : SpaceTime → E) : EqOn (splice T f g) f (strip (Ico 0 T)) :=
  fun _ hz ↦ ite_eq_left hz.2.2

theorem splice_late {f g : SpaceTime → E} (h : EqOn g f (strip (Ico b T))) (S : ℝ) :
    EqOn (splice T f g) g (strip (Ico b S)) := by
  intro z hz
  by_cases he : z.2 < T
  · exact (ite_eq_left he).trans (h (show z ∈ strip (Ico b T) from ⟨mem_univ _, hz.2.1, he⟩)).symm
  · exact ite_eq_right he

theorem extend_overlap (hb : b < T) (ht : T < S) (hs : ClassicalOn u p (Ico 0 T))
    (he : ClassicalOn v q (Ico b S)) (hu : EqOn v u (strip (Ico b T)))
    (hp : EqOn q p (strip (Ico b T))) : ExtendsPast u p T := by
  have h₁ := splice_early T u v
  have h₂ := splice_early T p q
  exact ⟨S, ht, splice T u v, splice T p q, classical_overlap hb
    (classical_congr hs h₁ h₂) (classical_congr he (splice_late hu S) (splice_late hp S)), h₁, h₂⟩

theorem shift_back {f g : SpaceTime → E} (h : EqOn g (shift b f) (strip (Ico 0 (T - b)))) :
    EqOn (shift (-b) g) f (strip (Ico b T)) := by
  intro z hz
  have hm : (z.1, -b + z.2) ∈ strip (Ico 0 (T - b)) := by
    refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp only <;> linarith [hz.2.1, hz.2.2]
  rw [shift, h hm, shift, add_neg_cancel_left]

theorem extend_from_shift (hb : b < T) (hs : ClassicalOn u p (Ico 0 T))
    (he : ExtendsPast (shift b u) (shift b p) (T - b)) : ExtendsPast u p T := by
  obtain ⟨d, hd, v, q, hclass, hu, hp⟩ := he
  have hm : MapsTo (fun t ↦ -b + t) (Ico b (b + d)) (Ico 0 d) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  exact extend_overlap hb (by linarith : T < b + d) hs (shift_classical hclass hm)
    (shift_back hu) (shift_back hp)

end DoubleExp.Growth
