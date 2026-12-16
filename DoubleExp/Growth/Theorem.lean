module

public import DoubleExp.Growth.Integral
public import DoubleExp.Growth.Splice

/-! # The double-logarithmic criterion from the quantitative and continuation bounds

The translated solution is used only on a terminal interval. Both members of the pair
are transported back, so maximality is contradicted in the original pointwise sense.
-/

public section
namespace DoubleExp

open Set

theorem Growth.critical (reg : Regularity) (cont : Continuation) {T : ℝ} {u : Velocity}
    {p : Pressure} (ht : 0 < T) (hs : ClassicalOn u p (Ico 0 T)) (hn : ¬ ExtendsPast u p T) :
    Growth.Critical u T := by
  by_contra hf
  obtain ⟨b, hb, he⟩ := Growth.extend_tail reg cont ht hs hf
  exact hn (Growth.extend_from_shift hb.2 hs he)

/-- Theorem 1.2 from Theorem 1.1 and Proposition B.1, with no separate assumption
about early-time bounds or the existence of a sequence of high-norm slices. -/
theorem blowup_of_regularity (reg : Regularity) (cont : Continuation) : Blowup := by
  intro T u p ht hs hn
  have hc := Growth.critical reg cont ht hs hn
  exact ⟨hc, fun _ _ hg ↦ Growth.subcritical ht hc hg⟩

/-- The two conditional conclusions share the same three selection inputs. The
continuation theorem is invoked only for the blow-up criterion. -/
theorem blowup_of_selection (stop : StoppingPoint) (seed : BackwardConcentration)
    (epoch : RegularEpoch) (cont : Continuation) : Blowup :=
  blowup_of_regularity (regularity_of_selection stop seed epoch) cont

end DoubleExp
