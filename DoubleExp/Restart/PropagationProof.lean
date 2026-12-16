module

public import DoubleExp.Restart.FromSlab
public import DoubleExp.Slab.Theorem

/-! # Discharging the finite-slab input in the restart proof -/

public section
namespace DoubleExp.Restart

/-- Equation (5.11) on every active node. -/
theorem propagation : Propagation := propagation_of_slab finite_slab

/-- The remaining two inputs to Lemma 5.2 are precisely Lemmas 3.3 and 5.1. -/
theorem terminal_of_lower (epoch : RegularEpoch) (lowerBound : TargetBallLower) :
    TerminalEnstrophy := terminal_of_steps epoch lowerBound propagation

end DoubleExp.Restart
