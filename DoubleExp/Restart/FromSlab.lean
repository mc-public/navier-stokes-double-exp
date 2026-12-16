module

public import DoubleExp.Calculus.Vorticity
public import DoubleExp.Restart.Profile

/-! # Applying Proposition 4.3 to the classical Navier–Stokes solution

The only remaining input for (5.11) is the frozen linear estimate `FiniteSlab`.
All regularity and vorticity properties of the rescaled field have been discharged.
-/

public section
namespace DoubleExp

theorem vorticity_law : VorticityLaw := by
  intro a b u p hab hu hp hns
  exact ⟨smooth_curl (uniqueDiffOn_Icc hab) hu, fun _ hz ↦ vorticity_bound hab hu hp hns hz⟩

namespace Restart

theorem normalized_controls : NormalizedControls := normalized_of_law vorticity_law

theorem propagation_of_slab (finite : FiniteSlab) : Propagation :=
  propagation_of_controls finite normalized_controls

/-- The entire restart argument in §5.2 with exactly three numbered inputs. -/
theorem terminal_of_slab (epoch : RegularEpoch) (lowerBound : TargetBallLower)
    (finite : FiniteSlab) : TerminalEnstrophy :=
  terminal_of_steps epoch lowerBound (propagation_of_slab finite)

end Restart
end DoubleExp
