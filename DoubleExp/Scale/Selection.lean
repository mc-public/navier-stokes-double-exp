module

public import DoubleExp.Scale.Theorem
public import DoubleExp.Mass.Theorem

/-! # Input list for the regularity bound after the one-scale reduction -/

public section
namespace DoubleExp

/-- Theorem 1.1, including the inner coefficient one, from the three selection lemmas. -/
theorem regularity_of_selection (stop : StoppingPoint) (seed : BackwardConcentration)
    (epoch : RegularEpoch) : Regularity :=
  regularity_of_mass (slab_mass_of_selection stop seed epoch)

end DoubleExp
