module

public import PoolProbe.Pressure
public import DoubleExp.Heat.Budget

/-! # Remaining numbered inputs after the uniform energy argument

The local smallness lemma alone now suffices for every selection lemma and
the quantitative regularity theorem. Only the blow-up conclusion also uses
the continuation proposition. Neither input is supplied here.
-/

public section
namespace DoubleExp.Pool

theorem density : GoodTime.DensityBudget := density_budget six_budget

theorem epoch (small : LocalSmallness) : RegularEpoch :=
  epoch_of_pressure small pressure_quarter

theorem target_of_local (small : LocalSmallness) : TargetBallLower :=
  target_ball_of_concentration (concentration small)

theorem terminal_of_local (small : LocalSmallness) : TerminalEnstrophy :=
  terminal_of_selection (concentration small) (epoch small)

theorem mass_of_local (small : LocalSmallness) : SlabMass := slab_mass small (epoch small)

theorem regularity_of_local (small : LocalSmallness) : Regularity :=
  regularity small (epoch small)

theorem blowup_of_local (small : LocalSmallness) (cont : Continuation) : Blowup :=
  blowup_of_regularity (regularity_of_local small) cont

end DoubleExp.Pool
