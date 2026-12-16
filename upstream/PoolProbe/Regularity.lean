module

public import PoolProbe.Smallness
public import PoolProbe.Closure

/-! # Unconditional selection, mass and quantitative regularity

The theorem names here have the frozen proposition types themselves. The
separate implication for blow-up still needs the continuation proposition.
-/

public section
namespace DoubleExp.Proved

theorem stopping : StoppingPoint := Pool.stopping Pool.local_smallness

theorem concentration : BackwardConcentration := Pool.concentration Pool.local_smallness

theorem epoch : RegularEpoch := Pool.epoch Pool.local_smallness

theorem target : TargetBallLower := target_ball_of_concentration concentration

theorem terminal : TerminalEnstrophy := terminal_of_selection concentration epoch

theorem mass : SlabMass := slab_mass_of_selection stopping concentration epoch

theorem regularity : Regularity := regularity_of_mass mass

theorem blowup_of_continuation (h : Continuation) : Blowup := blowup_of_regularity regularity h

end DoubleExp.Proved
