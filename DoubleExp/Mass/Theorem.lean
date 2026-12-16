module

public import DoubleExp.Mass.Powers
import Mathlib.Tactic.Linarith

/-! # Proposition 1.3 reduced to the three selection lemmas

The point used in the terminal enstrophy estimate is exactly the one obtained from
the stopping lemma. Its longitudinal position is used only at the final translation.
-/

public section
namespace DoubleExp

open Set MeasureTheory

/-- Deduction of Proposition 1.3 from Lemmas 3.1 and 5.2. -/
theorem slab_mass_of_terminal (stop : StoppingPoint) (terminal : TerminalEnstrophy) : SlabMass := by
  obtain ⟨C, A₁, hc, _, hstop⟩ := stop
  obtain ⟨A₂, _, hterm⟩ := terminal
  obtain ⟨D, hd⟩ := Mass.derivative_control
  let threshold := max 4 (max A₁ (max A₂ (max C (16 * Mass.factor D))))
  refine ⟨threshold, le_trans (by norm_num : (2 : ℝ) ≤ 4) (le_max_left _ _), ?_⟩
  intro A u p hA hclass hcrit hbad
  have data : OneScale A u p := ⟨hclass, hcrit, hbad⟩
  simp only [threshold, max_le_iff] at hA
  obtain ⟨ha, h₁, h₂, hC, hD⟩ := hA
  obtain ⟨P, hp, placed⟩ := hstop A u p h₁ data
  have ht := hterm A u p P h₂ data hp
  have hm := Mass.remove_exponential (by linarith : 2 ≤ A) data hp ht
  have hv := Mass.cubic_bound ha hd hD (Mass.shifted_clear data hp) hm
  exact hv.trans (Mass.translate_bound ha hc hC placed u)

/-- The outstanding numbered inputs to the one-scale mass theorem are precisely
the stopping lemma, backward concentration, and existence of a common regular epoch. -/
theorem slab_mass_of_selection (stop : StoppingPoint) (concentration : BackwardConcentration)
    (epoch : RegularEpoch) : SlabMass :=
  slab_mass_of_terminal stop (terminal_of_selection concentration epoch)

end DoubleExp
