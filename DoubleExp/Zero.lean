module

public import DoubleExp.Setting

/-! # Zero solutions and restriction of classical solutions -/

public section
namespace DoubleExp

open MeasureTheory Set

private theorem smoothL2_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Set ℝ) : SmoothL2 (0 : SpaceTime → E) I := by
  refine ⟨contDiffOn_const, fun n ↦ ⟨0, ENNReal.zero_lt_top, ?_⟩⟩
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [iteratedFDerivWithin_zero]
  change eLpNorm (0 : Space → _) 2 volume ≤ 0
  exact (eLpNorm_zero (α := Space)
    (ε := ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ SpaceTime) E) (p := 2) (μ := volume)).le

private theorem solvesOn_zero (I : Set ℝ) : SolvesOn 0 0 I := by
  simp [SolvesOn, dt, lap, dx]

/-- Zero velocity and pressure form a classical solution on any time set. -/
theorem classicalOn_zero (I : Set ℝ) : ClassicalOn 0 0 I := by
  intro a b _ _
  exact ⟨smoothL2_zero (Icc a b), smoothL2_zero (Icc a b), solvesOn_zero (Icc a b)⟩

/-- The zero velocity satisfies every critical bound. -/
theorem criticalBound_zero (I : Set ℝ) (A : ℝ) : CriticalBound 0 I A := by
  intro t _
  simp [sliceNorm]

/-- The zero solution extends past every time. -/
theorem extendsPast_zero (T : ℝ) : ExtendsPast 0 0 T :=
  ⟨T + 1, lt_add_of_pos_right T zero_lt_one, 0, 0, classicalOn_zero _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A classical solution remains classical on every smaller time set. -/
theorem ClassicalOn.mono {u : Velocity} {p : Pressure} {I J : Set ℝ}
    (h : ClassicalOn u p I) (hJI : J ⊆ I) : ClassicalOn u p J :=
  fun a b hab hsub ↦ h a b hab (hsub.trans hJI)

end DoubleExp
