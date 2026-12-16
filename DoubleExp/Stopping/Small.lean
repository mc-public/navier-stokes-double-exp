module

public import DoubleExp.Stopping.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A uniform density threshold at the top of a cylinder

The same threshold works for all positive radii on a closed solution interval. The
pressure integral is finite by continuity on a compact set containing the cylinder.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Stopping

open Set Metric MeasureTheory Real
open scoped ENNReal

variable {u : Velocity} {p : Pressure} {x : Space} {A r a b s t : ℝ}

def threshold (δ : ℝ) := (min 1 (δ / 3)) ^ 3

theorem threshold_pos {δ : ℝ} (h : 0 < δ) : 0 < threshold δ := by unfold threshold; positivity

theorem pressure_integrable (hp : Conj.Smooth (Icc a b) p) (hl : a ≤ t - r ^ 2) (hu : t ≤ b)
    (x : Space) : IntegrableOn p (cylinder x t r) volume := by
  have hc := (isCompact_closedBall x r).prod (isCompact_Icc (a := a) (b := b))
  have hsub : closedBall x r ×ˢ Icc a b ⊆ strip (Icc a b) := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hi : IntegrableOn p (closedBall x r ×ˢ Icc a b) volume :=
    (hp.continuousOn.mono hsub).integrableOn_compact hc
  exact hi.mono_set fun _ hz ↦ ⟨ball_subset_closedBall hz.1,
    hl.trans hz.2.1.le, hz.2.2.le.trans hu⟩

theorem cylinder_control (hr : 0 < r) (hl : a ≤ t - r ^ 2) (hu : t ≤ b)
    (hf : Conj.Smooth (Icc a b) u) (hp : Conj.Smooth (Icc a b) p) (x : Space) :
    localSize u p x t r ≤ cylinderMass u p x t r ^ (1 / 3 : ℝ) +
      2 * cylinderMass u p x t r ^ (2 / 3 : ℝ) := by
  have hc : ContinuousOn u (cylinder x t r) := hf.continuousOn.mono
    fun _ hz ↦ ⟨mem_univ _, hl.trans hz.2.1.le, hz.2.2.le.trans hu⟩
  exact localSize_le hr (hc.aestronglyMeasurable (measurableSet_ball.prod measurableSet_Ioo))
    (pressure_integrable hp hl hu x)

theorem cylinder_solution (hab : a < b) (hl : a ≤ t - r ^ 2) (hu : t ≤ b)
    (hf : Conj.Smooth (Icc a b) u) (hp : Conj.Smooth (Icc a b) p) (he : SolvesOn u p (Icc a b))
    (x : Space) : LocalSolution u p x t r ∧ SmoothToTop u p x t r := by
  have hi : cylinder x t r ⊆ strip (Icc a b) :=
    fun _ hz ↦ ⟨mem_univ _, hl.trans hz.2.1.le, hz.2.2.le.trans hu⟩
  have hj : topCylinder x t r ⊆ strip (Icc a b) :=
    fun _ hz ↦ ⟨mem_univ _, hl.trans hz.2.1.le, hz.2.2.trans hu⟩
  refine ⟨⟨hf.mono hi, hp.mono hi, fun z hz ↦ ?_⟩, hf.mono hj, hp.mono hj⟩
  obtain ⟨hd, hm⟩ := he z (hi hz)
  refine ⟨hd, fun i ↦ ?_⟩
  have hsub : Ioo (t - r ^ 2) t ⊆ Icc a b := fun _ h ↦ ⟨hl.trans h.1.le, h.2.le.trans hu⟩
  have ht := has_dt (uniqueDiffOn_Icc hab) (smooth_component i hf) (hi hz)
  have hdt : dt (Ioo (t - r ^ 2) t) (fun w ↦ u w i) z = dt (Icc a b) (fun w ↦ u w i) z :=
    (ht.mono hsub).derivWithin (isOpen_Ioo.uniqueDiffOn z.2 hz.2)
  rw [hdt]
  exact hm i

/-- A fixed density threshold for every radius, including cylinders touching the
final time of the given classical solution. No full-space energy size enters it. -/
theorem small_top (small : LocalSmallness) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {a b t r : ℝ} {u : Velocity} {p : Pressure} {x : Space},
      a < b → ClassicalOn u p (Icc a b) → 0 < r → a ≤ t - r ^ 2 → t ≤ b →
      cylinderMass u p x t r ≤ ENNReal.ofReal ε → scaledSize u r (x, t) ≤ 1 := by
  obtain ⟨δ, C, hd, hc, h⟩ := small
  have hp : 0 < min δ (1 / C) := by positivity
  refine ⟨threshold (min δ (1 / C)), threshold_pos hp, ?_⟩
  intro a b t r u p x hab data hr hl hu hm
  obtain ⟨hf, hg, he⟩ := data _ _ hab Subset.rfl
  have hy := (cylinder_control hr hl hu hf.1 hg.1 x).trans (small_power hp hm)
  obtain ⟨hsol, htop⟩ := cylinder_solution hab hl hu hf.1 hg.1 he x
  have hb := (h u p x t r hr hsol (hy.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).2
    htop x (mem_ball_self (by positivity))
  have hh := hb.trans (mul_le_mul_right
    (hy.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (ENNReal.ofReal C))
  rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne',
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hh
  exact hh

theorem bad_mass (small : LocalSmallness) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {A : ℝ} {u : Velocity} {p : Pressure}, OneScale A u p → BadMass u p ε := by
  obtain ⟨ε, he, h⟩ := small_top small
  refine ⟨ε, he, ?_⟩
  intro A u p data s hs x hx
  exact lt_of_not_ge fun hm ↦ not_le_of_gt hx (h (by norm_num) data.1 zero_lt_one
    (by linarith [hs.2]) (by linarith [hs.1]) hm)

end DoubleExp.Stopping
