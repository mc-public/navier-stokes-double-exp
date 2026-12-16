module

public import PoolProbe.VelocityPieces
import Mathlib.Tactic.Positivity

/-! # The heat potential of a source with an integrable time envelope -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Filter Conj Smallness Radial

theorem source_envelope {F : ScalarField} {g : ℝ → ℝ} (hF : Test univ F)
    (hg : IntegrableOn g (times 1) volume) (hn : ∀ s, 0 ≤ g s)
    (h : ∀ s ∈ times 1, ∀ y, ‖F (y, s)‖ ≤ g s) {t : ℝ} (ha : -1 ≤ t) (ht : t ≤ 0)
    (x : Space) : ‖conv (lag kernel) (timeWindow F) (x, t)‖ ≤ ∫ s in times 1, g s := by
  have ht' : Ioo (-1 : ℝ) t ⊆ times 1 := by
    rw [unit_times]
    exact Ioo_subset_Ioo_right ht
  rw [source_convolution hF ha ht x, intervalIntegral.integral_of_le ha,
    ← setIntegral_congr_set (f := moving F t x) Ioo_ae_eq_Ioc]
  refine (norm_integral_le_of_norm_le (hg.mono_set ht') ?_).trans
    (setIntegral_mono_set hg (ae_of_all _ hn) (Eventually.of_forall ht'))
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo (-1 : ℝ) t)
    from measurableSet_Ioo)] with s hs
  exact orbit_bound (sub_pos.mpr hs.2) (h s (ht' hs)) x

theorem regular_potential_bound {u : Velocity} {p : Pressure} {C E : ℝ}
    (h : Core u p) (hs : SplitAt p E C) (i : Fin 3) {t : ℝ} (ha : -1 ≤ t) (ht : t ≤ 0)
    (x : Space) : ‖conv (lag kernel) (timeWindow (regularSource p i)) (x, t)‖ ≤ C * E := by
  obtain ⟨g, _, hn, hd, _, hg, hi⟩ := hs.envelope
  refine (source_envelope (regularSource_test h i) hg hn ?_ ha ht x).trans hi
  intro s _ y
  rw [regularSource, Pi.neg_apply, norm_neg, Pi.mul_apply, norm_mul,
    Real.norm_of_nonneg (velocityCut_range (y, s)).1, Real.norm_eq_abs]
  by_cases hy : y ∈ region
  · exact (mul_le_of_le_one_left (abs_nonneg _) (velocityCut_range (y, s)).2).trans (hd s y hy i)
  · have hz : velocityCut (y, s) = 0 := velocityCut_support (z := (y, s)) hy
    rw [hz, zero_mul]
    exact hn s

theorem regular_potential_linear : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i, ∀ {t : ℝ}, -1 ≤ t → t ≤ 0 → ∀ x,
      ‖conv (lag kernel) (timeWindow (regularSource p i)) (x, t)‖ ≤ C * E := by
  obtain ⟨C, hc, h⟩ := local_pressure
  exact ⟨C, hc, fun hu i _ ha ht x ↦ regular_potential_bound hu.toCore (h hu) i ha ht x⟩

end DoubleExp.Pool.HeatKernel
