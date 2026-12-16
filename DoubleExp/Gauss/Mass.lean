module

public import DoubleExp.Gauss.Coercivity
public import DoubleExp.Gauss.Cutoff
public import DoubleExp.Gauss.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform spatial mass and admissibility of the localized Gaussian test field -/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open MeasureTheory Set Metric Real Conj.Cut
open scoped ENNReal

def volumeFactor : ℝ := 2 + (volume (ball (0 : Space) 1)).toReal
def cap (r M : ℝ) : ℝ := volumeFactor * M ^ 2 * r ^ 3

variable {m : Geometry} {r σ M s K : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : SpaceTime → E}

theorem volumeFactor_ge : 2 ≤ volumeFactor := le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem cap_nonneg (hr : 100 ≤ r) (M : ℝ) : 0 ≤ cap r M := by
  have hv : 0 ≤ volumeFactor := by linarith [volumeFactor_ge]
  have h : 0 ≤ r := by linarith
  unfold cap
  positivity

theorem radial_region (r : ℝ) : Geometry.radial.region r = ball 0 r := by
  ext x
  exact mem_ball_zero_iff.symm

theorem mass_bound (hr : 100 ≤ r) (hw : GaussianInput m r M w) (hs : s ∈ times) :
    (∫⁻ y in m.region r, ENNReal.ofReal (energy w (y, s))) ≤ ENNReal.ofReal (cap r M) := by
  have h₀ : 0 < r := by linarith
  obtain ⟨hv, _, hm⟩ := hw
  specialize hm s hs
  cases m with
  | axial =>
    rw [axial_region] at hv ⊢
    have he := slab_mass_le (M := ENNReal.ofReal (M ^ 2)) time_ok hs hv
      (fun x hx ↦ hm x (abs_lt.mpr hx))
    refine he.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcube : r ≤ r ^ 3 := by nlinarith [mul_nonneg h₀.le (show 0 ≤ r ^ 2 - 1 by nlinarith)]
    have hlen : r - -r ≤ volumeFactor * r ^ 3 := by
      linarith only [hcube, mul_le_mul_of_nonneg_right volumeFactor_ge (pow_pos h₀ 3).le]
    exact (mul_le_mul_of_nonneg_left hlen (sq_nonneg M)).trans_eq (by unfold cap; ring)
  | radial =>
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (M ^ 2))
      (region_open .radial r).measurableSet
      (fun x hx ↦ ENNReal.ofReal_le_ofReal (hm x hx))).trans ?_
    rw [setLIntegral_const, radial_region, Measure.addHaar_ball_of_pos volume _ h₀,
      show Module.finrank ℝ Space = 3 by simp [Space]]
    have hc : volume (ball (0 : Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
    rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (pow_pos h₀ 3).le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold cap volumeFactor
    linarith only [mul_nonneg (sq_nonneg M) (pow_pos h₀ 3).le]

theorem energy_continuous (hw : GaussianInput m r M w) (hs : s ∈ times) :
    ContinuousOn (fun y ↦ energy w (y, s)) (m.region r) :=
  (energy_smooth time_ok (region_open m r) hw.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hy ↦ ⟨hy, hs⟩)

theorem slice_mass (hr : 100 ≤ r) (hw : GaussianInput m r M w) (hs : s ∈ times) :
    IntegrableOn (fun y ↦ energy w (y, s)) (m.region r) volume ∧
      (∫ y in m.region r, energy w (y, s)) ≤ cap r M := by
  have hb := mass_bound hr hw hs
  have hm := (energy_continuous hw hs).aestronglyMeasurable (μ := volume)
    (region_open m r).measurableSet
  have hn : 0 ≤ᵐ[volume.restrict (m.region r)] (fun y ↦ energy w (y, s)) :=
    ae_of_all _ fun _ ↦ energy_nonneg _ _
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (cap_nonneg hr M))

theorem compact_phase {g W : Conj.Scalar} (hg : Conj.Smooth times g)
    (hr : ∀ p ∈ strip times, W p ≠ 0 → ‖p.1‖ < r) : PhaseBounds times W g := by
  have hb {a : Conj.Scalar} (ha : Conj.Smooth times a) : Coeff times W a := by
    have hc := (isCompact_closedBall (0 : Space) r).prod (show IsCompact times from isCompact_Icc)
    have hsub : closedBall (0 : Space) r ×ˢ times ⊆ strip times :=
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (ha.continuousOn.mono hsub)
    exact ⟨|C|, abs_nonneg _, fun p hp hn ↦
      (hC p ⟨mem_closedBall_zero_iff.mpr (hr p hp hn).le, hp.2⟩).trans (le_abs_self _)⟩
  have h := time_ok
  have hF := h.smooth_F hg
  exact ⟨hb hg.exp, hb (Conj.smooth_weight hg), fun i ↦ hb (h.spatial hg i),
    fun i j ↦ hb (h.spatial (h.spatial hg j) i), hb (h.smooth_q hg), hb hF,
    hb (Conj.smooth_remainder h hg), hb ((h.temporal hF).add (h.laplacian hF))⟩

def field (m : Geometry) (r : ℝ) (w : SpaceTime → E) := localize (cutoff m r) w

theorem admissible (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    Admissible times (phase m r σ) (field m r w) := by
  have hd := region_open m r
  have hp := (phase_quadratic m r hσ).smooth
  refine ⟨hc.smooth_field hd hw.1, ?_, localized_slices time_ok hd hc hw.1 hw.2.1
    ENNReal.ofReal_ne_top (fun _ hs ↦ mass_bound hr hw hs)⟩
  have hn (p : SpaceTime) (_ : p ∈ strip times) (he : envelope times (field m r w) p ≠ 0) :
      p.1 ∈ m.region r := by
    by_contra hy
    exact he (envelope_zero (z := p) times w (hc.outside _ hy))
  cases m with
  | radial => exact compact_phase hp hn
  | axial =>
    refine phase_bounds_of_axial (l := -r) (r := r) time_ok isCompact_Icc hp (axial_phase r σ) ?_
    intro p hs he
    have h := abs_lt.mp (show |p.1 0| < r from hn p hs he)
    exact ⟨h.1.le, h.2.le⟩

end DoubleExp.Gauss
