module

public import DoubleExp.Weights.Test
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiating space integrals at any time of the interval

The usual parameter-integral rule assumes a full neighborhood of the parameter. Instead
we dominate the difference quotients on the punctured relative neighborhood in J. The
dominating function only needs to work near the specified time, even for unbounded J.
-/

public section
noncomputable section
namespace DoubleExp.Conj

open Set Filter MeasureTheory
open scoped Topology

variable {J : Set ℝ} {s : ℝ}

theorem IntervalOK.window (h : IntervalOK J) (hs : s ∈ J) :
    ∃ a b : ℝ, s ∈ Icc a b ∧ Icc a b ⊆ J ∧ Icc a b ∈ 𝓝[J] s := by
  have left : ∃ a ∈ J, a ≤ s ∧ Ici a ∈ 𝓝[J] s := by
    by_cases hl : ∃ a ∈ J, a < s
    · obtain ⟨a, ha, has⟩ := hl
      exact ⟨a, ha, has.le, mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds has))
        Ioi_subset_Ici_self⟩
    · push Not at hl
      exact ⟨s, hs, le_rfl, mem_of_superset self_mem_nhdsWithin (fun _ hx ↦ hl _ hx)⟩
  have right : ∃ b ∈ J, s ≤ b ∧ Iic b ∈ 𝓝[J] s := by
    by_cases hr : ∃ b ∈ J, s < b
    · obtain ⟨b, hb, hsb⟩ := hr
      exact ⟨b, hb, hsb.le, mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsb))
        Iio_subset_Iic_self⟩
    · push Not at hr
      exact ⟨s, hs, le_rfl, mem_of_superset self_mem_nhdsWithin (fun _ hx ↦ hr _ hx)⟩
  obtain ⟨a, ha, has, hla⟩ := left
  obtain ⟨b, hb, hsb, hrb⟩ := right
  exact ⟨a, b, ⟨has, hsb⟩, h.connected.out ha hb, inter_mem hla hrb⟩

variable {v : Scalar}

/-- The compact spatial set controlling the bound is the original one for v. -/
theorem slope_domination (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    ∃ B : Space → ℝ, Integrable B volume ∧
      ∀ᶠ t in 𝓝[J \ {s}] s, ∀ x, ‖slope (fun r ↦ v (x, r)) s t‖ ≤ B x := by
  obtain ⟨a, b, hsab, hsub, hmem⟩ := h.window hs
  obtain ⟨K, hK, hzero⟩ := hv.supp
  have hcomp : IsCompact (K ×ˢ Icc a b) := hK.prod isCompact_Icc
  have hcont := (h.temporal hv.smooth).continuousOn.mono
    (show K ×ˢ Icc a b ⊆ strip J from fun _ hx ↦ ⟨mem_univ _, hsub hx.2⟩)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨K.indicator (fun _ ↦ C), (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne), ?_⟩
  have hmem' : Icc a b ∈ 𝓝[J \ {s}] s := nhdsWithin_mono _ sdiff_subset hmem
  filter_upwards [hmem', self_mem_nhdsWithin] with t ht htJ
  intro x
  rw [slope_def_field]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, norm_div]
    have hne : t ≠ s := htJ.2
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
    have hd (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivWithinAt (fun q ↦ v (x, q)) (dt J v (x, r)) (Icc a b) r :=
      (has_dt (z := (x, r)) h.unique hv.smooth ⟨mem_univ _, hsub hr⟩).mono hsub
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r ↦ dt J v (x, r)) hd (fun r hr ↦ hC (x, r) ⟨hx, hr⟩) hsab ht
  · simp only [indicator_of_notMem hx, hzero t htJ.1 x hx, hzero s hs x hx, sub_zero,
      zero_div, norm_zero, le_refl]

theorem integral_time_derivative (h : IntervalOK J) (hv : Test J v) (hs : s ∈ J) :
    HasDerivWithinAt (fun t ↦ ∫ x : Space, v (x, t)) (∫ x : Space, dt J v (x, s)) J s := by
  obtain ⟨B, hB, hbound⟩ := slope_domination h hv hs
  let quot := fun t (x : Space) ↦ slope (fun r ↦ v (x, r)) s t
  have hmeas : ∀ᶠ t in 𝓝[J \ {s}] s, AEStronglyMeasurable (quot t) volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [quot, slope_def_module]
    exact (((hv.integrable ht.1).sub (hv.integrable hs)).smul (t - s)⁻¹).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun t ↦ quot t x) (𝓝[J \ {s}] s) (𝓝 (dt J v (x, s))) := by
    exact ae_of_all _ fun x ↦ hasDerivWithinAt_iff_tendsto_slope.mp
      (has_dt (z := (x, s)) h.unique hv.smooth ⟨mem_univ _, hs⟩)
  have htend := tendsto_integral_filter_of_dominated_convergence B hmeas
    (hbound.mono fun _ hq ↦ ae_of_all _ hq) hB hlim
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [quot, slope_def_module, integral_smul, integral_sub (hv.integrable ht.1)
    (hv.integrable hs)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f k : SpaceTime → E}

theorem pairing_derivative (h : IntervalOK J) (hf : Test J f) (hk : Test J k) (hs : s ∈ J) :
    HasDerivWithinAt (pairing f k) (pairing (dt J f) k s + pairing f (dt J k) s) J s := by
  have hp := integral_time_derivative h (hf.pair hk.smooth) hs
  have he (x : Space) : dt J (fun z ↦ inner ℝ (f z) (k z)) (x, s) =
      inner ℝ (f (x, s)) (dt J k (x, s)) + inner ℝ (dt J f (x, s)) (k (x, s)) := by
    have hx : (x, s) ∈ strip J := ⟨mem_univ _, hs⟩
    exact ((has_dt h.unique hf.smooth hx).inner ℝ (has_dt h.unique hk.smooth hx)).derivWithin
      (h.unique _ hs)
  simp_rw [he] at hp
  rw [integral_add ((hf.pair (hk.dt h).smooth).integrable hs)
    (((hf.dt h).pair hk.smooth).integrable hs), add_comm] at hp
  exact hp

end DoubleExp.Conj
