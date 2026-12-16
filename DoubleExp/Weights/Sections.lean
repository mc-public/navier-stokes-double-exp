module

public import DoubleExp.Weights.Axial
public import DoubleExp.Weights.Localization
public import DoubleExp.Restart.Jacobian

/-! # The unbounded transverse version with the original section hypotheses

The open slab is the only spatial domain on which any estimates are assumed for V.
The multiplier vanishes near its boundary. The same bounded integral hypothesis is
used at all times, rather than an almost-everywhere bound that could miss an endpoint.
-/

public section
noncomputable section
namespace DoubleExp.Conj.Cut

open MeasureTheory Set Real
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s a b l r K L : ℝ} {M : ℝ≥0∞} {V : SpaceTime → E}
  {g : Scalar} {ψ : Space → ℝ} {k k' : ℝ → ℝ}

theorem energy_smooth {D : Set Space} (h : IntervalOK J) (hD : IsOpen D)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (energy V) (D ×ˢ J) := by
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (gradSq V) (D ×ˢ J) :=
    ContDiffOn.sum (f := fun i z ↦ ‖dx i V z‖ ^ 2)
      fun i _ ↦ (smooth_dx i hD h.unique hv).norm_sq ℝ
  exact (hv.norm_sq ℝ).add hg

theorem envelope_smooth (h : IntervalOK J) (hv : Smooth J V) : Smooth J (envelope J V) := by
  have ht : Smooth J (backwardHeat J V) := (h.temporal hv).add (h.laplacian hv)
  exact (energy_smooth h isOpen_univ hv).add (ht.norm_sq ℝ)

theorem slab_integral_le {f : Space → ℝ} (hf : ContinuousOn f (slab l r))
    (hs : ∀ x ∈ Ioo l r, (∫⁻ ξ : Transverse, ENNReal.ofReal (f (join x ξ))) ≤ M) :
    (∫⁻ y in slab l r, ENNReal.ofReal (f y)) ≤ M * ENNReal.ofReal (r - l) := by
  have hm := (hf.aemeasurable (μ := volume) (Restart.slab_measurable l r)).ennreal_ofReal
  rw [Restart.slab_split hm, ← Real.volume_Ioo, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioo hs

theorem slab_mass_le (h : IntervalOK J) (ht : s ∈ J)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (slab l r ×ˢ J))
    (hs : ∀ x ∈ Ioo l r, (∫⁻ ξ : Transverse, ENNReal.ofReal (energy V (join x ξ, s))) ≤ M) :
    (∫⁻ y in slab l r, ENNReal.ofReal (energy V (y, s))) ≤ M * ENNReal.ofReal (r - l) := by
  have hf := (energy_smooth h (isOpen_slab l r) hv).continuousOn
  exact slab_integral_le (hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx ↦ ⟨hx, ht⟩)) hs

theorem localized_mass {D : Set Space} (h : IntervalOK J) (ht : s ∈ J) (hD : IsOpen D)
    (hp : Localization D ψ K) (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J))
    (he : ∀ z ∈ D ×ˢ J, ‖backwardHeat J V z‖ ≤ L * (‖V z‖ + √(gradSq V z))) :
    (∫⁻ y : Space, ENNReal.ofReal (envelope J (localize ψ V) (y, s))) ≤
      ENNReal.ofReal (cost K L) * ∫⁻ y in D, ENNReal.ofReal (energy V (y, s)) := by
  rw [← lintegral_indicator hD.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ D
  · have hz : (y, s) ∈ D ×ˢ J := ⟨hy, ht⟩
    rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (cost_nonneg K L)]
    exact ENNReal.ofReal_le_ofReal (local_envelope hp h hD hv hz (he _ hz))
  · rw [envelope_zero (z := (y, s)) J V (hp.outside y hy), ENNReal.ofReal_zero]
    exact zero_le

theorem localized_slices {D : Set Space} (h : IntervalOK J) (hD : IsOpen D)
    (hp : Localization D ψ K) (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J))
    (he : ∀ z ∈ D ×ˢ J, ‖backwardHeat J V z‖ ≤ L * (‖V z‖ + √(gradSq V z)))
    (hM : M ≠ ⊤) (hs : ∀ s ∈ J, (∫⁻ y in D, ENNReal.ofReal (energy V (y, s))) ≤ M) :
    Slices J (envelope J (localize ψ V)) := by
  let C := ENNReal.ofReal (cost K L) * M
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  refine ⟨C.toReal, fun t ht ↦ ?_⟩
  let w := fun y : Space ↦ envelope J (localize ψ V) (y, t)
  have hw : 0 ≤ᵐ[volume] w := ae_of_all _ fun _ ↦ envelope_nonneg _ _ _
  have hm : AEStronglyMeasurable w volume :=
    (slice_continuous (envelope_smooth h (hp.smooth_field hD hv)) ht).aestronglyMeasurable
  have hi : (∫⁻ y, ENNReal.ofReal (w y)) ≤ C :=
    (localized_mass h ht hD hp hv he).trans (mul_le_mul_right (hs t ht) _)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hw).mpr (hi.trans_lt hc.lt_top)⟩, ?_⟩
  change (∫ y, w y) ≤ C.toReal
  rw [integral_eq_lintegral_of_nonneg_ae hw hm]
  exact ENNReal.toReal_mono hc hi

theorem axial_admissible (h : IntervalOK J) (hc : IsCompact J) (hg : Quadratic J g)
    (ha : Axial J g) (hp : Localization (slab l r) ψ K)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (slab l r ×ˢ J))
    (he : ∀ z ∈ slab l r ×ˢ J, ‖backwardHeat J V z‖ ≤ L * (‖V z‖ + √(gradSq V z)))
    (hM : M ≠ ⊤) (hs : ∀ s ∈ J, ∀ x ∈ Ioo l r,
      (∫⁻ ξ : Transverse, ENNReal.ofReal (energy V (join x ξ, s))) ≤ M) :
    Admissible J g (localize ψ V) := by
  have hD := isOpen_slab l r
  refine ⟨hp.smooth_field hD hv, phase_bounds_of_axial (l := l) (r := r) h hc hg.smooth ha ?_,
    localized_slices h hD hp hv he (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)
      (fun s ht ↦ slab_mass_le h ht hv (hs s ht))⟩
  intro z _ hn
  have hy : z.1 ∈ slab l r := by
    by_contra hy
    exact hn (envelope_zero (z := z) J V (hp.outside _ hy))
  exact ⟨hy.1.le, hy.2.le⟩

/-- The two Carleman inequalities on axially localized fields with unbounded sections.
No lateral boundary values or slice bounds on higher derivatives are assumed. -/
theorem integrated_axial (m : Mode) (hab : a < b) (hg : Quadratic (Icc a b) g)
    (ha : Axial (Icc a b) g) (hk : TimeWeight (Icc a b) k k')
    (hp : Localization (slab l r) ψ K)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (slab l r ×ˢ Icc a b))
    (he : ∀ z ∈ slab l r ×ˢ Icc a b,
      ‖backwardHeat (Icc a b) V z‖ ≤ L * (‖V z‖ + √(gradSq V z)))
    (hM : M ≠ ⊤) (hs : ∀ s ∈ Icc a b, ∀ x ∈ Ioo l r,
      (∫⁻ ξ : Transverse, ENNReal.ofReal (energy V (join x ξ, s))) ≤ M) :
    Integrated m a b g (localize ψ V) k k' :=
  integrated m hab hg
    (axial_admissible (interval_closed hab) isCompact_Icc hg ha hp hv he hM hs) hk

end DoubleExp.Conj.Cut
