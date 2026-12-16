module

public import DoubleExp.Pressure.Coordinates
public import DoubleExp.Backward.Test
public import DoubleExp.Epoch.Theorem
public import DoubleExp.Growth.Theorem
public import LeanPool.CaffarelliKohnNirenberg.Foundation.Harmonic.InteriorSupDisplay
public import LeanPool.CaffarelliKohnNirenberg.Leray.RieszPressureLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Discharging the two spatial inputs using the pinned CKN library

These are scalar theorems, with no Navier-Stokes assumptions. Both the distributional
sign and the L² output are checked. Applying them to the actual pressure uses the
uniqueness argument in the main project, not a different choice of solution class.
-/

public section
noncomputable section
namespace DoubleExp.Pool

open MeasureTheory Metric Real Set Elliptic Elliptic.Coordinates
open CKN.Foundation.Parabolic CKN.Foundation.Heat CKN.Leray
open scoped ENNReal

theorem round_eq {R : ℝ} (hr : 0 < R) : CKN.euclideanBall (0 : Vec3) R = roundBall R := by
  ext x
  rw [CKN.mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_zero, roundBall,
    mem_preimage, mem_ball_zero_iff, CKN.vecEuclideanNorm, CKN.vecNormSq_eq_sum_sq]
  have he : (∑ i : Fin 3, x i ^ 2) = ‖coord.symm x‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (coord.symm x)).symm
  rw [he, Real.sqrt_sq (norm_nonneg _)]

theorem ofReal_half : ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

theorem ofReal_quarter : ENNReal.ofReal (9 / 4 : ℝ) = 9 / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

theorem interior : Interior := by
  obtain ⟨C, hC⟩ := weak_harmonic_interior_sup
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro R f hr he hm
  specialize hC (f ∘ coord.symm) 0 R hr
  rw [ofReal_half, round_eq hr, round_eq (by positivity : 0 < 3 * R / 4)] at hC
  have hi := hm.comp_measurePreserving (volume_round R)
  have hh : WeaklyHarmonicOn (roundBall R) (f ∘ coord.symm) := Coordinates.harmonic he
  have hb := hC hi hh
  have hs : roundBall (R / 2) ⊆ roundBall (3 * R / 4) :=
    preimage_mono (ball_subset_ball (by linarith))
  have hs' : ball (0 : Space) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hm' := hm.mono_measure (Measure.restrict_mono_set volume hs')
  rw [← eLpNorm_comp_measurePreserving hm'.aestronglyMeasurable (volume_round (R / 2)),
    ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (volume_round R)]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hs)).trans (hb.trans ?_)
  rw [ENNReal.ofReal_mul' lpNorm_nonneg, ofReal_lpNorm hi, ← div_eq_mul_inv]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) _

theorem output_two (q : ℝ) (hq : 1 < q) (i j : Fin 3) (g : Triple → ℝ)
    (hg : MemLp g (ENNReal.ofReal q) volume) (hg₂ : MemLp g 2 volume) :
    MemLp (fun x ↦ rieszPressureOperator q hq i j (hg.toLp g) x) 2 volume := by
  have h₂ : MemLp g (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have he := rieszPressureOperator_ae_eq_of_memLp_common q hq 2 (by norm_num) i j g hg h₂ hg₂
  refine (memLp_congr_ae he).mpr ?_
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  exact Lp.memLp _

theorem output_bound (q : ℝ) (hq : 1 < q) (i j : Fin 3) (g : Triple → ℝ)
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    eLpNorm (fun x ↦ rieszPressureOperator q hq i j (hg.toLp g) x) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (max 1 (rieszPressureOperatorBound q hq)) *
        eLpNorm g (ENNReal.ofReal q) volume := by
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le⟩
  let T := rieszPressureOperator q hq i j
  have hh := (T.le_opNorm (hg.toLp g)).trans (mul_le_mul_of_nonneg_right
    ((rieszPressureOperator_norm_le q hq i j).trans (le_max_right 1 _)) (norm_nonneg _))
  have hb := ENNReal.ofReal_le_ofReal hh
  rw [Lp.norm_toLp, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _)),
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top] at hb
  exact hb

theorem scalar_estimate (q : ℝ) (hq : 1 < q) : ScalarEstimate (ENNReal.ofReal q) := by
  refine ⟨max 1 (rieszPressureOperatorBound q hq), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i j g hg₂ hg
  have h₂ := hg₂.comp_measurePreserving inward
  have h := hg.comp_measurePreserving inward
  let F : Triple → ℝ := fun x ↦ rieszPressureOperator q hq i j (h.toLp _) x
  have hm : MemLp F 2 volume := output_two q hq i j _ h h₂
  refine ⟨F ∘ coord, hm.comp_measurePreserving outward, ?_, ?_⟩
  · rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable outward,
      ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable inward]
    exact output_bound q hq i j _ h
  · exact Coordinates.signed (F := F)
      (fun ψ hc hk ↦ rieszPressureOperator_laplacian_pairing q hq i j _ h h₂ ψ hc hk)

theorem half : ScalarEstimate (3 / 2) := by
  rw [← ofReal_half]
  exact scalar_estimate _ (by norm_num)

theorem quarter : ScalarEstimate (9 / 4) := by
  rw [← ofReal_quarter]
  exact scalar_estimate _ (by norm_num)

theorem actual_pressure (q : ℝ) (hq : 1 < q) (hu : q ≤ 3) : SliceBound (ENNReal.ofReal q) := by
  have hl : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  apply slice_bound interior (solver hl (scalar_estimate q hq)) hl
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hu

theorem actual_half : SliceBound (3 / 2) := half_slices interior half
theorem actual_quarter : SliceBound (9 / 4) := quarter_slices interior quarter
theorem pressure_half : PressureBound (3 / 2) := pressure_of_slice actual_half
theorem pressure_quarter : PressureBound (9 / 4) := pressure_of_slice actual_quarter
theorem pressure_local : NearFar := near_far interior (solver half_ge_one half)

theorem density_budget (heat : GoodTime.SixBudget) : GoodTime.DensityBudget :=
  GoodTime.budget pressure_quarter heat

theorem unit_test (h : LocalSmallness) : Backward.UnitTest :=
  Backward.unit_test h pressure_half pressure_local

theorem stopping (h : LocalSmallness) : StoppingPoint := stopping_of_elliptic h interior half
theorem concentration (h : LocalSmallness) : BackwardConcentration :=
  concentration_of_elliptic h interior half

theorem slab_mass (h : LocalSmallness) (e : RegularEpoch) : SlabMass :=
  slab_mass_of_selection (stopping h) (concentration h) e

theorem regularity (h : LocalSmallness) (e : RegularEpoch) : Regularity :=
  regularity_of_selection (stopping h) (concentration h) e

theorem blowup (h : LocalSmallness) (e : RegularEpoch) (c : Continuation) : Blowup :=
  blowup_of_regularity (regularity h e) c

theorem epoch_of_heat (h : LocalSmallness) (heat : GoodTime.SixBudget) : RegularEpoch :=
  epoch_of_six h pressure_quarter heat

theorem regularity_of_heat (h : LocalSmallness) (heat : GoodTime.SixBudget) : Regularity :=
  regularity h (epoch_of_heat h heat)

theorem blowup_of_heat (h : LocalSmallness) (heat : GoodTime.SixBudget) (c : Continuation) :
    Blowup :=
  blowup_of_regularity (regularity_of_heat h heat) c

end DoubleExp.Pool
