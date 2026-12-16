module

public import PoolProbe.Pressure
public import DoubleExp.Smallness.Decomposition
public import DoubleExp.Smallness.Split
public import DoubleExp.Smallness.Iteration
public import TauCeti.Analysis.Convolution.Young
import Mathlib.Tactic.NormNum

/-! # Young's inequality in the actual spatial and spacetime norms

TauCeti supplies the convolution theorem for a bilinear map and the Haar
measure of an additive group. Here the bilinear map is scalar multiplication
and the domains are the original Euclidean space and its product with time.
-/

public section
noncomputable section
namespace DoubleExp.Pool

open MeasureTheory Smallness
open scoped ENNReal

theorem young_on (X : Type) [NormedAddCommGroup X] [MeasureSpace X]
    [MeasurableAdd₂ X] [MeasurableNeg X] [SFinite (volume : Measure X)]
    [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] :
    YoungOn X := by
  intro f g p q r hp hr he hf hg
  have h := eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.mul ℝ ℝ) hp hr he hf hg
  rw [← ofReal_norm, ContinuousLinearMap.opNorm_mul, ENNReal.ofReal_one, one_mul] at h
  exact h

theorem spacetime_haar : (volume : Measure SpaceTime).IsAddHaarMeasure := by
  change ((volume : Measure Space).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

theorem young : Young := by
  have := spacetime_haar
  exact ⟨young_on Space, young_on SpaceTime⟩

theorem first_convolution {f g : ScalarField} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun z ↦ ∫ w, f w * g (z - w)) (3 / 2) volume ≤
      eLpNorm f 1 volume * eLpNorm g (3 / 2) volume := young.first hf hg

theorem vorticity_exponents : Gain 2 3 ∧ Gain 3 6 ∧ Gain 6 ⊤ := young.vorticity

theorem local_pressure_slices : SliceSplit := slice_split half

theorem pressure_contraction {a : ℝ} (ha : 0 < a) {f : Space → ℝ} (hf : Measurable f) :
    eLpNorm (Radial.avg a f) (3 / 2) volume ≤ eLpNorm f (3 / 2) volume :=
  Radial.contraction young ha hf

theorem local_quadratic : QuadraticPressure := quadratic_pressure young local_pressure_slices

theorem local_pressure : SplitBound := split_bound local_quadratic

theorem oscillation_decay : PressureDecay := pressure_decay local_quadratic

theorem iterate_of_velocity (hv : VelocityDecay) : ScaleDecay := scale_decay hv oscillation_decay

end DoubleExp.Pool
