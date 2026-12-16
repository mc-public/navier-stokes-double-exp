module

public import DoubleExp.Analysis.DivCurl
public import DoubleExp.Weights.Exhaustion
public import DoubleExp.Calculus.Gradient
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Three-dimensional Sobolev estimate with the Euclidean derivative array

Mathlib's compact-support inequality uses the operator norm of the Fréchet derivative.
The comparison to the norm in the manuscript is proved explicitly by expansion in the
three coordinate vectors and Cauchy-Schwarz. The constants are independent of the slice.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Spatial

open MeasureTheory Real Set Conj
open scoped ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {v : Velocity}

theorem expand (x : Space) : x = ∑ i, x i • (EuclideanSpace.single i 1 : Space) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [Fin.sum_univ_succ, EuclideanSpace.single]

theorem operator_le_array (L : Space →L[ℝ] E) :
    ‖L‖ ≤ √(∑ i : Fin 3, ‖L (EuclideanSpace.single i 1)‖ ^ 2) := by
  apply L.opNorm_le_bound (sqrt_nonneg _)
  intro x
  have he : L x = ∑ i, x i • L (EuclideanSpace.single i 1) := by
    conv_lhs => rw [expand x, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  rw [he, EuclideanSpace.norm_eq, mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem op_slice (v : Velocity) (s : ℝ) (x : Space) :
    ‖fderiv ℝ (fun y ↦ v (y, s)) x‖ ≤ gradNorm v (x, s) := operator_le_array _

theorem smooth_slice {f : SpaceTime → E} (hf : Smooth J f) (hs : s ∈ J) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f (x, s)) :=
  hf.comp_contDiff (contDiff_id.prodMk contDiff_const) fun _ ↦ ⟨mem_univ _, hs⟩

theorem continuous_grad (h : IntervalOK J) (hv : Smooth J v) (hs : s ∈ J) :
    Continuous (fun x ↦ gradNorm v (x, s)) := by
  have hc (i : Fin 3) := (slice_continuous (h.spatial hv i) hs).norm.pow 2
  exact (continuous_finsetSum _ (fun i _ ↦ hc i)).sqrt

def gradL2 (v : Velocity) (s : ℝ) := eLpNorm (fun x ↦ gradNorm v (x, s)) 2 volume
def sobolevConstant : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

theorem compact_sobolev {f : Space → E} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    eLpNorm f 6 volume ≤ (sobolevConstant : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume := by
  have he := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hf hk (p := 2) (p' := 6)
    (by norm_num) (by simp [Space]) (by norm_num [Space])
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, sobolevConstant] using he

theorem test_sobolev (hv : Test J v) (hs : s ∈ J) :
    sliceNorm v 6 s ≤ (sobolevConstant : ℝ≥0∞) * gradL2 v s := by
  have hc : ContDiff ℝ 1 (fun x ↦ v (x, s)) := (smooth_slice hv.smooth hs).of_le (by simp)
  refine (compact_sobolev hc (hv.supp.slice hs)).trans (mul_le_mul_right ?_ _)
  apply eLpNorm_mono (hc.continuous_fderiv one_ne_zero).aestronglyMeasurable
  intro y
  rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
  exact op_slice _ _ _

end DoubleExp.Spatial
