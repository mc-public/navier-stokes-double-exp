module

public import DoubleExp.Pressure.Estimate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Transport of scalar elliptic statements to and from coordinate triples

The underlying equivalence preserves volume and the three distinguished directions,
but is not asserted to be isometric. The balls on triples below are explicit inverse
images of round Euclidean balls, never balls of the default function-space norm.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic.Coordinates

open MeasureTheory Metric Set
open scoped ENNReal

abbrev Triple := Fin 3 → ℝ
def coord : Space ≃L[ℝ] Triple := PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)
def roundBall (r : ℝ) := coord.symm ⁻¹' ball (0 : Space) r
def part (f : Triple → ℝ) (i : Fin 3) (x : Triple) := fderiv ℝ f x (Pi.single i 1)
def second (f : Triple → ℝ) (i j : Fin 3) := part (part f j) i
def trace (f : Triple → ℝ) (x : Triple) := ∑ i : Fin 3, second f i i x

theorem outward : MeasurePreserving coord volume volume := PiLp.volume_preserving_ofLp (Fin 3)
theorem inward : MeasurePreserving coord.symm volume volume := PiLp.volume_preserving_toLp (Fin 3)
theorem out_emb : MeasurableEmbedding coord :=
  (MeasurableEquiv.toLp 2 Triple).symm.measurableEmbedding
theorem in_emb : MeasurableEmbedding coord.symm :=
  (MeasurableEquiv.toLp 2 Triple).measurableEmbedding

theorem volume_round (r : ℝ) : MeasurePreserving coord.symm (volume.restrict (roundBall r))
    (volume.restrict (ball 0 r)) := inward.restrict_preimage_emb in_emb _

theorem direction (i : Fin 3) : coord (EuclideanSpace.single i 1) = Pi.single i 1 := by
  funext j
  simp [coord, EuclideanSpace.single, Pi.single_apply]

theorem part_comp {f : Triple → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) :
    partialAt i (f ∘ coord) = part f i ∘ coord := by
  funext x
  have he := ((h.differentiable (by simp) (coord x)).hasFDerivAt.comp x
    coord.hasFDerivAt).fderiv
  rw [partialAt, he, ContinuousLinearMap.comp_apply, Function.comp_apply, part]
  exact congrArg (fderiv ℝ f (coord x)) (direction i)

theorem part_smooth {f : Triple → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (part f i) := (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem mixed_comp {f : Triple → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 3) :
    mixed (f ∘ coord) i j = second f i j ∘ coord := by
  rw [mixed, part_comp h, part_comp (part_smooth h j)]
  rfl

theorem laplace_comp {f : Triple → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) :
    laplace (f ∘ coord) = trace f ∘ coord := by
  funext x
  simp only [laplace, mixed_comp h, Function.comp_apply, trace]

theorem pairing_change {ψ : Triple → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (g : Triple → ℝ) :
    (∫ x, g x * trace ψ x) = ∫ x, g (coord x) * laplace (ψ ∘ coord) x := by
  rw [laplace_comp h]
  exact (outward.integral_comp out_emb (fun x ↦ g x * trace ψ x)).symm

theorem signed {g : Space → ℝ} {F : Triple → ℝ} {i j : Fin 3}
    (he : ∀ ψ : Triple → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, F x * trace ψ x) = -∫ x, g (coord.symm x) * second ψ i j x) :
    Signed i j g (F ∘ coord) := by
  intro ψ hψ hk
  have hc := hψ.comp coord.symm.contDiff
  have hs : HasCompactSupport (ψ ∘ coord.symm) := hk.comp_homeomorph coord.symm.toHomeomorph
  have ha := he _ hc hs
  have hi : (ψ ∘ coord.symm) ∘ coord = ψ := by ext; simp
  have hm := mixed_comp hc i j
  rw [hi] at hm
  rw [pairing_change hc, hi, ← outward.integral_comp out_emb
    (fun x ↦ g (coord.symm x) * second (ψ ∘ coord.symm) i j x)] at ha
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, hm] using ha

theorem harmonic {R : ℝ} {g : Space → ℝ} (he : Harmonic (ball 0 R) g)
    (ψ : Triple → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) ψ) (hk : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ roundBall R) :
    (∫ x in roundBall R, g (coord.symm x) * trace ψ x) = 0 := by
  have ht : tsupport (ψ ∘ coord) ⊆ ball 0 R := by
    intro x hx
    have hy := hs (tsupport_comp_subset_preimage ψ coord.continuous hx)
    change coord.symm (coord x) ∈ ball 0 R at hy
    rwa [coord.symm_apply_apply] at hy
  have hsup : HasCompactSupport (ψ ∘ coord) := hk.comp_homeomorph coord.toHomeomorph
  have htest := he _ (hc.comp coord.contDiff) hsup ht
  have hi : coord ⁻¹' roundBall R = ball 0 R := by ext; simp [roundBall]
  rw [← outward.setIntegral_preimage_emb out_emb _ _, hi]
  rw [laplace_comp hc] at htest
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact htest
  intro x hx
  have hz := laplace_zero (ψ := ψ ∘ coord) (x := x) fun hx' ↦ hx (ht hx')
  rw [laplace_comp hc, Function.comp_apply] at hz
  exact mul_eq_zero_of_right (g x) hz

end DoubleExp.Elliptic.Coordinates
