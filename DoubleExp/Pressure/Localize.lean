module

public import DoubleExp.Pressure.Poisson
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

/-! # Localization of the pressure equation on a spatial slice

The two pressures need not agree outside the ball. Equality of the two velocity
fields on the support of each differentiated test suffices. Integrability of
both pressure pairings is proved before subtracting them.
-/

public section
noncomputable section
namespace DoubleExp.Elliptic

open Set MeasureTheory Filter
open scoped ENNReal

variable {D : Set Space} {f g ψ : Space → ℝ} {v w : Space → Space}

theorem partial_support (ψ : Space → ℝ) (i : Fin 3) :
    tsupport (partialAt i ψ) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)

theorem mixed_support (ψ : Space → ℝ) (i j : Fin 3) : tsupport (mixed ψ i j) ⊆ tsupport ψ :=
  (partial_support _ i).trans (partial_support _ j)

theorem laplace_zero {x : Space} (hx : x ∉ tsupport ψ) : laplace ψ x = 0 := by
  apply Finset.sum_eq_zero
  exact fun i _ ↦ image_eq_zero_of_notMem_tsupport (fun he ↦ hx (mixed_support ψ i i he))

theorem laplace_compact (hk : HasCompactSupport ψ) : HasCompactSupport (laplace ψ) :=
  HasCompactSupport.intro hk fun _ hx ↦ laplace_zero hx

theorem partial_smooth (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (partialAt i ψ) :=
  (hψ.fderiv_right (by simp)).clm_apply contDiff_const

theorem laplace_smooth (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (laplace ψ) :=
  ContDiff.sum (f := fun i ↦ mixed ψ i i) fun i _ ↦ partial_smooth (partial_smooth hψ i) i

theorem pairing_integrable (hf : MemLp f 2 volume) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hk : HasCompactSupport ψ) : Integrable (fun x ↦ f x * laplace ψ x) volume :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
    (laplace_smooth hψ).continuous (laplace_compact hk)

theorem same_source (he : EqOn v w D) (hs : tsupport ψ ⊆ D) (i j : Fin 3) :
    (∫ x, v x i * v x j * mixed ψ i j x) = ∫ x, w x i * w x j * mixed ψ i j x := by
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  by_cases hx : x ∈ D
  · rw [he hx]
  · have hz : mixed ψ i j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hs (mixed_support ψ i j hm)))
    rw [hz, mul_zero, mul_zero]

theorem harmonic_sub (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hv : Poisson v f) (hw : Poisson w g) (he : EqOn v w D) : Harmonic D (f - g) := by
  intro ψ hψ hk hs
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (pairing_integrable hf hψ hk) (pairing_integrable hg hψ hk),
    hv ψ hψ hk, hw ψ hψ hk, sub_eq_zero]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ same_source he hs i j)

theorem harmonic_restrict (h : Harmonic D f) {D' : Set Space} (hle : D' ⊆ D) : Harmonic D' f :=
  fun ψ hψ hk hs ↦ h ψ hψ hk (hs.trans hle)

theorem harmonic_indicator (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hv : Poisson v f) (hw : Poisson (D.indicator v) g) : Harmonic D (f - g) :=
  harmonic_sub hf hg hv hw fun _ hx ↦ (indicator_of_mem hx v).symm

end DoubleExp.Elliptic
