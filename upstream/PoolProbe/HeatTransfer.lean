module

public import PoolProbe.HeatKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Abel

/-! # Transfer of derivatives from a compact spatial source to the kernel -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Set Elliptic

def shifted (g : Space → ℝ) (x : Space) (y : Space) := g (x - y)

theorem shift_smooth {g : Space → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Space) :
    ContDiff ℝ (⊤ : ℕ∞) (shifted g x) :=
  hg.comp (contDiff_const.sub contDiff_id)

theorem shift_partial {g : Space → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : Space) (i : Fin 3) :
    partialAt i (shifted g x) y = -partialAt i g (x - y) := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have h := ((hg.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub).fderiv
  change fderiv ℝ (g ∘ (fun z : Space ↦ x - z)) y (EuclideanSpace.single i 1) = _
  rw [h]
  simp [partialAt]

theorem compact_partial {f : Space → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (partialAt i f) := hf.fderiv_apply ℝ _

theorem continuous_mul_compact {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun y ↦ f y * g y) volume :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

theorem transfer {f g : Space → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Space) (i : Fin 3) :
    (∫ y, g (x - y) * partialAt i f y) = ∫ y, partialAt i g (x - y) * f y := by
  have hc := shift_smooth hg x
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := shifted g x) (g := f) (v := EuclideanSpace.single i 1) (μ := volume)
    (continuous_mul_compact (partial_smooth hc i).continuous hf.continuous hs)
    (continuous_mul_compact hc.continuous (partial_smooth hf i).continuous (compact_partial hs i))
    (continuous_mul_compact hc.continuous hf.continuous hs)
    (fun y _ ↦ hc.differentiable (by simp) y) (fun y _ ↦ hf.differentiable (by simp) y)
  change (∫ y, g (x - y) * partialAt i f y) = -∫ y, partialAt i (shifted g x) y * f y at he
  simp_rw [shift_partial hg, neg_mul, integral_neg, neg_neg] at he
  exact he

theorem transfer_laplace {f g : Space → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Space) :
    (∫ y, g (x - y) * laplace f y) = ∫ y, laplace g (x - y) * f y := by
  have h₁ (j : Fin 3) : Integrable (fun y ↦ g (x - y) * mixed f j j y) volume :=
    continuous_mul_compact (shift_smooth hg x).continuous
      (partial_smooth (partial_smooth hf j) j).continuous (compact_partial (compact_partial hs j) j)
  have h₂ (j : Fin 3) : Integrable (fun y ↦ mixed g j j (x - y) * f y) volume :=
    continuous_mul_compact (shift_smooth (partial_smooth (partial_smooth hg j) j) x).continuous
      hf.continuous hs
  simp only [laplace, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ ↦ h₁ j), integral_finsetSum _ (fun j _ ↦ h₂ j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mixed, transfer (partial_smooth hf j) (compact_partial hs j) hg,
    transfer hf hs (partial_smooth hg j)]
  rfl

theorem orbit_shift (f : Space → ℝ) (t : ℝ) (x : Space) :
    orbit f t x = ∫ y, kernel t (x - y) * f y := by
  simpa only [orbit, sub_sub_cancel] using
    integral_sub_left_eq_self (fun y ↦ kernel t (x - y) * f y) volume x

theorem orbit_partial {f : Space → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (t : ℝ) (x : Space) (i : Fin 3) :
    orbit (partialAt i f) t x = ∫ y, partialAt i (kernel t) y * f (x - y) := by
  rw [orbit_shift, transfer hf hc (TauCeti.contDiff_heatKernel t)]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y ↦ partialAt i (kernel t) y * f (x - y)) volume x)

end DoubleExp.Pool.HeatKernel
