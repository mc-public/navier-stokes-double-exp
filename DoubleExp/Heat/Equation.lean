module

public import DoubleExp.Heat.Rim
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Module

/-! # Exact evolution of the compactly weighted comparison field

The time parameter is r, not r². Gaussian integration by parts gives 2r Δa.
The additional term comes only from the cutoff, and contains just first
derivatives of the initial velocity.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Conj

def defect (n : ℕ) (f : Space → Space) (z : SpaceTime) :=
  ∑ i, blend (rim n i) (diff i f) z

variable {f : Space → Space} {J : Set ℝ} {z : SpaceTime}

theorem defect_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (defect n f) :=
  ContDiff.sum (f := fun i ↦ blend (rim n i) (diff i f)) fun i _ ↦
    smooth (rim_smooth n i) (rim_compact n i) (diff_smooth hf i)

theorem translate_diff (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : SpaceTime) (y : Space) (i : Fin 3) :
    fderiv ℝ (fun q ↦ f (atScale z q)) y (axis i) = z.2 • diff i f (atScale z y) := by
  have ht : HasFDerivAt (atScale z) (z.2 • ContinuousLinearMap.id ℝ Space) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul z.2).const_add z.1
  have he := (hf.differentiable (by simp) _).hasFDerivAt.comp y ht
  change fderiv ℝ (f ∘ atScale z) y (axis i) = _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, diff]

theorem parts (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (z : SpaceTime) (i : Fin 3) :
    blend (diff i (weight n)) f z = -(z.2 • blend (weight n) (diff i f) z) := by
  let g := fun y ↦ f (atScale z y)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (by unfold atScale; fun_prop)
  have hw := (weight_smooth n).continuous
  have hk := weight_compact n
  have h₁ := integrable_weighted (diff_smooth (weight_smooth n) i).continuous
    (diff_compact hk i) hg.continuous
  have h₂ := integrable_weighted hw hk (diff_smooth hg i).continuous
  have h₃ := integrable_weighted hw hk hg.continuous
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := axis i)
    (f := weight n) (g := g) h₁ h₂ h₃ (fun y _ ↦ (weight_smooth n).differentiable (by simp) y)
    (fun y _ ↦ hg.differentiable (by simp) y)
  change (∫ y, weight n y • fderiv ℝ (fun q ↦ f (atScale z q)) y (axis i)) =
    -blend (diff i (weight n)) f z at he
  simp_rw [translate_diff hf z _ i, smul_comm (weight n _) z.2] at he
  rw [integral_smul] at he
  change z.2 • blend (weight n) (diff i f) z = -blend (diff i (weight n)) f z at he
  rw [he, neg_neg]

theorem moment_parts (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (z : SpaceTime) (i : Fin 3) :
    (∫ y : Space, (weight n y * y i) • f (atScale z y)) =
      (2 * z.2) • blend (weight n) (diff i f) z + blend (rim n i) f z := by
  have hd := integrable_translate (diff_smooth (weight_smooth n) i).continuous
    (diff_compact (weight_compact n) i) hf.continuous z
  have hr := integrable_translate (rim_smooth n i).continuous (rim_compact n i) hf.continuous z
  have hi : Integrable (fun y ↦ (-2 : ℝ) • diff i (weight n) y • f (atScale z y)) volume :=
    hd.smul (-2 : ℝ)
  simp_rw [diff_weight n i, add_smul, mul_smul]
  rw [integral_add hi hr, integral_smul]
  change (-2 : ℝ) • blend (diff i (weight n)) f z + blend (rim n i) f z = _
  rw [parts hf n z i]
  module

theorem time_expand (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (h : IntervalOK J) (hz : z ∈ strip J) :
    dt J (approx n f) z = ∑ i, ∫ y : Space, (weight n y * y i) • diff i f (atScale z y) := by
  have he (y : Space) : weight n y • fderiv ℝ f (atScale z y) y =
      ∑ i, (weight n y * y i) • diff i f (atScale z y) := by
    let L := fderiv ℝ f (atScale z y)
    have he' : L y = ∑ i, y i • L (axis i) := by
      conv_lhs => rw [Spatial.expand y, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    change weight n y • L y = _
    rw [he', Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
  have hi (i : Fin 3) : Integrable
      (fun y : Space ↦ (weight n y * y i) • diff i f (atScale z y)) volume := by
    have hc : Continuous (fun y : Space ↦ weight n y * y i) :=
      (weight_smooth n).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hk : HasCompactSupport (fun y : Space ↦ weight n y * y i) := (weight_compact n).mul_right
    exact integrable_translate hc hk (diff_smooth hf i).continuous z
  rw [approx, time_derivative (weight_smooth n) (weight_compact n) hf h hz]
  simp_rw [he]
  exact integral_finsetSum _ fun i _ ↦ hi i

theorem equation (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (h : IntervalOK J) (hz : z ∈ strip J) :
    dt J (approx n f) z = (2 * z.2) • lap (approx n f) z + defect n f z := by
  rw [time_expand hf n h hz, approx_lap hf, Finset.smul_sum, defect, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ moment_parts (diff_smooth hf i) n z i

end DoubleExp.Heat
