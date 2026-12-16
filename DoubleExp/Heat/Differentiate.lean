module

public import DoubleExp.Heat.Average
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of compactly weighted translations

All spatial regularity is that of the original slice. The compact set in the
parameter integral is in the translation variable, not in the physical space.
The resulting formula holds also at the initial square-root time r = 0.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Set Filter MeasureTheory Conj
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Space → ℝ} {f : Space → E} {J : Set ℝ}

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1
def diff (i : Fin 3) (f : Space → E) (x : Space) := fderiv ℝ f x (axis i)
def shiftMap (y : Space) : SpaceTime →L[ℝ] Space :=
  ContinuousLinearMap.fst ℝ Space ℝ + (ContinuousLinearMap.snd ℝ Space ℝ).smulRight y

theorem shift_eq (y : Space) (z : SpaceTime) : shiftMap y z = atScale z y := rfl

theorem diff_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (diff i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem integrable_weighted (hw : Continuous w) (hk : HasCompactSupport w) (hf : Continuous f) :
    Integrable (fun y ↦ w y • f y) volume :=
  (hw.smul hf).integrable_of_hasCompactSupport hk.smul_right

theorem integrable_translate (hw : Continuous w) (hk : HasCompactSupport w)
    (hf : Continuous f) (z : SpaceTime) : Integrable (fun y ↦ w y • f (atScale z y)) volume :=
  integrable_weighted hw hk (hf.comp (scale_continuous z))

theorem integrand_smooth (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun z y ↦ w y • f (atScale z y)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun a : SpaceTime × Space ↦ w a.2 • f (a.1.1 + a.1.2 • a.2))
  exact (hw.comp contDiff_snd).smul (hf.comp (by fun_prop))

theorem blend_support (w : Space → ℝ) (f : Space → E) :
    blend w f = fun z ↦ ∫ y in tsupport w, w y • f (atScale z y) := by
  funext z
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]).symm

theorem smooth (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (blend w f) := by
  have hK : IsCompact (tsupport w) := hk
  rw [blend_support]
  exact (integrand_smooth hw hf).parametric_integral hK Subset.rfl hK.measure_lt_top.ne

theorem derivative (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z d : SpaceTime) :
    fderiv ℝ (blend w f) z d = ∫ y, w y • fderiv ℝ f (atScale z y) (atScale d y) := by
  let F := fun z y ↦ w y • f (atScale z y)
  have hs : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ tsupport w) :=
    ((integrand_smooth hw hf).of_le (by simp)).contDiffOn
  have hK : IsCompact (tsupport w) := hk
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := z) (f := F)
    univ_mem hK hK.measure_lt_top.ne Subset.rfl hs
  have hi : IntegrableOn (fun y ↦ fderiv ℝ (fun x ↦ F x y) z) (tsupport w) volume := by
    have hc := (ContDiffOn.fderiv_left (f := F) isOpen_univ (n := 0) hs).continuousOn
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨mem_univ z, hy⟩)).integrableOn_compact hK
  rw [blend_support, hd.fderiv, ContinuousLinearMap.integral_apply hi]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport w)
    (f := fun y ↦ w y • fderiv ℝ f (atScale z y) (atScale d y)) (fun _ hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  have he := ((hf.differentiable (by simp) (shiftMap y z)).hasFDerivAt.comp z
    (shiftMap y).hasFDerivAt).const_smul (w y)
  exact congrArg (fun L : SpaceTime →L[ℝ] E ↦ L d) he.fderiv

theorem space_derivative (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) : dx i (blend w f) = blend w (diff i f) := by
  funext z
  have hz : z ∈ (univ : Set Space) ×ˢ (univ : Set ℝ) := ⟨mem_univ _, mem_univ _⟩
  rw [dx_within i isOpen_univ (smooth hw hk hf).contDiffOn hz, univ_prod_univ,
    fderivWithin_univ, derivative hw hk hf]
  simp only [atScale, zero_smul, add_zero, blend, diff, axis]

theorem time_derivative (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hk : HasCompactSupport w)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h : IntervalOK J) {z : SpaceTime} (hz : z ∈ strip J) :
    dt J (blend w f) z = ∫ y, w y • fderiv ℝ f (atScale z y) y := by
  have hi : z ∈ (univ : Set Space) ×ˢ (univ : Set ℝ) := ⟨mem_univ _, mem_univ _⟩
  have hd := time_hasDeriv (smooth hw hk hf).contDiffOn hi
  rw [univ_prod_univ, fderivWithin_univ, derivative hw hk hf] at hd
  have he := (hd.mono (subset_univ J)).derivWithin (h.unique _ hz.2)
  simpa only [atScale, one_smul, zero_add, dt] using he

end DoubleExp.Heat
