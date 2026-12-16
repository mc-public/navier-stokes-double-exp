module

public import DoubleExp.Weights.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localizing a field given only inside an open spatial region

The space multiplier is zero on a neighborhood of every point outside the region.
This lets us use the original total function without extending its differential
equation or taking any trace on a lateral face.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Filter Real
open scoped Topology

def static (ψ : Space → ℝ) (z : SpaceTime) : ℝ := ψ z.1

structure Localization (D : Set Space) (ψ : Space → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  outside : ∀ y ∉ D, ψ =ᶠ[𝓝 y] 0
  value : ∀ y, |ψ y| ≤ K
  gradient : ∀ z, √(gradSq (static ψ) z) ≤ K
  laplacian : ∀ z, |lap (static ψ) z| ≤ K

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {D : Set Space} {V : SpaceTime → E} {ψ : Space → ℝ} {K L : ℝ} {z : SpaceTime}

def localize (ψ : Space → ℝ) (V : SpaceTime → E) : SpaceTime → E := static ψ • V

theorem Localization.nonneg (hp : Localization D ψ K) : 0 ≤ K :=
  (abs_nonneg _).trans (hp.value 0)

theorem Localization.smooth_field (hp : Localization D ψ K) (hD : IsOpen D)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J)) : Smooth J (localize ψ V) := by
  apply contDiffOn_of_locally_contDiffOn
  intro y _
  by_cases hy : y.1 ∈ D
  · refine ⟨D ×ˢ univ, hD.prod isOpen_univ, ⟨hy, mem_univ _⟩, ?_⟩
    have hs : ContDiff ℝ (⊤ : ℕ∞) (static ψ) := hp.smooth.comp contDiff_fst
    exact hs.contDiffOn.smul (hv.mono fun _ hx ↦ ⟨hx.2.1, hx.1.2⟩)
  · have he : localize ψ V =ᶠ[𝓝 y] 0 := by
      filter_upwards [(hp.outside _ hy).comp_tendsto (continuousAt_fst (p := y))] with x hx
      change ψ x.1 • V x = 0
      rw [show ψ x.1 = 0 from hx, zero_smul]
    obtain ⟨U, hu, ho, hyu⟩ := mem_nhds_iff.mp he
    exact ⟨U, ho, hyu, contDiffOn_const.congr (fun _ hx ↦ hu hx.2)⟩

theorem local_zero (V : SpaceTime → E) (hz : ψ =ᶠ[𝓝 z.1] 0) :
    localize ψ V z = 0 ∧ (∀ i, dx i (localize ψ V) z = 0) ∧
      ∀ J : Set ℝ, backwardHeat J (localize ψ V) z = 0 := by
  have he : (fun y ↦ localize ψ V (y, z.2)) =ᶠ[𝓝 z.1] (fun _ ↦ (0 : E)) := by
    filter_upwards [hz] with y hy
    change ψ y • V (y, z.2) = 0
    rw [show ψ y = 0 from hy, zero_smul]
  have hd (i : Fin 3) : (fun y ↦ dx i (localize ψ V) (y, z.2)) =ᶠ[𝓝 z.1] (fun _ ↦ (0 : E)) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp [dx, hy]
  refine ⟨he.eq_of_nhds, fun i ↦ (hd i).eq_of_nhds, fun J ↦ ?_⟩
  have ht : (fun t ↦ localize ψ V (z.1, t)) = fun _ ↦ (0 : E) := by
    funext t
    change ψ z.1 • V (z.1, t) = 0
    rw [show ψ z.1 = 0 from hz.eq_of_nhds, zero_smul]
  rw [backwardHeat, dt, ht, derivWithin_fun_const, Pi.zero_apply, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  change fderiv ℝ (fun x ↦ dx i (localize ψ V) (x, z.2)) z.1 (EuclideanSpace.single i 1) = 0
  rw [(hd i).fderiv_eq, fderiv_fun_const]
  rfl

theorem envelope_zero (J : Set ℝ) (V : SpaceTime → E) (hz : ψ =ᶠ[𝓝 z.1] 0) :
    envelope J (localize ψ V) z = 0 := by
  obtain ⟨hv, hd, ht⟩ := local_zero (z := z) V hz
  simp [envelope, energy, gradSq, hv, hd, ht]

theorem localize_same (V : SpaceTime → E) (hz : ψ =ᶠ[𝓝 z.1] 1) :
    localize ψ V z = V z ∧ (∀ i, dx i (localize ψ V) z = dx i V z) ∧
      ∀ J : Set ℝ, backwardHeat J (localize ψ V) z = backwardHeat J V z := by
  have he : (fun y ↦ localize ψ V (y, z.2)) =ᶠ[𝓝 z.1] (fun y ↦ V (y, z.2)) := by
    filter_upwards [hz] with y hy
    change ψ y • V (y, z.2) = V (y, z.2)
    rw [show ψ y = 1 from hy, one_smul]
  have hd (i : Fin 3) : (fun y ↦ dx i (localize ψ V) (y, z.2)) =ᶠ[𝓝 z.1]
      (fun y ↦ dx i V (y, z.2)) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hy
  refine ⟨he.eq_of_nhds, fun i ↦ (hd i).eq_of_nhds, fun J ↦ ?_⟩
  have ht : (fun t ↦ localize ψ V (z.1, t)) = fun t ↦ V (z.1, t) := by
    funext t
    change ψ z.1 • V (z.1, t) = V (z.1, t)
    rw [show ψ z.1 = 1 from hz.eq_of_nhds, one_smul]
  rw [backwardHeat, backwardHeat, dt, ht]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) (hd i).fderiv_eq

theorem local_grad (hp : Localization D ψ K) (hD : IsOpen D)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J)) (hz : z ∈ D ×ˢ J) :
    gradSq (localize ψ V) z ≤ 2 * K ^ 2 * energy V z := by
  have hg := hp.gradient z
  have hg' : gradSq (static ψ) z ≤ K ^ 2 := by
    simpa only [sq_sqrt (gradSq_nonneg _ _)] using pow_le_pow_left₀ (sqrt_nonneg _) hg 2
  have hψ : ‖static ψ z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hp.value z.1) 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) (static ψ) := hp.smooth.comp contDiff_fst
  calc
    _ ≤ ∑ i, 2 * (‖static ψ z‖ ^ 2 * ‖dx i V z‖ ^ 2 +
        ‖dx i (static ψ) z‖ ^ 2 * ‖V z‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [localize, dx_smul i hD hs.contDiffOn hv hz]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      rw [norm_smul, norm_smul, ← mul_pow, ← mul_pow]
      exact add_sq_le
    _ = 2 * (‖static ψ z‖ ^ 2 * gradSq V z + gradSq (static ψ) z * ‖V z‖ ^ 2) := by
      simp only [gradSq, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_add]
    _ ≤ _ := by
      rw [energy]
      linarith only [mul_le_mul_of_nonneg_right hψ (gradSq_nonneg V z),
        mul_le_mul_of_nonneg_right hg' (sq_nonneg ‖V z‖)]

theorem local_heat (hp : Localization D ψ K) (h : IntervalOK J) (hD : IsOpen D)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J)) (hz : z ∈ D ×ˢ J)
    (he : ‖backwardHeat J V z‖ ≤ L * (‖V z‖ + √(gradSq V z))) :
    ‖backwardHeat J (localize ψ V) z‖ ≤ K * (L + 2) * (‖V z‖ + √(gradSq V z)) := by
  have hk := hp.nonneg
  have hm : ‖∑ i : Fin 3, dx i (static ψ) z • dx i V z‖ ≤ K * √(gradSq V z) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul]
    exact (sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖dx i (static ψ) z‖)
      (fun i ↦ ‖dx i V z‖)).trans (mul_le_mul_of_nonneg_right (hp.gradient z) (sqrt_nonneg _))
  have ht := heat_smul_static ψ hD h.unique hp.smooth hv hz
  change backwardHeat J (localize ψ V) z = ψ z.1 • backwardHeat J V z +
    lap (static ψ) z • V z + (2 : ℝ) • ∑ i, dx i (static ψ) z • dx i V z at ht
  rw [ht]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul_of_nonneg zero_le_two, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith only [hm, mul_le_mul_of_nonneg_left he hk,
    mul_le_mul_of_nonneg_right (hp.value z.1) (norm_nonneg (backwardHeat J V z)),
    mul_le_mul_of_nonneg_right (hp.laplacian z) (norm_nonneg (V z)),
    mul_nonneg hk (norm_nonneg (V z))]

def cost (K L : ℝ) : ℝ := 3 * K ^ 2 + 2 * (K * (L + 2)) ^ 2

theorem cost_nonneg (K L : ℝ) : 0 ≤ cost K L := by unfold cost; positivity

theorem local_envelope (hp : Localization D ψ K) (h : IntervalOK J) (hD : IsOpen D)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) V (D ×ˢ J)) (hz : z ∈ D ×ˢ J)
    (he : ‖backwardHeat J V z‖ ≤ L * (‖V z‖ + √(gradSq V z))) :
    envelope J (localize ψ V) z ≤ cost K L * energy V z := by
  have h₁ : ‖localize ψ V z‖ ^ 2 ≤ K ^ 2 * energy V z := by
    change ‖ψ z.1 • V z‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hp.value _) 2)
      (le_add_of_nonneg_right (gradSq_nonneg _ _)) (sq_nonneg _) (sq_nonneg _)
  have h₂ := local_grad hp hD hv hz
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) (local_heat hp h hD hv hz he) 2
  have h₄ : (‖V z‖ + √(gradSq V z)) ^ 2 ≤ 2 * energy V z := by
    refine add_sq_le.trans ?_
    rw [sq_sqrt (gradSq_nonneg _ _), energy]
  rw [mul_pow] at h₃
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
  rw [envelope, energy, cost]
  linarith only [h₁, h₂, h₅]

end DoubleExp.Conj.Cut
