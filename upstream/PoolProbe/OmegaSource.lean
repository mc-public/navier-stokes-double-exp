module

public import PoolProbe.OmegaRepresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the localized vorticity sources at every exponent -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set MeasureTheory Smallness Conj
open scoped ENNReal

variable {u : Velocity} {φ : ScalarField} {ρ R A K : ℝ} {z : SpaceTime}

theorem omegaTensor_bound (hu : ‖u z‖ ≤ A) (i j : Fin 3) :
    ‖omegaTensor u i j z‖ ≤ 2 * A * ‖curl u z‖ := by
  have hv (k : Fin 3) : ‖component u k z‖ ≤ A := (PiLp.norm_apply_le _ _).trans hu
  have hw (k : Fin 3) : ‖component (curl u) k z‖ ≤ ‖curl u z‖ := PiLp.norm_apply_le _ _
  rw [omegaTensor, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖component (curl u) i z‖, mul_assoc, two_mul]
  exact add_le_add (mul_le_mul (hv i) (hw j) (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul (hv j) (hw i) (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem omega_source_pointwise (hu : ‖u z‖ ≤ A) (hk : 0 < K)
    (hc : ‖φ z‖ ≤ K ∧ (∀ j, ‖dx j φ z‖ ≤ K) ∧ ‖dt univ φ z + lap φ z‖ ≤ K) (i : Fin 3) :
    (∀ j, ‖omegaFlux φ u i j z‖ ≤ K * (6 * A + 3) * ‖curl u z‖) ∧
    ‖omegaSource φ u i z‖ ≤ K * (6 * A + 3) * ‖curl u z‖ := by
  have ha := (norm_nonneg _).trans hu
  have hw : ‖component (curl u) i z‖ ≤ ‖curl u z‖ := PiLp.norm_apply_le _ _
  have ht (j : Fin 3) (x : ℝ) (hx : ‖x‖ ≤ K) :
      ‖x * omegaTensor u i j z‖ ≤ K * (2 * A * ‖curl u z‖) := by
    rw [norm_mul]
    exact mul_le_mul hx (omegaTensor_bound hu i j) (norm_nonneg _) hk.le
  have hv (x : ℝ) (hx : ‖x‖ ≤ K) : ‖x * component (curl u) i z‖ ≤ K * ‖curl u z‖ := by
    rw [norm_mul]
    exact mul_le_mul hx hw (norm_nonneg _) hk.le
  constructor
  · intro j
    simp only [omegaFlux, cutFlux, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_ofNat]
    refine (add_le_add (ht j _ hc.1) (mul_le_mul_of_nonneg_left
      (hv _ (hc.2.1 j)) (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
    linarith only [mul_nonneg (mul_nonneg hk.le ha) (norm_nonneg (curl u z)),
      mul_nonneg hk.le (norm_nonneg (curl u z))]
  · simp only [omegaSource, cutSource, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (hv _ hc.2.2)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ht j _ (hc.2.1 j)))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [mul_nonneg hk.le (norm_nonneg (curl u z))]

theorem omega_window_bounds (hφ : NestedCut ρ R φ) (hr : 0 < R) (hl : R ≤ 1) (ha : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity}, (∀ z ∈ Q R, ‖u z‖ ≤ A) → ∀ i z,
      (∀ j, ‖timeWindow (omegaFlux φ u i j) z‖ ≤ D * ‖(Q R).indicator (curl u) z‖) ∧
      ‖timeWindow (omegaSource φ u i) z‖ ≤ D * ‖(Q R).indicator (curl u) z‖ := by
  obtain ⟨K, hk, hb⟩ := hφ.bounds
  refine ⟨K * (6 * A + 3), by positivity, ?_⟩
  intro u hu i z
  by_cases ht : z ∈ univ ×ˢ times 1
  · simp only [timeWindow, indicator_of_mem ht]
    by_cases hz : z ∈ Q R
    · rw [indicator_of_mem hz]
      exact omega_source_pointwise (hu z hz) hk (hb z (Q_sub hr hl hz)) i
    · obtain ⟨hv, hd, ht', hl'⟩ := hφ.outer z ht.2 hz
      simp [omegaFlux, omegaSource, cutFlux, cutSource, hd, hv, ht', hl', hz]
  · simp only [timeWindow, indicator_of_notMem ht, norm_zero]
    exact ⟨fun _ ↦ by positivity, by positivity⟩

theorem omega_source_norm (hφ : NestedCut ρ R φ) (hr : 0 < R) (hl : R ≤ 1) (ha : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity}, Smooth univ u → (∀ z ∈ Q R, ‖u z‖ ≤ A) →
      ∀ (i : Fin 3) (q : ℝ≥0∞),
      (∀ j, eLpNorm (timeWindow (omegaFlux φ u i j)) q volume ≤
        ENNReal.ofReal D * eLpNorm (curl u) q (volume.restrict (Q R))) ∧
      eLpNorm (timeWindow (omegaSource φ u i)) q volume ≤
        ENNReal.ofReal D * eLpNorm (curl u) q (volume.restrict (Q R)) := by
  obtain ⟨D, hd, h⟩ := omega_window_bounds hφ hr hl ha
  refine ⟨D, hd, ?_⟩
  intro u hu hv i q
  have hm : MeasurableSet (Q R) := measurableSet_ball.prod measurableSet_Ioo
  have haux {f : ScalarField} (hf : Test univ f)
      (hb : ∀ z, ‖timeWindow f z‖ ≤ D * ‖(Q R).indicator (curl u) z‖) :
      eLpNorm (timeWindow f) q volume ≤
        ENNReal.ofReal D * eLpNorm (curl u) q (volume.restrict (Q R)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      ← Real.eNorm_eq_ofReal hd.le, ← eLpNorm_const_smul]
    apply eLpNorm_mono (window_measurable hf).aestronglyMeasurable
    intro z
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hd.le]
    exact hb z
  exact ⟨fun j ↦ haux (omegaFlux_test hφ.toTest hu i j) (fun z ↦ (h hv i z).1 j),
    haux (omegaSource_test hφ.toTest hu i) (fun z ↦ (h hv i z).2)⟩

end DoubleExp.Pool.HeatKernel
