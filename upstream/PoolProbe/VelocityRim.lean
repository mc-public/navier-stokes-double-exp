module

public import PoolProbe.HeatRemote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Absolute bounds on cutoff coefficients and the two error sources -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric MeasureTheory Smallness Conj Conj.Cut
open scoped ENNReal

def rimDomain := closedBall (0 : Space) (11 / 16) ×ˢ Icc (-1 : ℝ) 0
def cutSize (z : SpaceTime) :=
  (∑ j : Fin 3, ‖dx j velocityCut z‖) + ‖dt univ velocityCut z + lap velocityCut z‖

theorem cutSize_bound : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ rimDomain,
    (∀ j, ‖dx j velocityCut z‖ ≤ K) ∧ ‖dt univ velocityCut z + lap velocityCut z‖ ≤ K := by
  have hc (f : ScalarField) (hf : Smooth univ f) : Continuous f := by
    rw [Smooth, strip, univ_prod_univ] at hf
    exact (contDiffOn_univ.mp hf).continuous
  have hh := velocityCut_test.toTest
  have h₁ := continuous_finsetSum Finset.univ
    (fun j _ ↦ (hc _ (hh.dx univ_interval j).smooth).norm)
  have h₂ := (hc _ (hh.dt univ_interval).smooth).add (hc _ (hh.lap univ_interval).smooth)
  have hm : Continuous cutSize := h₁.add h₂.norm
  have hk : IsCompact rimDomain := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hm.continuousOn
  refine ⟨max 1 L, zero_lt_one.trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  have hf : 0 ≤ cutSize z := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have he := (hL z hz).trans (le_max_right 1 L)
  rw [Real.norm_of_nonneg hf] at he
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (dx j velocityCut z)
  refine ⟨fun j ↦ ?_, (le_add_of_nonneg_left hsum).trans he⟩
  exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (dx j velocityCut z))
    (Finset.mem_univ j)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans he)

def stressSize (u : Velocity) (p : Pressure) (i : Fin 3) (z : SpaceTime) :=
  (∑ j, ‖stress u p i j z‖) + ‖u z‖

theorem stressSize_nonneg (u : Velocity) (p : Pressure) (i : Fin 3) (z : SpaceTime) :
    0 ≤ stressSize u p i z := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

theorem rim_pointwise {u : Velocity} {p : Pressure} {K : ℝ} (hK : 0 ≤ K)
    (hcut : ∀ z ∈ rimDomain, (∀ j, ‖dx j velocityCut z‖ ≤ K) ∧
      ‖dt univ velocityCut z + lap velocityCut z‖ ≤ K) (i : Fin 3) (z : SpaceTime) :
    (∀ j, ‖timeWindow (rimFlux u i j) z‖ ≤ 2 * K * interiorDomain.indicator (stressSize u p i) z) ∧
    ‖timeWindow (rimSource u p i) z‖ ≤ 2 * K * interiorDomain.indicator (stressSize u p i) z := by
  have hn : 0 ≤ interiorDomain.indicator (stressSize u p i) z :=
    indicator_nonneg (fun w _ ↦ stressSize_nonneg u p i w) z
  by_cases ht : z ∈ univ ×ˢ times 1
  · by_cases hx : z.1 ∈ closedBall 0 (11 / 16)
    · have ht' : z.2 ∈ Ioo (-1 : ℝ) 0 := by simpa only [unit_times] using ht.2
      have hc := hcut z ⟨hx, ht'.1.le, ht'.2.le⟩
      have hz : z ∈ interiorDomain :=
        ⟨closedBall_subset_ball (by norm_num : (11 / 16 : ℝ) < 3 / 4) hx, ht.2⟩
      have hu : ‖component u i z‖ ≤ ‖u z‖ := PiLp.norm_apply_le _ _
      have hu' : ‖u z‖ ≤ stressSize u p i z :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      simp only [timeWindow, indicator_of_mem ht, indicator_of_mem hz]
      constructor
      · intro j
        simp only [rimFlux, Pi.neg_apply, norm_neg, Pi.smul_apply, norm_smul, Real.norm_ofNat,
          Pi.mul_apply, norm_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hc.1 j) (hu.trans hu') (norm_nonneg _) hK)
          (by norm_num)
      · unfold rimSource
        simp only [Pi.add_apply, Pi.mul_apply]
        have hsum : ‖∑ j, dx j velocityCut z * stress u p i j z‖ ≤
            K * ∑ j, ‖stress u p i j z‖ := by
          refine (norm_sum_le _ _).trans ?_
          simp only [norm_mul, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc.1 j) (norm_nonneg _)
        have hl : ‖(dt univ velocityCut z + lap velocityCut z) * component u i z‖ ≤ K * ‖u z‖ := by
          rw [norm_mul]
          exact mul_le_mul hc.2 hu (norm_nonneg _) hK
        refine (norm_add_le _ _).trans ((add_le_add hsum hl).trans ?_)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_right (by linarith) (stressSize_nonneg u p i z)
    · have hz := velocityCut_exterior hx
      simp only [timeWindow, indicator_of_mem ht, rimFlux_vanish i _ (hz.1 _),
        rimSource_vanish i hz, norm_zero]
      exact ⟨fun _ ↦ by positivity, by positivity⟩
  · simp only [timeWindow, indicator_of_notMem ht, norm_zero]
    exact ⟨fun _ ↦ by positivity, by positivity⟩

end DoubleExp.Pool.HeatKernel
