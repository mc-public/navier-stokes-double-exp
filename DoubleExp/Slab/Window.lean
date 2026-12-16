module

public import DoubleExp.Slab.Tonelli
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full time coverage and the weighted slice used by the growing phase

Instead of integrating dt/t we sum the estimates for t = δ · 2^(-n-1). Their windows
cover every positive time up to δ. The common endpoint at zero is a null set only in
this time integral; no initial trace term is discarded in either Carleman estimate.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set MeasureTheory Real
open scoped ENNReal

def dyadic (n : ℕ) := δ * (1 / 2) ^ (n + 1)
def latter := Icc (δ / 2) δ

theorem dyadic_mem (n : ℕ) : dyadic n ∈ short :=
  ⟨mul_pos δ_pos (by positivity), mul_le_of_le_one_right δ_pos.le
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem cover_time : short ⊆ ⋃ n : ℕ, window (dyadic n) := by
  intro s hs
  have hp := δ_pos
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hs.1 hp)
    ((div_le_one hp).mpr hs.2) (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
  rw [lt_div_iff₀ hp] at hl
  rw [div_le_iff₀ hp] at hu
  refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
  · rw [dyadic, mul_comm]
    exact hl.le
  · rw [dyadic, pow_succ]
    linarith only [hu]

theorem dyadic_root (n : ℕ) : √(√(dyadic n)) ≤ (7 / 8 : ℝ) ^ n := by
  have hc : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ 4 := by norm_num
  have he : dyadic n ≤ (1 / 2 : ℝ) ^ n := by
    rw [dyadic, pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith [δ_small])
  rw [sqrt_le_iff, sqrt_le_iff]
  refine ⟨by positivity, by positivity, he.trans ?_⟩
  rw [← pow_mul, ← pow_mul, show n * (2 * 2) = 4 * n by ring, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hc n

theorem sum_cost {C : ℝ} (hc : 0 < C) :
    (∑' n : ℕ, ENNReal.ofReal (64 * √C * (7 / 8 : ℝ) ^ n)) = ENNReal.ofReal (512 * √C) := by
  have hq := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
  have ht := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
  have h₀ (n : ℕ) : 0 ≤ 64 * √C * (7 / 8 : ℝ) ^ n := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg h₀ (hq.mul_left _), tsum_mul_left, ht]
  congr 1
  ring

variable {a B C : ℝ} {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)}

def X₀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : SpaceTime → E) (a B : ℝ) := ∫⁻ s in Icc 0 δ, slice v a B s

theorem sum_windows (h : Params a B) (hv : SlabInput a B v) (hc : 0 < C)
    (ha : AverageEstimate C) : X₀ v a B ≤ ENNReal.ofReal (512 * √C) := by
  unfold X₀
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← sum_cost hc]
  refine (lintegral_mono_set cover_time).trans ((lintegral_iUnion_le _ _).trans ?_)
  apply tsum_le_tsum
  intro j
  have ht := dyadic_mem j
  refine (window_bound h ht hv).trans ((center_upper h ht hv hc ha).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dyadic_root j) (by positivity))

theorem longitudinal_bound : ∃ C : ℝ, 0 < C ∧ ∀ {a B : ℝ} {n : ℕ}
    {v : SpaceTime → EuclideanSpace ℝ (Fin n)}, Params a B → SlabInput a B v →
    X₀ v a B ≤ ENNReal.ofReal C := by
  obtain ⟨C, hc, ha⟩ := average_estimate
  exact ⟨512 * √C, by positivity, fun h hv ↦ sum_windows h hv hc ha⟩

theorem latter_subset : latter ⊆ Icc 0 δ := Icc_subset_Icc (by linarith [δ_pos]) le_rfl

theorem δ_le_one : δ ≤ 1 := by norm_num [δ]

theorem slice_measurable (h : Params a B) (hv : SlabInput a B v) :
    AEMeasurable (slice v a B) (volume.restrict latter) := by
  let f := fun s (x : Space) ↦ ENNReal.ofReal (exp (2 * κ * x 0 ^ 2)) * restricted v a B (x, s)
  have hf : Measurable (Function.uncurry f) := by
    have hm := restricted_measurable hv
    have hp : Continuous (fun p : ℝ × Space ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_snd
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (hp.pow 2))).measurable).mul
      (hm.comp measurable_swap)
  have he := hf.lintegral_prod_right (ν := volume.restrict (core a B))
  refine he.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet latter from measurableSet_Icc)] with s hs
  have ht : s ∈ unitTime := Icc_subset_Icc le_rfl δ_le_one (latter_subset hs)
  apply setLIntegral_congr_fun (Restart.slab_measurable _ _)
  intro x hx
  dsimp only [f]
  rw [restricted_eq v (h.core_sub hx) ht, density, ENNReal.ofReal_mul (exp_pos _).le]

theorem select_slice (h : Params a B) (hv : SlabInput a B v) :
    ∃ s ∈ latter, slice v a B s ≤ ENNReal.ofReal (2 / δ) * X₀ v a B := by
  have hd := δ_pos
  have he : volume latter = ENNReal.ofReal (δ / 2) := by
    rw [latter, Real.volume_Icc, show δ - δ / 2 = δ / 2 by ring]
  have hp : 0 < δ / 2 := by positivity
  obtain ⟨s, hs, ht⟩ := exists_le_setLAverage (by rw [he]; exact (ENNReal.ofReal_pos.mpr hp).ne')
    (by rw [he]; exact ENNReal.ofReal_ne_top) (slice_measurable h hv)
  refine ⟨s, hs, ht.trans ?_⟩
  rw [setLAverage_eq, he, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hp, inv_div]
  exact mul_le_mul_right (lintegral_mono_set latter_subset) _

end DoubleExp.Slab
