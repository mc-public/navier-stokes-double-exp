module

public import DoubleExp.Smallness.Six
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear L^(10/3) estimate on Q₇/₈

At each time, factor the integrand as |u|^(4/3) |u|² and use conjugate exponents
3/2 and 3. Take the kinetic bound before integrating the squared L⁶ norm in
time. The resulting power of E is 10/3, with no division by E.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Spatial Energy
open scoped ENNReal

def moment (u : Velocity) (t : ℝ) := ∫⁻ x in B inner, ‖u (x, t)‖ₑ ^ (10 / 3 : ℝ)
def powerCost (M K : ℝ) := (M ^ (2 / 3 : ℝ) * sixCost M K) ^ (3 / 10 : ℝ)

variable {u : Velocity} {p : Pressure} {E t M K : ℝ}

theorem moment_le {α V : Type} [MeasurableSpace α] [NormedAddCommGroup V] {μ : Measure α}
    {f : α → V} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (10 / 3 : ℝ) ∂μ) ≤
      (eLpNorm f 2 μ ^ 2) ^ (2 / 3 : ℝ) * eLpNorm f 6 μ ^ 2 := by
  have hc : Real.HolderConjugate (3 / 2) 3 := by rw [Real.holderConjugate_iff]; norm_num
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (hf.eNorm.pow_const (4 / 3 : ℝ))
    (hf.eNorm.pow_const (2 : ℝ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 3)
    (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul] at he
  norm_num [ENNReal.rpow_ofNat] at he
  refine he.trans_eq ?_
  rw [norm_power hf (by decide : 2 ≠ 0), norm_power hf (by decide : 6 ≠ 0),
    ← ENNReal.rpow_natCast_mul _ 6]
  norm_num [ENNReal.rpow_ofNat]

theorem Core.moment_bound (h : Core u p) (hu : Budget u E M) (ht : t ∈ innerTimes) :
    moment u t ≤ ENNReal.ofReal (M * E ^ 2) ^ (2 / 3 : ℝ) * six u (B inner) t ^ 2 := by
  have hm := (slice_continuous h.vel (mem_univ t)).aestronglyMeasurable
    (μ := volume.restrict (B inner))
  refine (moment_le hm).trans (mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  rw [← kinetic_sq h.vel (mem_univ t)]
  exact (lintegral_mono_set (ball_subset_ball inner_lt.le)).trans (hu.kinetic t ht)

theorem times_inner : times inner ⊆ innerTimes := by
  intro t ht
  exact ⟨by linarith [ht.1, show inner ^ 2 ≤ radius ^ 2 from
    pow_le_pow_left₀ inner_pos.le inner_lt.le _], ht.2.le⟩

theorem Core.total_moment (h : Core u p) (hk : 0 < K) (hb : ∀ z, √(gradSq (static χ) z) ≤ K)
    (hm : 0 < M) (hu : Budget u E M) :
    (∫⁻ z in Q inner, ‖u z‖ₑ ^ (10 / 3 : ℝ)) ≤
      ENNReal.ofReal (M * E ^ 2) ^ (2 / 3 : ℝ) * ENNReal.ofReal (sixCost M K * E ^ 2) := by
  have he : (∫⁻ z in Q inner, ‖u z‖ₑ ^ (10 / 3 : ℝ)) = ∫⁻ t in times inner, moment u t := by
    change (∫⁻ z in B inner ×ˢ times inner, ‖u z‖ₑ ^ (10 / 3 : ℝ) ∂volume.prod volume) = _
    exact setLIntegral_prod_symm _ (h.velocity.continuous.aestronglyMeasurable.eNorm.pow_const _)
  rw [he]
  refine (lintegral_mono_set times_inner).trans ?_
  refine (setLIntegral_mono' (show MeasurableSet innerTimes from measurableSet_Icc)
    (fun _ ht ↦ h.moment_bound hu ht)).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top)]
  exact mul_le_mul_right (h.six_time hk hb hm hu) _

theorem powerCost_pos (hm : 0 < M) (K : ℝ) : 0 < powerCost M K :=
  rpow_pos_of_pos (mul_pos (rpow_pos_of_pos hm _) (sixCost_pos hm K)) _

theorem powerCost_eq (hm : 0 < M) (he : 0 ≤ E) (K : ℝ) :
    ENNReal.ofReal (M * E ^ 2) ^ (2 / 3 : ℝ) * ENNReal.ofReal (sixCost M K * E ^ 2) =
      ENNReal.ofReal (powerCost M K * E) ^ (10 / 3 : ℝ) := by
  have hc := sixCost_pos hm K
  have hp := powerCost_pos hm K
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hm.le (sq_nonneg _),
    Real.mul_rpow hp.le he, powerCost, ← Real.rpow_mul (by positivity),
    show (3 / 10 : ℝ) * (10 / 3) = 1 by norm_num, Real.rpow_one]
  have hh : (E ^ 2) ^ (2 / 3 : ℝ) * E ^ 2 = E ^ (10 / 3 : ℝ) := by
    rw [← Real.rpow_natCast_mul he, ← Real.rpow_natCast E 2,
      ← Real.rpow_add_of_nonneg he (by norm_num) (by norm_num)]
    norm_num
  rw [← hh]
  congr 1
  ring

theorem Controlled.ten_thirds (h : Controlled E u p) (hk : 0 < K)
    (hb : ∀ z, √(gradSq (static χ) z) ≤ K) (hm : 0 < M) (hu : Budget u E M) :
    eLpNorm u (10 / 3) (volume.restrict (Q inner)) ≤ ENNReal.ofReal (powerCost M K * E) := by
  have he := h.total_moment hk hb hm hu
  rw [powerCost_eq hm h.nonneg K] at he
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness)
    h.velocity.continuous.aestronglyMeasurable, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_le_iff (by norm_num)]
  exact he

theorem local_interpolation : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Core u p → 0 ≤ E → E ≤ 1 → localSize u p 0 0 1 ≤ ENNReal.ofReal E →
      eLpNorm u (10 / 3) (volume.restrict (Q (7 / 8))) ≤ ENNReal.ofReal (C * E) := by
  obtain ⟨M, hm, H⟩ := energy_budget
  obtain ⟨K, hk, hb⟩ := χ_bound
  refine ⟨powerCost M K, powerCost_pos hm K, ?_⟩
  intro v q E h hn hs hy
  have hv := h.control hn hs hy
  exact hv.ten_thirds hk hb hm (H hv)

end DoubleExp.Smallness
