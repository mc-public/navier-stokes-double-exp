module

public import DoubleExp.Smallness.Cutoff
public import DoubleExp.Heat.Products
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic cost of the local energy test

Writing E for the unit size, the pressure only has an L^(3/2) bound of order E,
not E². We therefore pair it with the L³ velocity before integration. Replacing
this product by |p|^(3/2) would lose the needed power of the small parameter.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Energy
open scoped ENNReal

def load (u : Velocity) (p : Pressure) : ScalarField :=
  ((fun z ↦ ‖u z‖) + speed u) + fun z ↦ ‖p z‖
def volumeCost : ℝ := volume.real (Q 1) ^ (1 / 3 : ℝ)
def energyCost (K : ℝ) := 2 * K * (volumeCost + 2)

variable {K E s : ℝ} {u : Velocity} {p : Pressure} {z : SpaceTime}

theorem volumeCost_nonneg : 0 ≤ volumeCost := rpow_nonneg measureReal_nonneg _

theorem energyCost_pos (hk : TestBound K) : 0 < energyCost K :=
  mul_pos (mul_pos zero_lt_two hk.pos) (add_pos_of_nonneg_of_pos volumeCost_nonneg zero_lt_two)

theorem Controlled.load_norm (h : Controlled E u p) :
    eLpNorm (load u p) (3 / 2) (volume.restrict (Q 1)) ≤ ENNReal.ofReal ((volumeCost + 2) * E) := by
  let μ := volume.restrict (Q 1)
  have hf := h.velocity.continuous.aestronglyMeasurable (μ := μ)
  have ht := h.nonneg
  have hv := volumeCost_nonneg
  have hc : eLpNorm (fun z ↦ ‖u z‖) (3 / 2) μ ≤ ENNReal.ofReal (volumeCost * E) := by
    have hq : (3 / 2 : ℝ≥0∞) ≤ 3 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf
    have hfin : volume (Q 1) ≠ ⊤ := isFiniteMeasure_restrict.mp (finite_cylinder 0 0 1)
    rw [eLpNorm_norm u hf, ENNReal.ofReal_mul hv, mul_comm, volumeCost, measureReal_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hfin]
    unfold μ at hh
    rw [Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofNat, show (1 / (3 / 2) - 1 / 3 : ℝ) = 1 / 3 by norm_num] at hh
    exact hh.trans (mul_le_mul_left h.speed_bound _)
  have hs : eLpNorm (speed u) (3 / 2) μ ≤ ENNReal.ofReal E := by
    have he := eLpNorm_norm_rpow (p := 3 / 2) u hf (by norm_num : (0 : ℝ) < 2)
    simp only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat,
      mul_comm (3 / 2 : ℝ≥0∞) 2, Stopping.twice_half] at he
    refine he.trans_le ((ENNReal.pow_le_pow_left h.speed_bound).trans ?_)
    rw [← ENNReal.ofReal_pow ht, pow_two]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ht h.small)
  have hp : eLpNorm (fun z ↦ ‖p z‖) (3 / 2) μ ≤ ENNReal.ofReal E := by
    rw [eLpNorm_norm p h.pressure.continuous.aestronglyMeasurable]
    exact h.pressure_bound
  unfold load
  refine (eLpNorm_add_le q_ge_one).trans ((add_le_add
    ((eLpNorm_add_le q_ge_one).trans (add_le_add hc hs)) hp).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) ht, ← ENNReal.ofReal_add (by positivity) ht]
  congr 1
  ring

theorem work_point (hK : TestBound K) (u : Velocity) (p : Pressure) (hz : z ∈ Q 1) :
    |work univ ψ u p z| ≤ 2 * K * ‖‖u z‖ • load u p z‖ := by
  have hk := hK.pos
  have h₁ := mul_le_mul_of_nonneg_right (hK.time z hz) (sq_nonneg ‖u z‖)
  have h₂ := mul_le_mul_of_nonneg_right (hK.second z hz) (sq_nonneg ‖u z‖)
  have h₃ := (advect_bound u ψ z).trans
    (mul_le_mul_of_nonneg_left (hK.first z hz) (norm_nonneg _))
  have h₄ : |Energy.head u p z| ≤ ‖u z‖ ^ 2 + 2 * |p z| := by
    change |‖u z‖ ^ 2 + 2 * p z| ≤ _
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_mul,
      abs_of_pos zero_lt_two])
  have hh := mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)
  have hl : 0 ≤ load u p z := by simp only [load, Pi.add_apply, speed]; positivity
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hl]
  simp only [work, flux, Pi.add_apply, Pi.mul_apply, speed, load, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖u z‖)]
  linarith only [h₁, h₂, hh, mul_nonneg hk.le (pow_nonneg (norm_nonneg (u z)) 3)]

theorem Controlled.load_product (h : Controlled E u p) :
    (∫⁻ z in Q 1, ‖‖u z‖ • load u p z‖ₑ) ≤
      ENNReal.ofReal E * ENNReal.ofReal ((volumeCost + 2) * E) := by
  have : ENNReal.HolderTriple 3 (3 / 2) 1 := Heat.holder_three_half
  have hu := h.velocity.continuous.aestronglyMeasurable (μ := volume.restrict (Q 1))
  have hl : Continuous (load u p) := by
    have hh := h.velocity.continuous
    exact (hh.norm.add (hh.norm.pow 2)).add h.pressure.continuous.norm
  have he := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 3 / 2) (r := 1)
    hu.norm hl.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hu.norm.smul hl.aestronglyMeasurable),
    eLpNorm_norm u hu] at he
  exact he.trans (mul_le_mul h.speed_bound h.load_norm zero_le zero_le)

theorem Controlled.work_bound (h : Controlled E u p) (hK : TestBound K) :
    (∫⁻ z in Q 1, ‖work univ ψ u p z‖ₑ) ≤ ENNReal.ofReal (energyCost K * E ^ 2) := by
  have hk := hK.pos
  have he := h.nonneg
  have hh := (mul_le_mul_right h.load_product (ENNReal.ofReal (2 * K)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul he,
    ← ENNReal.ofReal_mul (by positivity),
    show 2 * K * (E * ((volumeCost + 2) * E)) = energyCost K * E ^ 2 by unfold energyCost; ring]
    at hh
  refine le_trans ?_ hh
  apply setLIntegral_mono' (show MeasurableSet (Q 1) from measurableSet_ball.prod measurableSet_Ioo)
  intro z hz
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (work_point hK u p hz)

end DoubleExp.Smallness
