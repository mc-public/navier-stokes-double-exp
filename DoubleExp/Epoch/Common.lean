module

public import DoubleExp.Epoch.Window
public import DoubleExp.Energy.Flux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a scalar time budget to simultaneous small cylinders

The time window is selected before the arbitrary spatial center. In particular
there is no covering-number cost on the unbounded spatial domain.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.GoodTime

open MeasureTheory Metric Real Set Conj Spatial Stopping
open scoped ENNReal

def interval := Icc (-2 : ℝ) 0
def radius (c A : ℝ) := c / A ^ 5

variable {A c K r t b ε : ℝ} {v : Velocity} {p : Pressure}

theorem spatial_mass (hv : Smooth interval v) (hp : Smooth interval p) (ht : t ∈ interval)
    (x : Space) (hr : 0 < r) :
    (∫⁻ y in ball x r, amount v p (y, t)) ≤ ENNReal.ofReal (r * volumeFactor) * size v p t := by
  have hc : Continuous (fun y ↦ density v p (y, t)) :=
    ((slice_continuous hv ht).norm.pow 3).add
      ((slice_continuous hp ht).abs.rpow_const fun _ ↦ .inr (by norm_num))
  have hm := hc.aestronglyMeasurable (μ := volume.restrict (ball x r))
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ Elliptic.half_ge_one hm
  rw [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 / 1 - 1 / (3 / 2) : ℝ) = 1 / 3 by norm_num, ball_volume x hr, mul_comm] at hh
  simp only [Real.eNorm_eq_ofReal (Energy.density_nonneg _ _ _)] at hh
  exact hh.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem cylinder_budget (hv : Smooth interval v) (hp : Smooth interval p) (hr : 0 < r)
    (hl : -1 / 4 ≤ b - r ^ 2) (hu : b ≤ -1 / 8) (x : Space) :
    (∫⁻ z in cylinder x b r, amount v p z) ≤
      ENNReal.ofReal (r * volumeFactor) * ∫⁻ t in Ioo (b - r ^ 2) b, size v p t := by
  have hi : Ioo (b - r ^ 2) b ⊆ interval := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs : cylinder x b r ⊆ strip interval := fun _ hz ↦ ⟨mem_univ _, hi hz.2⟩
  have hm : MeasurableSet (cylinder x b r) := measurableSet_ball.prod measurableSet_Ioo
  have hv' := (hv.continuousOn.mono hs).aestronglyMeasurable (μ := volume) hm
  have hp' := (hp.continuousOn.mono hs).aestronglyMeasurable (μ := volume) hm
  have he : AEMeasurable (amount v p) (volume.restrict (cylinder x b r)) := by
    rw [show amount v p = fun z ↦ ‖v z‖ₑ ^ (3 : ℕ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) from
      funext (amount_split v p)]
    exact (hv'.eNorm.pow_const _).add (hp'.eNorm.pow_const _)
  rw [cylinder, show (volume : Measure SpaceTime) = volume.prod volume from rfl,
    ← Measure.prod_restrict] at he ⊢
  rw [lintegral_prod_symm _ he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ioo fun _ ht ↦ spatial_mass hv hp (hi ht) x hr

theorem cancel_budget (ha : 2 ≤ A) (hk : 0 < K) (hc : 0 < c) (hε : 0 < ε)
    (hle : c ≤ ε / (16 * K * volumeFactor)) (he : r = radius c A) :
    ENNReal.ofReal (r * volumeFactor) * ENNReal.ofReal (16 * (K * A ^ 5) * r ^ 2) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (r ^ 2) := by
  have hv := volumeFactor_pos
  have hA : 0 < A := by linarith
  have hr : 0 < r := by rw [he, radius]; positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hε.le]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)] at hle
  have hd : r * (16 * K * volumeFactor) * A ^ 5 = c * (16 * K * volumeFactor) := by
    rw [he, radius]
    field_simp
  linarith only [mul_le_mul_of_nonneg_right (hd.trans_le hle) (sq_nonneg r)]

theorem simultaneous (budget : DensityBudget) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
    ∀ {A : ℝ} {v : Velocity} {p : Pressure}, 2 ≤ A → ClassicalOn v p interval →
      CriticalBound v interval A → ∃ b : ℝ, -1 / 4 ≤ b - radius c A ^ 2 ∧ b ≤ -1 / 8 ∧
        ∀ x, cylinderMass v p x b (radius c A) ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hk, hK⟩ := budget
  have hv := volumeFactor_pos
  let c := min (1 / 4) (ε / (16 * K * volumeFactor))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro A v p ha data hb
  have hA : 0 < A := by linarith
  have hr : 0 < radius c A := by unfold radius; positivity
  have hs : radius c A ≤ 1 / 4 :=
    (div_le_self hc.le (one_le_pow₀ (by linarith : 1 ≤ A))).trans (min_le_left _ _)
  obtain ⟨b, hl, hu, h⟩ := select_window hr hs (by positivity) (hK ha data hb)
  refine ⟨b, hl, hu, ?_⟩
  intro x
  obtain ⟨hf, hp, _⟩ := data (-2) 0 (by norm_num) Subset.rfl
  have hm := cylinder_budget hf.1 hp.1 hr hl hu x
  rw [cylinderMass, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  exact hm.trans ((mul_le_mul_right h _).trans (cancel_budget ha hk hc hε (min_le_right _ _) rfl))

end DoubleExp.GoodTime
