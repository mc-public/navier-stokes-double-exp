module

public import PoolProbe.CenterFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale-sensitive integral budget for the full stress

Removing the normalization costs `r^(4/3)` on both terms in the stress.
The volume factor in Hölder costs `r^(5/3)`. Together these give exactly
`r^3`, to which the doubled pressure decay adds `r^(3/2)`.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set MeasureTheory Real Smallness Energy Elliptic
open scoped ENNReal

def centeredStress (u : Velocity) (p : Pressure) (r : ℝ) (i j : Fin 3) : ScalarField :=
  tensor u i j + diagonal (centered p 0 r) i j

def shellVolume := (volume (Q 1) ^ (1 / 3 : ℝ)).toReal

variable {u : Velocity} {p : Pressure} {r E M θ ε : ℝ}

theorem recover_power {a b : ℝ} {N : ℝ≥0∞} (hr : 0 < r)
    (h : ENNReal.ofReal (r ^ (-a)) * N ≤ ENNReal.ofReal b) :
    N ≤ ENNReal.ofReal (r ^ a * b) := by
  have hh := mul_le_mul_right h (ENNReal.ofReal (r ^ a))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hh

theorem tensor_local (hu : Continuous u) (r : ℝ) (i j : Fin 3) :
    eLpNorm (tensor u i j) (3 / 2) (volume.restrict (Q r)) ≤
      eLpNorm u 3 (volume.restrict (Q r)) ^ 2 := by
  have he := eLpNorm_norm_rpow (p := 3 / 2) u
    (hu.aestronglyMeasurable (μ := volume.restrict (Q r))) (by norm_num : (0 : ℝ) < 2)
  have heq : (3 / 2 : ℝ≥0∞) * 2 = 3 := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((2 : ℝ≥0∞)⁻¹),
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  simp only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, heq, ENNReal.rpow_ofNat] at he
  rw [← he]
  have hc (k : Fin 3) : Continuous (component u k) := (EuclideanSpace.proj k).continuous.comp hu
  apply eLpNorm_mono ((hc i).mul (hc j)).aestronglyMeasurable
  intro z
  change ‖u z i * u z j‖ ≤ ‖‖u z‖ ^ 2‖
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

theorem centeredStress_norm (hu : Continuous u) (hr : 0 < r) (hn : 0 ≤ E) (he : E ≤ 1)
    (hm : 0 ≤ M) (hv : localVelocity u 0 0 r ≤ ENNReal.ofReal (E * slow r))
    (hp : pressureOscillation p 0 0 r ≤ ENNReal.ofReal (M * E * fast r)) (i j : Fin 3) :
    eLpNorm (centeredStress u p r i j) (3 / 2) (volume.restrict (Q r)) ≤
      ENNReal.ofReal (r ^ (4 / 3 : ℝ) * ((1 + M) * E * fast r)) := by
  have hf := fast_pos hr
  have hs := slow_pos hr
  have hd : eLpNorm (diagonal (centered p 0 r) i j) (3 / 2) (volume.restrict (Q r)) ≤
      ENNReal.ofReal (r ^ (4 / 3 : ℝ) * (M * E * fast r)) := by
    unfold diagonal
    split
    · exact recover_power hr hp
    · rw [eLpNorm_zero]; exact zero_le
  have ht := (tensor_local hu r i j).trans (ENNReal.pow_le_pow_left (recover_power hr hv))
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, slow_square hr,
    ← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat,
    show (2 / 3 * 2 : ℝ) = 4 / 3 by norm_num] at ht
  refine (eLpNorm_add_le q_ge_one).trans ((add_le_add ht hd).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul, one_mul, add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by
    rw [pow_two]; exact mul_le_of_le_one_right hn he) hf.le) _

theorem shell_volume_eq (hr : 0 < r) :
    volume (Q r) ^ (1 / 3 : ℝ) = ENNReal.ofReal (r ^ (5 / 3 : ℝ) * shellVolume) := by
  have : IsFiniteMeasure (volume.restrict (Q 1)) := finite_cylinder 0 0 1
  have ht : volume (Q 1) ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  rw [volume_concentric hr, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast_mul hr.le,
    Nat.cast_ofNat, mul_one_div, ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ (5 / 3 : ℝ)),
    shellVolume, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ht)]

theorem scale_lone {f : ScalarField} {A : ℝ} (hr : 0 < r) (ha : 0 ≤ A)
    (hb : eLpNorm f (3 / 2) (volume.restrict (Q r)) ≤
      ENNReal.ofReal (r ^ (4 / 3 : ℝ) * A)) :
    IntegrableOn f (Q r) volume ∧ (∫ z in Q r, ‖f z‖) ≤ shellVolume * A * r ^ 3 := by
  have : IsFiniteMeasure (volume.restrict (Q r)) := finite_cylinder 0 0 r
  have hf : MemLp f (3 / 2) (volume.restrict (Q r)) := hb.trans_lt ENNReal.ofReal_lt_top
  have hi := hf.integrable q_ge_one
  refine ⟨hi, ?_⟩
  have hh := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ q_ge_one hf.aestronglyMeasurable).trans
    (mul_le_mul_left hb _)
  rw [ENNReal.toReal_one, one_div_one, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi, Measure.restrict_apply_univ,
    show 1 - 1 / (3 / 2 : ℝ≥0∞).toReal = (1 / 3 : ℝ) by norm_num [ENNReal.toReal_div],
    shell_volume_eq hr, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by unfold shellVolume; positivity)] at hh
  have he : r ^ (4 / 3 : ℝ) * r ^ (5 / 3 : ℝ) = r ^ 3 := by
    rw [← Real.rpow_add hr, show (4 / 3 + 5 / 3 : ℝ) = 3 by norm_num, Real.rpow_ofNat]
  exact hh.trans_eq (by rw [← he]; ring)

theorem shell_budget (h : DecayAt θ ε M) (hc : Core u p) (hn : 0 ≤ E) (he : E ≤ ε)
    (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal E) (n : ℕ) (i j : Fin 3) :
    IntegrableOn (centeredStress u p (θ ^ n) i j) (Q (θ ^ n)) volume ∧
      (∫ z in Q (θ ^ n), ‖centeredStress u p (θ ^ n) i j z‖) ≤
        shellVolume * ((1 + M) * E * fast (θ ^ n)) * (θ ^ n) ^ 3 := by
  have hr := pow_pos h.pos n
  have hm := zero_le_one.trans h.large
  have hf := fast_pos hr
  obtain ⟨hv, hp⟩ := h.bound hc hn he hy n
  exact scale_lone hr (by positivity) (centeredStress_norm hc.velocity.continuous hr hn
    (he.trans h.unit) hm (le_self_add.trans hv) hp i j)

end DoubleExp.Pool.HeatKernel
