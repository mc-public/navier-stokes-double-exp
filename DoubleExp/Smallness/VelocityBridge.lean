module

public import DoubleExp.Smallness.ThreeInterpolation
public import DoubleExp.Smallness.Iteration
public import DoubleExp.Smallness.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the two heat pieces to the one-step velocity estimate -/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open MeasureTheory Metric Real Set
open scoped ENNReal

def VelocityPieces : Prop := ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
  ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Controlled E u p → ∃ v : Velocity,
    AEStronglyMeasurable v volume ∧
    eLpNorm v (3 / 2) (volume.restrict (Q (1 / 2))) ≤ ENNReal.ofReal (A * E ^ 2) ∧
    ∀ z ∈ Q (1 / 2), ‖u z - v z‖ ≤ D * E

theorem volume_concentric {r : ℝ} (hr : 0 < r) :
    volume (Q r) = ENNReal.ofReal (r ^ 5) * volume (Q 1) := by
  change (volume.prod volume) (B r ×ˢ times r) = _ * (volume.prod volume) (B 1 ×ˢ times 1)
  rw [Measure.prod_prod, Measure.prod_prod, B, Measure.addHaar_ball_of_pos volume 0 hr,
    show Module.finrank ℝ Space = 3 by simp [Space], times, unit_times, Real.volume_Ioo,
    Real.volume_Ioo, sub_sub_cancel, sub_neg_eq_add, zero_add, ENNReal.ofReal_one, mul_one]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (pow_pos hr 3).le, ← pow_add]
  rfl

def cylinderCost (q : ℝ≥0∞) := (volume (Q 1) ^ (1 / q.toReal : ℝ)).toReal

theorem bounded_on_Q {V : Type} [NormedAddCommGroup V] {f : SpaceTime → V} {q : ℝ≥0∞}
    (hq : 0 < q.toReal) (hf : AEStronglyMeasurable f volume) {r B₀ : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B₀) (hb : ∀ z ∈ Q r, ‖f z‖ ≤ B₀) :
    eLpNorm f q (volume.restrict (Q r)) ≤
      ENNReal.ofReal (cylinderCost q * r ^ (5 / q.toReal) * B₀) := by
  have hm : MeasurableSet (Q r) := measurableSet_ball.prod measurableSet_Ioo
  have hv := eLpNorm_mono_ae (g := fun _ ↦ B₀) (p := q) hf.restrict
    ((ae_restrict_mem (μ := volume) hm).mono fun z hz ↦ by
      rw [Real.norm_of_nonneg hB]; exact hb z hz)
  have hn : q ≠ 0 := fun he ↦ by simp [he] at hq
  have ht : q ≠ ⊤ := fun he ↦ by simp [he] at hq
  have : IsFiniteMeasure (volume.restrict (Q 1)) := finite_cylinder 0 0 1
  have hfin : volume (Q 1) ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  refine hv.trans_eq ?_
  rw [eLpNorm_const' _ hn ht, Measure.restrict_apply_univ, volume_concentric hr,
    Real.eNorm_eq_ofReal hB, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat, mul_one_div]
  unfold cylinderCost
  rw [← mul_assoc, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem controlled_ten_thirds : ∃ T : ℝ, 0 < T ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p →
      eLpNorm u (10 / 3) (volume.restrict (Q (1 / 2))) ≤ ENNReal.ofReal (T * E) := by
  obtain ⟨M, hm, hM⟩ := energy_budget
  obtain ⟨K, hk, hK⟩ := χ_bound
  refine ⟨powerCost M K, powerCost_pos hm K, fun {_ _ _} h ↦ ?_⟩
  have hs : Q (1 / 2) ⊆ Q inner := by
    intro z hz
    refine ⟨ball_subset_ball (by norm_num [inner]) hz.1, ?_⟩
    have ht := hz.2
    refine ⟨?_, ht.2⟩
    exact (by norm_num [inner] : (0 : ℝ) - inner ^ 2 ≤ 0 - (1 / 2 : ℝ) ^ 2) |>.trans_lt ht.1
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans
    (h.ten_thirds hk hK hm (hM h))

theorem geometric_interpolation {A B₀ E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B₀) (hE : 0 ≤ E) :
    ENNReal.ofReal (A * E ^ 2) ^ (1 / 11 : ℝ) * ENNReal.ofReal (B₀ * E) ^ (10 / 11 : ℝ) =
      ENNReal.ofReal (A ^ (1 / 11 : ℝ) * B₀ ^ (10 / 11 : ℝ) * E ^ (12 / 11 : ℝ)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 11),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 10 / 11),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hA (sq_nonneg _), Real.mul_rpow hB hE,
    ← Real.rpow_natCast_mul hE, Nat.cast_ofNat]
  congr 1
  rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hE (by norm_num) (by norm_num)]
  norm_num

theorem local_velocity_algebra {r E I J : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (hI : 0 ≤ I)
    (hJ : 0 ≤ J) :
    ENNReal.ofReal (r ^ (-(2 / 3 : ℝ))) *
      (ENNReal.ofReal (I * E ^ (12 / 11 : ℝ)) + ENNReal.ofReal (J * r ^ (5 / 3 : ℝ) * E)) =
    ENNReal.ofReal (I * (r ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ)) + J * (r * E)) := by
  rw [mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have he : r ^ (-(2 / 3 : ℝ)) * r ^ (5 / 3 : ℝ) = r := by
    rw [← Real.rpow_add hr, show (-(2 / 3) + 5 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  calc
    _ = I * (r ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ)) +
      J * ((r ^ (-(2 / 3 : ℝ)) * r ^ (5 / 3 : ℝ)) * E) := by ring
    _ = _ := by rw [he]

theorem velocity_decay_from_pieces (hp : VelocityPieces) : VelocityDecay := by
  obtain ⟨A, D, hA, hD, hP⟩ := hp
  obtain ⟨T, hT, hU⟩ := controlled_ten_thirds
  let B₀ := T + cylinderCost (10 / 3) * D
  let I := A ^ (1 / 11 : ℝ) * B₀ ^ (10 / 11 : ℝ)
  let J := cylinderCost 3 * D
  have hB : 0 < B₀ := by unfold B₀ cylinderCost; positivity
  have hI : 0 < I := by unfold I; positivity
  have hJ : 0 ≤ J := by unfold J cylinderCost; positivity
  let L := max I J
  refine ⟨L, hI.trans_le (le_max_left _ _), ?_⟩
  intro u p E h r hr hl
  obtain ⟨v, hv, hlow, hpw⟩ := hP h
  let w := u - v
  have hw : AEStronglyMeasurable w volume := h.velocity.continuous.aestronglyMeasurable.sub hv
  have hE := h.nonneg
  have ht : 0 < (10 / 3 : ℝ≥0∞).toReal := by norm_num [ENNReal.toReal_div]
  have hrem := bounded_on_Q ht hw (by norm_num : 0 < (1 / 2 : ℝ)) (by positivity : 0 ≤ D * E) hpw
  have hrem' : eLpNorm w (10 / 3) (volume.restrict (Q (1 / 2))) ≤
      ENNReal.ofReal (cylinderCost (10 / 3) * D * E) := by
    apply hrem.trans (ENNReal.ofReal_le_ofReal ?_)
    have he := Real.rpow_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) (by positivity :
      0 ≤ 5 / (10 / 3 : ℝ≥0∞).toReal)
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg hD.le hE) he)
      (show 0 ≤ cylinderCost (10 / 3) from ENNReal.toReal_nonneg)
  have hq : (1 : ℝ≥0∞) ≤ 10 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have hhigh : eLpNorm v (10 / 3) (volume.restrict (Q (1 / 2))) ≤ ENNReal.ofReal (B₀ * E) := by
    rw [← sub_sub_cancel u v, ← show w = u - v from rfl]
    refine (eLpNorm_sub_le hq).trans ((add_le_add (hU h) hrem').trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by unfold cylinderCost; positivity)]
    congr 1
    dsimp only [B₀]
    ring
  have hthree := (three_interpolation (μ := volume.restrict (Q (1 / 2))) hv.restrict).trans
    ((mul_le_mul (ENNReal.rpow_le_rpow hlow (by norm_num))
      (ENNReal.rpow_le_rpow hhigh (by norm_num)) zero_le zero_le).trans_eq
        (geometric_interpolation hA.le hB.le hE))
  have hsmall : Q r ⊆ Q (1 / 2) := by
    intro z hz
    exact ⟨ball_subset_ball hl hz.1, ⟨by linarith [hz.2.1, pow_le_pow_left₀ hr.le hl 2], hz.2.2⟩⟩
  have hz := bounded_on_Q (by norm_num : 0 < (3 : ℝ≥0∞).toReal) hw hr
    (by positivity : 0 ≤ D * E) (fun z hz ↦ hpw z (hsmall hz))
  have hz' : eLpNorm w 3 (volume.restrict (Q r)) ≤ ENNReal.ofReal (J * r ^ (5 / 3 : ℝ) * E) := by
    refine hz.trans_eq ?_
    rw [ENNReal.toReal_ofNat]
    congr 1
    dsimp [J]
    ring
  have ht' : eLpNorm u 3 (volume.restrict (Q r)) ≤
      ENNReal.ofReal (I * E ^ (12 / 11 : ℝ)) + ENNReal.ofReal (J * r ^ (5 / 3 : ℝ) * E) := by
    have he : v + w = u := by dsimp [w]; rw [add_comm, sub_add_cancel]
    rw [← he]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsmall)).trans hthree) hz')
  unfold localVelocity
  refine (mul_le_mul_right ht' _).trans ((local_velocity_algebra hr hE hI.le hJ).trans_le ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add, add_comm (L * (r * E))]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end DoubleExp.Smallness
