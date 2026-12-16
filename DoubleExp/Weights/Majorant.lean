module

public import DoubleExp.Weights.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform majorants for the spatial exhaustion

The coefficients of the weight need be bounded only where the envelope is nonzero.
In particular the weight can grow without bound outside the longitudinal cutoff.
No constants from these qualitative estimates enter the final Carleman inequality.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Set Real

def Coeff (J : Set ℝ) (W a : Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip J, W z ≠ 0 → |a z| ≤ C

def Majorized (J : Set ℝ) (W : Scalar) (v : ℕ → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ z ∈ strip J, |v n z| ≤ C * W z

variable {J : Set ℝ} {W a b : Scalar} {v w : ℕ → Scalar}

theorem coeff_const (J : Set ℝ) (W : Scalar) (c : ℝ) : Coeff J W (fun _ ↦ c) :=
  ⟨|c|, abs_nonneg _, fun _ _ _ ↦ le_rfl⟩

theorem Coeff.mul (ha : Coeff J W a) (hb : Coeff J W b) : Coeff J W (fun z ↦ a z * b z) := by
  obtain ⟨A, hA, h⟩ := ha
  obtain ⟨B, hB, k⟩ := hb
  refine ⟨A * B, mul_nonneg hA hB, fun z hz hw ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h z hz hw) (k z hz hw) (abs_nonneg _) hA

theorem Coeff.half (ha : Coeff J W a) : Coeff J W (fun z ↦ a z / 2) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (coeff_const _ _ _)

theorem Majorized.add (hv : Majorized J W v) (hw : Majorized J W w) :
    Majorized J W (fun n z ↦ v n z + w n z) := by
  obtain ⟨A, hA, h⟩ := hv
  obtain ⟨B, hB, k⟩ := hw
  refine ⟨A + B, add_nonneg hA hB, fun n z hz ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h n z hz) (k n z hz))

theorem Majorized.sub (hv : Majorized J W v) (hw : Majorized J W w) :
    Majorized J W (fun n z ↦ v n z - w n z) := by
  obtain ⟨B, hB, k⟩ := hw
  simp only [sub_eq_add_neg]
  exact hv.add (w := fun n z ↦ -w n z) ⟨B, hB, fun n z hz ↦ by simpa using k n z hz⟩

theorem Majorized.sum (V : Fin 3 → ℕ → Scalar) (hV : ∀ i, Majorized J W (V i)) :
    Majorized J W (fun n z ↦ ∑ i, V i n z) := by
  choose C hc h using hV
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hc i), fun n z hz ↦ ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ h i n z hz)

theorem Majorized.mul (hv : Majorized J W v) (ha : Coeff J W a) :
    Majorized J W (fun n z ↦ a z * v n z) := by
  obtain ⟨A, hA, h⟩ := ha
  obtain ⟨B, hB, k⟩ := hv
  refine ⟨A * B, mul_nonneg hA hB, fun n z hz ↦ ?_⟩
  have hk := k n z hz
  rw [abs_mul, mul_assoc]
  by_cases hw : W z = 0
  · rw [hw, mul_zero] at hk
    rw [hw, mul_zero, mul_zero, le_antisymm hk (abs_nonneg _), mul_zero]
  · exact mul_le_mul (h z hz hw) hk (abs_nonneg _) hA

theorem Majorized.half (hv : Majorized J W v) : Majorized J W (fun n z ↦ v n z / 2) := by
  simp only [div_eq_inv_mul]
  exact hv.mul (coeff_const _ _ _)

theorem Majorized.congr (hv : Majorized J W v) (he : ∀ n, EqOn (w n) (v n) (strip J)) :
    Majorized J W w := by
  obtain ⟨C, hc, h⟩ := hv
  exact ⟨C, hc, fun n z hz ↦ (he n hz).symm ▸ h n z hz⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U T : ℕ → SpaceTime → E}

def SqBound (J : Set ℝ) (W : Scalar) (U : ℕ → SpaceTime → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ z ∈ strip J, ‖U n z‖ ^ 2 ≤ C * W z

omit [InnerProductSpace ℝ E] in
theorem SqBound.square (hu : SqBound J W U) : Majorized J W (fun n z ↦ ‖U n z‖ ^ 2) := by
  obtain ⟨C, hc, h⟩ := hu
  exact ⟨C, hc, fun n z hz ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact h n z hz⟩

omit [InnerProductSpace ℝ E] in
theorem SqBound.add (hu : SqBound J W U) (ht : SqBound J W T) :
    SqBound J W (fun n z ↦ U n z + T n z) := by
  obtain ⟨A, hA, h⟩ := hu
  obtain ⟨B, hB, k⟩ := ht
  refine ⟨2 * (A + B), by positivity, fun n z hz ↦ ?_⟩
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)).trans ?_
  refine add_sq_le.trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h n z hz) (k n z hz)) zero_le_two

theorem SqBound.smul (hu : SqBound J W U) {c : ℕ → Scalar} {A : ℝ}
    (ha : ∀ n, ∀ z ∈ strip J, W z ≠ 0 → |c n z| ≤ A) :
    SqBound J W (fun n z ↦ c n z • U n z) := by
  obtain ⟨B, hB, k⟩ := hu
  refine ⟨A ^ 2 * B, by positivity, fun n z hz ↦ ?_⟩
  have hk := k n z hz
  rw [norm_smul, mul_pow, Real.norm_eq_abs, mul_assoc]
  by_cases hw : W z = 0
  · rw [hw, mul_zero] at hk
    rw [hw, mul_zero, mul_zero, le_antisymm hk (sq_nonneg _), mul_zero]
  · exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha n z hz hw) 2) hk
      (sq_nonneg _) (sq_nonneg _)

theorem SqBound.scale (hu : SqBound J W U) (ha : Coeff J W a) :
    SqBound J W (fun n z ↦ a z • U n z) := by
  obtain ⟨_, _, h⟩ := ha
  exact hu.smul (c := fun _ ↦ a) fun _ ↦ h

theorem SqBound.inner (hu : SqBound J W U) (ht : SqBound J W T) :
    Majorized J W (fun n z ↦ inner ℝ (U n z) (T n z)) := by
  obtain ⟨A, hA, h⟩ := hu
  obtain ⟨B, hB, k⟩ := ht
  refine ⟨(A + B) / 2, by positivity, fun n z hz ↦ ?_⟩
  refine (abs_real_inner_le_norm _ _).trans ?_
  linarith only [h n z hz, k n z hz, sq_nonneg (‖U n z‖ - ‖T n z‖)]

omit [InnerProductSpace ℝ E] in
theorem SqBound.congr (hu : SqBound J W U) (he : ∀ n, EqOn (T n) (U n) (strip J)) :
    SqBound J W T := by
  obtain ⟨C, hc, h⟩ := hu
  exact ⟨C, hc, fun n z hz ↦ (he n hz).symm ▸ h n z hz⟩

end DoubleExp.Conj.Cut
