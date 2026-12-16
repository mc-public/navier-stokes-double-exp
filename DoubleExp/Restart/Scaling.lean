module

public import DoubleExp.Restart.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalization in the proof of (5.11)

Use explicit positive ρ in the change-of-variable lemmas. The normalized field is defined
on all space-time without extending the original solution beyond its prescribed cylinder.
Only its values in the mapped slab are used. The squared amplitude is exactly the spatial
Jacobian times the transverse weight; this is not the Navier–Stokes velocity scaling.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open Set Real

def tail (y : Space) : Transverse := !₂[y 1, y 2]

theorem tail_join (z : ℝ) (ξ : Transverse) : tail (join z ξ) = ξ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem join_tail (y : Space) : join (y 0) (tail y) = y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def radius (P : Stop) (t : ℝ) : ℝ := √(P.S - t)
def leftParam (ℓ ρ : ℝ) : ℝ := 2 * ℓ / ρ
def rightParam (U ρ : ℝ) : ℝ := U / (2 * ρ)
def forwardTime (t ρ θ : ℝ) : ℝ := t + ρ ^ 2 * θ

def scaledPoint (P : Stop) (ρ : ℝ) (y : Space) : Space :=
  (P.x + EuclideanSpace.single 0 4) + ρ • y

theorem scaledPoint_join (P : Stop) (ρ X : ℝ) (Ξ : Transverse) :
    scaledPoint P ρ (join X Ξ) = chart P (ρ * X, ρ • Ξ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [scaledPoint, chart, join, EuclideanSpace.single, add_assoc]

def amplitude (ρ : ℝ) (y : Space) : ℝ :=
  √(ρ ^ 3) * √(transverseWeight (ρ • tail y))

def vorticityProfile (P : Stop) (u : Velocity) (t ρ : ℝ) (z : SpaceTime) : Space :=
  curl u (scaledPoint P ρ z.1, -forwardTime t ρ z.2)

def normalized (P : Stop) (u : Velocity) (t ρ : ℝ) (z : SpaceTime) : Space :=
  amplitude ρ z.1 • vorticityProfile P u t ρ z

theorem normalized_sq (P : Stop) (u : Velocity) (t θ X : ℝ) (Ξ : Transverse)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ‖normalized P u t ρ (join X Ξ, θ)‖ ^ 2 =
      ρ ^ 3 * transverseWeight (ρ • Ξ) *
        ‖P.omega u (forwardTime t ρ θ) (ρ * X) (ρ • Ξ)‖ ^ 2 := by
  have hμ : 0 < transverseWeight (ρ • Ξ) := exp_pos _
  simp only [normalized, amplitude, vorticityProfile, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, tail_join, Real.sq_sqrt (pow_pos hρ 3).le, Real.sq_sqrt hμ.le, scaledPoint_join]
  rfl

theorem radius_spec {P : Stop} {A t : ℝ} {u : Velocity} {j : ℕ} (hA : 2 ≤ A)
    (hP : P.Valid A u) (h : Active P u A j t) :
    0 < radius P t ∧ radius P t ≤ 1 ∧ radius P t ^ 2 = P.S - t := by
  have hgap := sub_pos.mpr (h.2.2.1.trans (time_margin hA hP).2.1)
  unfold radius
  refine ⟨Real.sqrt_pos.mpr hgap, ?_, Real.sq_sqrt hgap.le⟩
  exact sqrt_le_iff.mpr ⟨zero_le_one, by simpa using (h.gap hP).2⟩

theorem parameters {A ρ : ℝ} {j : ℕ} (hA : 2 ≤ A) (hj : j ≤ maxSteps A)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    10 ≤ leftParam (lower j) ρ ∧
      100 * leftParam (lower j) ρ ≤ η * rightParam (upper (slabWidth A) j) ρ := by
  have hl : 10 ≤ lower j := by
    unfold lower
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold leftParam rightParam
  constructor
  · exact (le_div_iff₀ hρ).mpr (by linarith)
  · field_simp
    linarith only [slab_room hA hj]

theorem input_domain {ℓ U ρ X : ℝ} (hρ : 0 < ρ) :
    X ∈ Ioo (leftParam ℓ ρ / 2) (2 * rightParam U ρ) ↔ ρ * X ∈ Ioo ℓ U := by
  simp only [mem_Ioo, leftParam, rightParam]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> field_simp at * <;> linarith

theorem output_domain {ℓ U ρ X : ℝ} (hρ : 0 < ρ) :
    X ∈ Ioo (32 * leftParam ℓ ρ) (η * rightParam U ρ / 2) ↔
      ρ * X ∈ Ioo (64 * ℓ) (η * U / 4) := by
  simp only [mem_Ioo, leftParam, rightParam]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> field_simp at * <;> linarith

theorem time_domain {P : Stop} {t θ ρ : ℝ} (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t) :
    θ ∈ Icc 0 1 ↔ forwardTime t ρ θ ∈ Icc t P.S := by
  have hpos := pow_pos hρ 2
  simp only [mem_Icc, forwardTime]
  rw [← mul_le_mul_iff_right₀ hpos (b := 0) (c := θ),
    ← mul_le_mul_iff_right₀ hpos (b := θ) (c := 1)]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

theorem time_output {P : Stop} {t θ ρ : ℝ} (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t) :
    θ ∈ Icc 0 (δ / 4) ↔ forwardTime t ρ θ ∈ window P t := by
  have hpos := pow_pos hρ 2
  simp only [mem_Icc, forwardTime, window]
  rw [← mul_le_mul_iff_right₀ hpos (b := 0) (c := θ),
    ← mul_le_mul_iff_right₀ hpos (b := θ) (c := δ / 4)]
  rw [← he]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

theorem input_rate (U X : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    rightParam U ρ * X = U / (2 * ρ ^ 2) * (ρ * X) := by
  unfold rightParam
  field_simp

theorem output_rate (U X : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    η * rightParam U ρ * X / 16 = η * U / (32 * ρ ^ 2) * (ρ * X) := by
  unfold rightParam
  field_simp
  ring

theorem decay_rate (ℓ U : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    -(leftParam ℓ ρ * (η * rightParam U ρ)) = -(η * ℓ * U) / ρ ^ 2 := by
  unfold leftParam rightParam
  field_simp

end DoubleExp.Restart
