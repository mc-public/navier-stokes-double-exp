module

public import DoubleExp.Restart.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact slice transfer across the finite-slab scaling

The zero trace uses half the incoming exponential rate. On output the kinetic part of
the rescaled energy is enough. The positivity argument discards the gradient only after
the absolute constant, domain, and all changes of variables have been fixed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Restart

open MeasureTheory Set Real
open scoped ENNReal

def kinetic (v : Velocity) (θ lo hi : ℝ) (phase : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in slab lo hi, ENNReal.ofReal (exp (phase (y 0)) * ‖v (y, θ)‖ ^ 2)

theorem kinetic_scaled (P : Stop) (u : Velocity) (t θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {lo hi l r rate : ℝ} {phase : ℝ → ℝ} (hp : Continuous phase)
    (hd : ∀ X, X ∈ Ioo lo hi ↔ ρ * X ∈ Ioo l r)
    (he : ∀ X, phase X = rate * (ρ * X))
    (hv : ContinuousOn (fun y ↦ normalized P u t ρ (y, θ)) (slab lo hi)) :
    kinetic (normalized P u t ρ) θ lo hi phase =
      weightedSlice P u (forwardTime t ρ θ) l r rate := by
  have hp' : Continuous (fun y : Space ↦ exp (phase (y 0))) :=
    continuous_exp.comp (hp.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous)
  have hm : AEMeasurable (fun y : Space ↦ ENNReal.ofReal
      (exp (phase (y 0)) * ‖normalized P u t ρ (y, θ)‖ ^ 2)) (volume.restrict (slab lo hi)) :=
    ((hp'.continuousOn.mul (hv.norm.pow 2)).aemeasurable
      (μ := volume) (slab_measurable lo hi)).ennreal_ofReal
  have hs : (fun x : ℝ ↦ ρ * x) ⁻¹' Ioo l r = Ioo lo hi := Set.ext fun X ↦ (hd X).symm
  unfold kinetic weightedSlice
  rw [slab_split hm, dilate_slices hρ (Ioo l r), hs]
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro Ξ
  change ENNReal.ofReal (exp (phase X) * ‖normalized P u t ρ (join X Ξ, θ)‖ ^ 2) = _
  rw [he, normalized_sq P u t θ X Ξ hρ, ← ENNReal.ofReal_mul (pow_pos hρ 3).le]
  congr 1
  ring

theorem weightedSlice_mono (P : Stop) (u : Velocity) (s : ℝ) {l r b c : ℝ}
    (hl : 0 ≤ l) (hbc : b ≤ c) : weightedSlice P u s l r b ≤ weightedSlice P u s l r c := by
  apply setLIntegral_mono' measurableSet_Ioo
  intro z hz
  apply lintegral_mono
  intro ξ
  have hw := exp_monotone (mul_le_mul_of_nonneg_right hbc (hl.trans hz.1.le))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (exp_pos _).le) (sq_nonneg _))

/-- The continuity needed by Tonelli comes from the open spatial domain at the very
same time. There is no assertion of a continuous extension through the lateral faces. -/
theorem slice_continuous {v : Velocity} {a B θ lo hi : ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (slab (a / 2) (2 * B) ×ˢ Icc 0 1))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hs : slab lo hi ⊆ slab (a / 2) (2 * B)) :
    ContinuousOn (fun y ↦ v (y, θ)) (slab lo hi) := by
  exact hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hy ↦ ⟨hs hy, hθ⟩)

theorem input_trace (P : Stop) (u : Velocity) (t : ℝ) {ℓ U ρ : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) (hU : 0 ≤ U)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (normalized P u t ρ)
      (slab (leftParam ℓ ρ / 2) (2 * rightParam U ρ) ×ˢ Icc 0 1)) :
    kinetic (normalized P u t ρ) 0 (leftParam ℓ ρ / 2) (2 * rightParam U ρ)
      (fun X ↦ rightParam U ρ * X) ≤ weightedSlice P u t ℓ U (U / ρ ^ 2) := by
  have hcont := slice_continuous hv (left_mem_Icc.mpr zero_le_one) Subset.rfl
  rw [kinetic_scaled P u t 0 hρ (phase := fun X ↦ rightParam U ρ * X) (by fun_prop)
    (fun _ ↦ input_domain hρ) (fun X ↦ input_rate U X hρ) hcont]
  rw [forwardTime, mul_zero, add_zero]
  exact weightedSlice_mono P u t hℓ
    (div_le_div_of_nonneg_left hU (pow_pos hρ _) (by linarith [sq_nonneg ρ]))

theorem output_subset {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    slab (32 * a) (η * B / 2) ⊆ slab (a / 2) (2 * B) := by
  intro y hy
  obtain ⟨hl, hu⟩ := hy
  unfold η at hu
  exact ⟨by linarith only [ha, hl], by linarith only [hB, hu]⟩

theorem output_slice {P : Stop} {u : Velocity} {A t ρ θ : ℝ} {j : ℕ}
    (hA : 0 < A) (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t) (hθ : θ ∈ Icc 0 (δ / 4))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (normalized P u t ρ)
      (slab (leftParam (lower j) ρ / 2) (2 * rightParam (upper (slabWidth A) j) ρ) ×ˢ Icc 0 1)) :
    output P u A j t (forwardTime t ρ θ) =
      kinetic (normalized P u t ρ) θ (32 * leftParam (lower j) ρ)
        (η * rightParam (upper (slabWidth A) j) ρ / 2)
        (fun X ↦ η * rightParam (upper (slabWidth A) j) ρ * X / 16) := by
  let U := upper (slabWidth A) j
  have ha : 0 ≤ leftParam (lower j) ρ := by unfold leftParam; have := lower_pos j; positivity
  have hU : 0 < U := upper_pos (pow_pos hA _) _
  have hB : 0 ≤ rightParam U ρ := by unfold rightParam; positivity
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans (by norm_num [δ])⟩
  have hcont := slice_continuous hv hθ' (output_subset ha hB)
  unfold output
  rw [← he]
  exact (kinetic_scaled P u t θ hρ (by fun_prop) (fun _ ↦ output_domain hρ)
    (fun X ↦ output_rate U X hρ) hcont).symm

theorem kinetic_le_energy (v : Velocity) (θ a b : ℝ) :
    kinetic v θ (32 * a) (b / 2) (fun X ↦ b * X / 16) ≤
    ∫⁻ y in slab (32 * a) (b / 2), ENNReal.ofReal (exp (b * y 0 / 16) * energy v (y, θ)) := by
  apply lintegral_mono
  intro y
  have hgrad : 0 ≤ gradSq v (y, θ) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hgrad) (exp_pos _).le)

/-- Returning to physical variables in (4.2) gives (5.11) with unchanged constant. -/
theorem transfer_output {P : Stop} {u : Velocity} {A C t ρ : ℝ} {j : ℕ}
    (hA : 0 < A) (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (normalized P u t ρ)
      (slab (leftParam (lower j) ρ / 2) (2 * rightParam (upper (slabWidth A) j) ρ) ×ˢ Icc 0 1))
    (hout : SlabOutput C (leftParam (lower j) ρ) (η * rightParam (upper (slabWidth A) j) ρ)
      (normalized P u t ρ)) : StepEstimate P u A C j t := by
  let a := leftParam (lower j) ρ
  let b := η * rightParam (upper (slabWidth A) j) ρ
  have hkin : (∫⁻ θ in Icc 0 (δ / 4), output P u A j t (forwardTime t ρ θ)) ≤
      ENNReal.ofReal (C * exp (-(a * b))) := by
    refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) hout
    intro θ hθ
    exact (output_slice hA hρ he hθ hv).le.trans (kinetic_le_energy _ _ a b)
  unfold StepEstimate
  rw [window_integral hρ he]
  refine (mul_le_mul_of_nonneg_left hkin zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (pow_pos hρ 2).le]
  apply ENNReal.ofReal_le_ofReal
  unfold a b stepCost
  rw [decay_rate _ _ hρ, he, mul_left_comm (P.S - t), mul_assoc C]

end DoubleExp.Restart
