module

public import DoubleExp.Lower.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Seed contribution to the radial Gaussian bulk integral

Only space is changed back to physical variables. The same length-one interval [1,2]
is used in the scaled time variable. All comparisons are between nonnegative integrals.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open MeasureTheory Set Metric Real
open scoped ENNReal

def translate (P : Stop) (A : ℝ) (X : Space) := P.target A + ρ A • X
def seedCost (A : ℝ) := exp (-q A) * (1 / A ^ 120)

variable {A c C t s h : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch} {X : Space}

theorem translate_continuous (P : Stop) (A : ℝ) : Continuous (translate P A) := by
  unfold translate
  fun_prop

theorem profile_at (u : Velocity) (P : Stop) (A t s : ℝ) (X : Space) :
    profile u P A t (X, s) = curl u (translate P A X, clock A t s) := rfl

theorem translate_dist (P : Stop) (hA : 2 ≤ A) (X : Space) :
    dist (translate P A X) (P.target A) = ρ A * ‖X‖ := by
  rw [dist_eq_norm, translate, add_sub_cancel_left, norm_smul_of_nonneg (ρ_pos hA).le]

theorem change_space (P : Stop) (hA : 2 ≤ A) (D : Set Space) (f : Space → ℝ≥0∞) :
    (∫⁻ x in D, f x) = ENNReal.ofReal (ρ A ^ 3) *
      ∫⁻ X in (translate P A) ⁻¹' D, f (translate P A X) := by
  have ht := (measurePreserving_add_left volume (P.target A)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft (P.target A)).measurableEmbedding f D
  rw [← ht, Restart.dilate_integral volume (ρ_pos hA),
    show Module.finrank ℝ Space = 3 by simp [Space]]
  rfl

theorem preimage_seed (hA : 2 ≤ A) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2))
    (hx : X ∈ translate P A ⁻¹' seed P A h) : ‖X‖ < 2 * √(q A) := by
  have hd := mem_ball.mp (seed_inside hA hh P hx)
  rw [translate_dist P hA] at hd
  apply (mul_lt_mul_iff_right₀ (ρ_pos hA)).mp
  rw [mul_left_comm, ρ_q hA]
  exact hd

theorem seed_sub (hA : 2 ≤ A) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2)) (P : Stop) :
    translate P A ⁻¹' seed P A h ⊆ Geometry.radial.region (radius A / 2) := by
  intro X hx
  change ‖X‖ < K * √(q A) / 2
  unfold K
  linarith only [preimage_seed hA hh hx, sqrt_nonneg (q A)]

theorem seed_weight (hA : 2 ≤ A) (hs : s ∈ Icc (1 : ℝ) 2) (hx : ‖X‖ < 2 * √(q A)) :
    exp (-q A) ≤ Geometry.radial.gauss s X := by
  have hq := q_pos hA
  have he := pow_le_pow_left₀ (norm_nonneg X) hx.le 2
  rw [mul_pow, sq_sqrt hq.le] at he
  change exp (-q A) ≤ exp (-(‖X‖ ^ 2) / (4 * s))
  have ht : 0 < s := by linarith [hs.1]
  rw [exp_le_exp, le_div_iff₀ (by positivity)]
  linarith only [he, mul_le_mul_of_nonneg_left hs.1 hq.le]

theorem seed_cost_le (hA : 2 ≤ A) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2))
    (hs : P.Seeded A u) : ENNReal.ofReal (seedCost A) ≤
      ENNReal.ofReal (exp (-q A)) * enstrophy u (seed P A h) (-P.s - h) := by
  obtain ⟨hp, hu⟩ := root_mem hA hh
  have ha : 0 < A := by linarith
  have hd : 1 / A ^ 120 ≤ 1 / (A ^ 120 * √h) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_of_le_one_right (by positivity) hu)
  rw [seedCost, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal hd).trans (hs h hh).le) _

theorem Frame.seed_slice (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hs : s ∈ Icc (1 : ℝ) 2) (hseed : P.Seeded A u) :
    ENNReal.ofReal (seedCost A) ≤ ENNReal.ofReal (ρ A ^ 3) *
      ∫⁻ X in Geometry.radial.region (radius A / 2),
        ENNReal.ofReal (Geometry.radial.gauss s X * energy (profile u P A t) (X, s)) := by
  have hA := hf.large.two
  have hh := hf.offset_mem ht (Gauss.window_subset hs)
  refine (seed_cost_le hA hh hseed).trans ?_
  rw [enstrophy, show -P.s - offset P A t s = clock A t s by unfold offset; ring,
    change_space P hA, mul_left_comm]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (seed_sub hA hh P))
  apply setLIntegral_mono' (measurableSet_ball.preimage (translate_continuous P A).measurable)
  intro X hx
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hg := seed_weight hA hs (preimage_seed hA hh hx)
  rw [energy, profile_at]
  exact mul_le_mul hg (le_add_of_nonneg_right (gradSq_nonneg _ _))
    (sq_nonneg _) (show 0 ≤ Geometry.radial.gauss s X from (exp_pos _).le)

theorem Frame.seed_bulk (hf : Frame A c C u p P I) (ht : t ∈ I.latter) (hseed : P.Seeded A u) :
    ENNReal.ofReal (seedCost A) ≤ ENNReal.ofReal (ρ A ^ 3) *
      gaussianBulk .radial (radius A) (profile u P A t) := by
  rw [gaussianBulk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : (∫⁻ _s in Icc (1 : ℝ) 2, ENNReal.ofReal (seedCost A)) =
      ENNReal.ofReal (seedCost A) := by
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  exact he.ge.trans (setLIntegral_mono' measurableSet_Icc fun _ hs ↦ hf.seed_slice ht hs hseed)

end DoubleExp.Lower
