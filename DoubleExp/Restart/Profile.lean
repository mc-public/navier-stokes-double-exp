module

public import DoubleExp.Calculus.Parabolic
public import DoubleExp.Restart.Product
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Pulling the vorticity equation back to an active node

The estimate on the unscaled field is needed only inside the regular slab. The
derivatives of the time map are computed on the full real line, but those of the
vorticity itself are only taken within the given closed solution interval.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set

/-- The local differential consequence of the classical field equations used in both
applications of reverse time. This is a proof target, not an extra solution hypothesis. -/
def VorticityLaw : Prop :=
  ∀ (a b : ℝ) (u : Velocity) (p : Pressure), a < b →
    ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b)) → ContDiffOn ℝ (⊤ : ℕ∞) p (strip (Icc a b)) →
    SolvesOn u p (Icc a b) →
    ContDiffOn ℝ (⊤ : ℕ∞) (curl u) (strip (Icc a b)) ∧ ∀ z ∈ strip (Icc a b),
      ‖lap (curl u) z - dt (Icc a b) (curl u) z‖ ≤
        ‖u z‖ * gradNorm (curl u) z + ‖curl u z‖ * gradNorm u z

namespace Restart

def physicalTime (t ρ θ : ℝ) : ℝ := -forwardTime t ρ θ

def physicalPoint (P : Stop) (t ρ : ℝ) : SpaceTime → SpaceTime :=
  Parabolic.point (P.x + EuclideanSpace.single 0 4) ρ (physicalTime t ρ)

theorem physicalTime_deriv (t ρ θ : ℝ) : HasDerivAt (physicalTime t ρ) (-(ρ ^ 2)) θ := by
  have h := (((hasDerivAt_id' θ).const_mul (ρ ^ 2)).const_add t).neg
  rw [mul_one] at h
  exact h

theorem physicalTime_maps {P : Stop} {A t ρ : ℝ} {u : Velocity} (hP : P.Valid A u)
    (ht : 0 ≤ t) (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t) :
    MapsTo (physicalTime t ρ) (Icc 0 1) (Icc (-2) 0) := by
  intro θ hθ
  obtain ⟨hl, hu⟩ := (time_domain hρ he).mp hθ
  unfold physicalTime
  exact ⟨by linarith [hP.2.2.1], by linarith⟩

theorem physical_regular {P : Stop} {A t ρ : ℝ} {u : Velocity} {j : ℕ} {z : SpaceTime}
    (ha : 0 < A) (hP : P.Valid A u) (ht : 0 ≤ t) (hρ : 0 < ρ) (he : ρ ^ 2 = P.S - t)
    (hz : z ∈ inputRegion (lower j) (upper (slabWidth A) j) ρ) :
    scaledSize u 1 (physicalPoint P t ρ z) ≤ 1 := by
  have ht' := (time_domain hρ he).mp hz.2
  have hx := (input_domain (ℓ := lower j) (U := upper (slabWidth A) j) (X := z.1 0) hρ).mp hz.1
  have hu : upper (slabWidth A) j ≤ slabWidth A :=
    div_le_self (pow_pos ha _).le (one_le_pow₀ (by norm_num))
  change scaledSize u 1 (scaledPoint P ρ z.1, -forwardTime t ρ z.2) ≤ 1
  apply hP.2.2.2.2 _ ⟨ht.trans ht'.1, ht'.2⟩
  have hcoord : scaledPoint P ρ z.1 0 - P.x 0 = 4 + ρ * z.1 0 := by
    simp [scaledPoint, EuclideanSpace.single]; ring
  rw [hcoord]
  exact ⟨by linarith [hx.1, lower_pos j], by linarith [hx.2]⟩

theorem regular_parts {u : Velocity} {y : SpaceTime} (h : scaledSize u 1 y ≤ 1) :
    ‖u y‖ ≤ 1 ∧ gradNorm u y ≤ 1 ∧ ‖curl u y‖ + gradNorm (curl u) y ≤ 1 := by
  simp only [scaledSize, one_pow, one_mul] at h
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h, norm_nonneg (u y), norm_nonneg (curl u y),
    gradNorm_nonneg u y, gradNorm_nonneg (curl u) y]

private theorem rescale_bound {ρ W G L : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (hW : 0 ≤ W) (hG : 0 ≤ G) (h : L ≤ G + W) : ρ ^ 2 * L ≤ W + ρ * G := by
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg ρ)).trans ?_
  rw [mul_add, add_comm]
  exact add_le_add (mul_le_of_le_one_left hW (hρ2.trans h1))
    (mul_le_mul_of_nonneg_right hρ2 hG)

theorem pull_bounds (x : Space) (t ℓ U : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (w : Velocity) (hs : ContDiffOn ℝ (⊤ : ℕ∞) w (strip (Icc (-2) 0)))
    (hm : MapsTo (physicalTime t ρ) (Icc 0 1) (Icc (-2) 0))
    (hreg : ∀ z ∈ inputRegion ℓ U ρ,
      let y := Parabolic.point x ρ (physicalTime t ρ) z
      ‖lap w y - dt (Icc (-2) 0) w y‖ ≤ gradNorm w y + ‖w y‖ ∧
        ‖w y‖ + gradNorm w y ≤ 1) :
    ProfileBounds (Parabolic.pull x ρ (physicalTime t ρ) w) ℓ U ρ := by
  have htime : ContDiff ℝ (⊤ : ℕ∞) (physicalTime t ρ) := by
    unfold physicalTime forwardTime
    fun_prop
  have hsub : inputRegion ℓ U ρ ⊆ strip (Icc 0 1) := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  refine ⟨(Parabolic.smooth x ρ htime hm hs).mono hsub, ?_, ?_⟩
  · intro z hz
    have hi := uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 0)
    rw [Parabolic.reverse_heat x ρ uniqueDiffOn_Icc_zero_one hi hs hm
      (physicalTime_deriv t ρ z.2) hz.2, norm_smul_of_nonneg (sq_nonneg _),
      Parabolic.gradient x hρ hs (hm hz.2)]
    exact rescale_bound hρ h1 (norm_nonneg _) (gradNorm_nonneg _ _) (hreg z hz).1
  · intro z hz
    rw [Parabolic.gradient x hρ hs (hm hz.2)]
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left (gradNorm_nonneg _ _) h1))
      (hreg z hz).2

theorem profile_bounds (law : VorticityLaw) {P : Stop} {A t ρ : ℝ} {u : Velocity} {p : Pressure}
    (hA : 2 ≤ A) (data : OneScale A u p) (hP : P.Valid A u) (ht : 0 ≤ t)
    (hρ : 0 < ρ) (h1 : ρ ≤ 1) (he : ρ ^ 2 = P.S - t) (j : ℕ) :
    ProfileBounds (vorticityProfile P u t ρ) (lower j) (upper (slabWidth A) j) ρ := by
  have hab : (-2 : ℝ) < 0 := by norm_num
  obtain ⟨hu, hp, hns⟩ := data.1 (-2) 0 hab Subset.rfl
  obtain ⟨hs, hcurl⟩ := law (-2) 0 u p hab hu.1 hp.1 hns
  have hm := physicalTime_maps hP ht hρ he
  refine pull_bounds (P.x + EuclideanSpace.single 0 4) t (lower j) (upper (slabWidth A) j)
    hρ h1 (curl u) hs hm ?_
  intro z hz
  obtain ⟨hu1, hg1, hw⟩ := regular_parts (physical_regular (by linarith : 0 < A) hP ht hρ he hz)
  refine ⟨?_, hw⟩
  exact (hcurl (physicalPoint P t ρ z) ⟨mem_univ _, hm hz.2⟩).trans (add_le_add
    (mul_le_of_le_one_left (gradNorm_nonneg _ _) hu1)
    (mul_le_of_le_one_right (norm_nonneg _) hg1))

theorem normalized_of_law (law : VorticityLaw) : NormalizedControls := by
  intro A u p P hA data hP j t hact
  obtain ⟨hρ, h1, he⟩ := radius_spec hA hP hact
  exact controls_of_profile hρ h1 (profile_bounds law hA data hP hact.2.1 hρ h1 he j)

theorem propagation_of_law (finite : FiniteSlab) (law : VorticityLaw) : Propagation :=
  propagation_of_controls finite (normalized_of_law law)

end Restart
end DoubleExp
