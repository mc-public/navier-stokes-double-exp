module

public import DoubleExp.Lower.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial Gaussian input at every terminal time of the same half-epoch -/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open Real Set

def amplitude (A C : ℝ) := 2 * C * A ^ 15
def point (P : Stop) (A t : ℝ) := Parabolic.point (P.target A) (ρ A) (clock A t)
def profile (u : Velocity) (P : Stop) (A t : ℝ) :=
  Parabolic.pull (P.target A) (ρ A) (clock A t) (curl u)

variable {A c C t : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch} {z : SpaceTime}

theorem ρ_power (hA : 2 ≤ A) : ρ A = A ^ (-(17 / 2) : ℝ) := by
  have hp : 0 < A := by linarith
  rw [ρ, τ, one_div, sqrt_inv, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hp.le, rpow_neg hp.le]
  norm_num

theorem Large.velocity_factor (ha : Large A c C) :
    ρ A * (C * A ^ (15 / 2 : ℝ)) ≤ 1 / 1000 := by
  have hp := ha.pos
  rw [ρ_power ha.two, mul_left_comm, ← rpow_add hp, show -(17 / 2 : ℝ) + 15 / 2 = -1 by norm_num,
    rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hp (by norm_num)]
  linarith only [ha.small]

theorem Large.gradient_factor (ha : Large A c C) :
    ρ A ^ 2 * (C * A ^ 15) ≤ 1 / 1000 := by
  have hp := ha.pos
  have he : 1000 * C ≤ A ^ 2 := ha.small.trans (le_self_pow₀ (by linarith [ha.two]) (by decide))
  rw [ρ_sq ha.two, τ]
  field_simp
  linarith only [he]

theorem Large.vorticity_factor (ha : Large A c C) :
    ρ A * (C * A ^ (45 / 2 : ℝ)) ≤ C * A ^ 15 := by
  have hp := ha.pos
  rw [ρ_power ha.two, mul_left_comm, ← rpow_add hp, show -(17 / 2 : ℝ) + 45 / 2 = 14 by norm_num,
    rpow_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [ha.two]) (by decide)) ha.high.le

theorem clock_deriv (hA : 2 ≤ A) (t s : ℝ) : HasDerivAt (clock A t) (-(ρ A ^ 2)) s := by
  have hd := ((hasDerivAt_id' s).const_mul (τ A)).const_sub t
  rw [ρ_sq hA, ← mul_one (τ A)]
  exact hd

theorem Frame.clock_maps (hf : Frame A c C u p P I) (ht : t ∈ I.latter) :
    MapsTo (clock A t) Gauss.times (Icc (-2) 0) := fun _ hs ↦ hf.inside (hf.window ht hs)

theorem Frame.vorticity (hf : Frame A c C u p P I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (curl u) (strip (Icc (-2) 0)) ∧
    ∀ y ∈ strip (Icc (-2) 0), ‖lap (curl u) y - dt (Icc (-2) 0) (curl u) y‖ ≤
      ‖u y‖ * gradNorm (curl u) y + ‖curl u y‖ * gradNorm u y := by
  have hab : (-2 : ℝ) < 0 := by norm_num
  obtain ⟨hu, hp, hns⟩ := hf.data.1 (-2) 0 hab Subset.rfl
  exact vorticity_law _ _ _ _ hab hu.1 hp.1 hns

theorem Frame.profile_grad (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hz : z.2 ∈ Gauss.times) :
    gradNorm (profile u P A t) z = ρ A * gradNorm (curl u) (point P A t z) :=
  Parabolic.gradient (τ := clock A t) (P.target A) (ρ_pos hf.large.two)
    hf.vorticity.1 (hf.clock_maps ht hz)

theorem Frame.profile_heat (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hz : z.2 ∈ Gauss.times) :
    ‖backwardHeat Gauss.times (profile u P A t) z‖ ≤
      1 / 1000 * (‖profile u P A t z‖ + gradNorm (profile u P A t) z) := by
  let y := point P A t z
  have hm : y ∈ strip I.times := ⟨mem_univ _, hf.window ht hz⟩
  have hρ := ρ_pos hf.large.two
  obtain ⟨h₁, h₂, _⟩ := hf.epoch.2.2.2 y hm
  have hu := (mul_le_mul_of_nonneg_left h₁ hρ.le).trans hf.large.velocity_factor
  have hg : ρ A ^ 2 * gradNorm u y ≤ 1 / 1000 := by
    have he := (le_add_of_nonneg_right (norm_nonneg (curl u y))).trans h₂
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans hf.large.gradient_factor
  have hv := hf.vorticity.2 y ⟨mem_univ _, hf.inside hm.2⟩
  have he := Parabolic.reverse_heat (P.target A) (ρ A) Gauss.time_ok.unique
    (uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 0)) hf.vorticity.1 (hf.clock_maps ht)
    (clock_deriv hf.large.two t z.2) (z := z) hz
  rw [hf.profile_grad ht hz, profile, he, norm_smul_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg (ρ A))).trans ?_
  change _ ≤ 1 / 1000 * (‖curl u y‖ + ρ A * gradNorm (curl u) y)
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hρ.le (gradNorm_nonneg (curl u) y)),
    mul_le_mul_of_nonneg_right hg (norm_nonneg (curl u y))]

theorem Frame.profile_energy (hf : Frame A c C u p P I) (ht : t ∈ I.latter)
    (hz : z.2 ∈ Gauss.times) : energy (profile u P A t) z ≤ amplitude A C ^ 2 := by
  let y := point P A t z
  have hm : y ∈ strip I.times := ⟨mem_univ _, hf.window ht hz⟩
  obtain ⟨_, h₁, h₂⟩ := hf.epoch.2.2.2 y hm
  have hv := (le_add_of_nonneg_left (gradNorm_nonneg u y)).trans h₁
  have hg := (mul_le_mul_of_nonneg_left h₂ (ρ_pos hf.large.two).le).trans
    hf.large.vorticity_factor
  refine (energy_le_square _ _).trans (pow_le_pow_left₀
    (add_nonneg (norm_nonneg _) (gradNorm_nonneg _ _)) ?_ 2)
  rw [hf.profile_grad ht hz, amplitude]
  change ‖curl u y‖ + ρ A * gradNorm (curl u) y ≤ _
  linarith only [hv, hg]

theorem Frame.gaussian_input (hf : Frame A c C u p P I) (ht : t ∈ I.latter) :
    GaussianInput .radial (radius A) (amplitude A C) (profile u P A t) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (clock A t) := by unfold clock; fun_prop
  have hs := Parabolic.smooth (P.target A) (ρ A) hc (hf.clock_maps ht) hf.vorticity.1
  exact ⟨hs.mono (fun _ hz ↦ ⟨mem_univ _, hz.2⟩), fun _ hz ↦ hf.profile_heat ht hz.2,
    fun s hs x _ ↦ hf.profile_energy (z := (x, s)) ht hs⟩

end DoubleExp.Lower
