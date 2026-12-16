module

public import DoubleExp.Scale.Theorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vorticity and all four terms of the bad-point test under NS scaling

Spatial differentiation is performed on the specified time slice. The enstrophy
integral acquires exactly one power of r, including on the first time slice.
-/

public section
noncomputable section
namespace DoubleExp.Scale

open Set MeasureTheory Metric Real Conj
open scoped ENNReal

variable {T r s : ℝ} {x : Space} {v : Velocity} {J : Set ℝ} {z : SpaceTime}

theorem scaled_space (x : Space) (k : ℝ) (hv : Smooth J v) (i : Fin 3)
    (hz : clock T r z.2 ∈ J) :
    dx i (scaled x T r k v) z = (k * r) • dx i v (image x T r z) := by
  have hm : MapsTo (clock T r) {z.2} J := mapsTo_singleton.mpr hz
  have hp := Parabolic.smooth x r (clock_smooth T r) hm hv
  rw [scaled, space_const k hp (show z ∈ strip {z.2} from ⟨mem_univ _, rfl⟩),
    Parabolic.space i x r hv hz, mul_smul]
  rfl

theorem scaled_grad (x : Space) {k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hv : Smooth J v)
    (hz : clock T r z.2 ∈ J) :
    gradNorm (scaled x T r k v) z = k * r * gradNorm v (image x T r z) := by
  have he : gradientColumns (scaled x T r k v) z =
      (k * r) • gradientColumns v (image x T r z) :=
    PiLp.ext fun i ↦ scaled_space x k hv i hz
  rw [← gradientColumns_norm, ← gradientColumns_norm, he,
    norm_smul_of_nonneg (mul_nonneg hk hr.le)]

theorem velocity_curl (x : Space) (hv : Smooth J v) (hz : clock T r z.2 ∈ J) :
    curl (velocity x T r v) z = scaled x T r (r ^ 2) (curl v) z := by
  have hd (i : Fin 3) := scaled_space x r hv i hz
  change curl (scaled x T r r v) z = r ^ 2 • curl v (image x T r z)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [curl, hd] <;> ring

theorem velocity_curl_dx (x : Space) (h : IntervalOK J) (hv : Smooth J v)
    (hz : clock T r z.2 ∈ J) (i : Fin 3) :
    dx i (curl (velocity x T r v)) z = r ^ 3 • dx i (curl v) (image x T r z) := by
  have he : EqOn (curl (velocity x T r v)) (scaled x T r (r ^ 2) (curl v)) (strip {z.2}) := by
    intro y hy
    have hh : y.2 = z.2 := hy.2
    exact velocity_curl x hv (by rwa [hh])
  rw [dx_congr isOpen_univ he i (show z ∈ strip {z.2} from ⟨mem_univ _, rfl⟩),
    scaled_space x _ (smooth_curl h.unique hv) i hz, ← pow_succ]

theorem size_mul (x : Space) (a : ℝ) (hr : 0 < r) (h : IntervalOK J) (hv : Smooth J v)
    (hz : clock T r z.2 ∈ J) :
    scaledSize (velocity x T r v) a z = scaledSize v (a * r) (image x T r z) := by
  have he : gradientColumns (curl (velocity x T r v)) z =
      r ^ 3 • gradientColumns (curl v) (image x T r z) :=
    PiLp.ext fun i ↦ velocity_curl_dx x h hv hz i
  have h₁ : ‖velocity x T r v z‖ = r * ‖v (image x T r z)‖ := norm_smul_of_nonneg hr.le _
  have h₂ : ‖curl (velocity x T r v) z‖ = r ^ 2 * ‖curl v (image x T r z)‖ := by
    rw [velocity_curl x hv hz]
    exact norm_smul_of_nonneg (sq_nonneg _) _
  have h₃ : gradNorm (velocity x T r v) z = r ^ 2 * gradNorm v (image x T r z) := by
    rw [velocity, scaled_grad x hr hr.le hv hz, pow_two]
  have h₄ : gradNorm (curl (velocity x T r v)) z = r ^ 3 * gradNorm (curl v) (image x T r z) := by
    rw [← gradientColumns_norm, ← gradientColumns_norm, he, norm_smul_of_nonneg (pow_pos hr 3).le]
  rw [scaledSize, scaledSize, h₁, h₂, h₃, h₄]
  ring

theorem size_eq (x : Space) (hr : 0 < r) (h : IntervalOK J) (hv : Smooth J v)
    (hz : clock T r z.2 ∈ J) :
    scaledSize (velocity x T r v) 1 z = scaledSize v r (image x T r z) := by
  simpa only [one_mul] using size_mul (z := z) x 1 hr h hv hz

theorem ball_preimage (x : Space) (R : ℝ) (hr : 0 < r) :
    place x r ⁻¹' ball x (R * r) = ball (0 : Space) R := by
  ext y
  rw [mem_preimage, mem_ball, place, dist_eq_norm, add_sub_cancel_left,
    norm_smul_of_nonneg hr.le, mul_comm R, mul_lt_mul_iff_right₀ hr, mem_ball_zero_iff]

theorem enstrophy_eq (x : Space) (R : ℝ) (hr : 0 < r) (hv : Smooth J v)
    (hs : clock T r s ∈ J) :
    enstrophy (velocity x T r v) (ball 0 R) s =
      ENNReal.ofReal r * enstrophy v (ball x (R * r)) (clock T r s) := by
  rw [enstrophy, enstrophy, affine_integral x hr (ball x (R * r)), ball_preimage x R hr,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [velocity_curl (z := (y, s)) x hv hs, scaled_apply, norm_smul_of_nonneg (sq_nonneg _),
    mul_pow, ← ENNReal.ofReal_mul (by positivity : 0 ≤ r * r ^ 3),
    show (r ^ 2) ^ 2 = r * r ^ 3 by ring]

end DoubleExp.Scale
