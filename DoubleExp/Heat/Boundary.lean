module

public import DoubleExp.Heat.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sending the physical energy boundary to infinity

Qualitative L² norms suffice for the pressure contribution. The transport
contribution uses only critical norms. The radius at which their sum is ≤ 1
may depend on the solution; the bound itself does not.
-/

public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Real Set Energy Conj Filter
open scoped ENNReal

variable {A M K r R : ℝ} {u a e : Velocity} {p : Pressure}

theorem speed_norm {v : Velocity} (hv : Smooth radii v) (hr : r ∈ radii) :
    eLpNorm (fun x ↦ speed v (x, r)) (3 / 2) volume = sliceNorm v 3 r ^ 2 := by
  have he := eLpNorm_norm_rpow (p := 3 / 2) _
    ((slice_continuous hv hr).aestronglyMeasurable (μ := volume)) (by norm_num : (0 : ℝ) < 2)
  simp only [Real.rpow_ofNat, ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat,
    mul_comm (3 / 2 : ℝ≥0∞) 2, Stopping.twice_half] at he
  exact he

theorem Profile.transport_norm (h : Profile A M u p a e) (hr : r ∈ radii) :
    eLpNorm (fun x ↦ transportEnergy (run u) a (x, r)) (3 / 2) volume ≤
      ENNReal.ofReal (2 * A ^ 2) := by
  have hu : sliceNorm (run u) 3 r ≤ ENNReal.ofReal A := h.critical _ (clock_maps hr)
  refine (eLpNorm_sub_le (f := fun x ↦ speed (run u) (x, r))
    (g := fun x ↦ speed a (x, r)) Elliptic.half_ge_one).trans ?_
  rw [speed_norm h.velocity hr, speed_norm h.regular hr, two_mul,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow h.pos.le]
  exact add_le_add (ENNReal.pow_le_pow_left hu) (ENNReal.pow_le_pow_left (h.three r))

theorem transport_cost {v : Velocity} {f : ScalarField} {P Q : ℝ≥0∞}
    [ENNReal.HolderTriple P Q 1] {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hk : Bounds K)
    (hR : 0 < R) (hr : r ∈ radii) (hv : Smooth radii v) (hf : Smooth radii f)
    (hp : sliceNorm v P r ≤ ENNReal.ofReal X)
    (hq : eLpNorm (fun x ↦ f (x, r)) Q volume ≤ ENNReal.ofReal Y) :
    |total (advect v (test R) * f) r| ≤ K / R * (X * Y) := by
  refine total_product (div_nonneg hk.pos.le hR.le) hx hy (slice_continuous hv hr)
    (slice_continuous hf hr) hp hq (fun x ↦ ?_)
  rw [Pi.mul_apply, abs_mul, Real.norm_eq_abs, ← mul_assoc, mul_comm (K / R)]
  exact mul_le_mul_of_nonneg_right ((advect_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (hk.grad hR _) (norm_nonneg _))) (abs_nonneg _)

theorem Profile.wall_viscous (h : Profile A M u p a e) (hr : r ∈ radii) (hk : Bounds K)
    (hR : 0 < R) : |total (lap (test R) * speed (remainder u a)) r| ≤
      K / R ^ 2 * (2 * M * (2 * M)) := by
  have hm := h.positive
  refine total_product (P := 2) (Q := 2) (div_nonneg hk.pos.le (sq_nonneg _))
    (by positivity : 0 ≤ 2 * M) (by positivity : 0 ≤ 2 * M)
    (slice_continuous h.rest hr) (slice_continuous h.rest hr) (h.rest_two hr) (h.rest_two hr)
    (fun x ↦ ?_)
  rw [Pi.mul_apply, speed, abs_mul, abs_of_nonneg (sq_nonneg ‖remainder u a (x, r)‖), ← pow_two]
  exact mul_le_mul_of_nonneg_right (hk.laplacian hR _) (sq_nonneg _)

theorem Profile.wall_transport (h : Profile A M u p a e) (hr : r ∈ radii) (hk : Bounds K)
    (hR : 0 < R) : |total (advect (run u) (test R) * transportEnergy (run u) a) r| ≤
      K / R * (A * (2 * A ^ 2)) := by
  have : ENNReal.HolderTriple 3 (3 / 2) 1 := holder_three_half
  have hg : Smooth radii (transportEnergy (run u) a) :=
    (smooth_speed h.velocity).sub (smooth_speed h.regular)
  exact transport_cost (P := 3) (Q := 3 / 2) h.pos.le (by positivity) hk hR hr h.velocity hg
    (h.critical _ (clock_maps hr)) (h.transport_norm hr)

theorem Profile.wall_pressure (h : Profile A M u p a e) (hr : r ∈ radii) (hk : Bounds K)
    (hR : 0 < R) : |total (advect (remainder u a) (test R) * run p) r| ≤
      K / R * (2 * M * M) :=
  transport_cost (P := 2) (Q := 2) (mul_pos zero_lt_two h.positive).le h.positive.le hk hR hr
    h.rest h.scalar (h.rest_two hr) (h.pressure _ (clock_maps hr))

theorem Profile.wall_bound (h : Profile A M u p a e) (hr : r ∈ radii) (hk : Bounds K)
    (hR : 1 ≤ R) : total (boundary (test R) (run u) a (remainder u a) (run p)) r ≤
      K * (8 * M ^ 2 + 2 * A ^ 3) / R := by
  have hp := zero_lt_one.trans_le hR
  have ht := test_valid hp radii
  have hg : Smooth radii (transportEnergy (run u) a) :=
    (smooth_speed h.velocity).sub (smooth_speed h.regular)
  have hi := test_mul (ht.lap radii_ok) (smooth_speed h.rest)
  have hj := test_mul (test_advect radii_ok h.velocity ht) hg
  have hl := test_mul (test_advect radii_ok h.rest ht) h.scalar
  rw [boundary, total_add (hi.add hj) (hl.const_smul 2) hr, total_add hi hj hr, total_scale]
  have he := div_le_div_of_nonneg_left hk.pos.le hp (le_self_pow₀ hR (by decide : 2 ≠ 0))
  have h₁ := (le_abs_self _).trans ((h.wall_viscous hr hk hp).trans
    (mul_le_mul_of_nonneg_right he (by nlinarith [sq_nonneg M])))
  have h₂ := (le_abs_self _).trans (h.wall_transport hr hk hp)
  have h₃ := (le_abs_self _).trans (h.wall_pressure hr hk hp)
  refine (add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ zero_le_two)).trans_eq ?_
  ring

theorem Profile.wall_small (h : Profile A M u p a e) : ∀ᶠ R in atTop, 0 < R ∧
    ∀ r ∈ radii, total (boundary (test R) (run u) a (remainder u a) (run p)) r ≤ 1 := by
  obtain ⟨K, hk⟩ := Energy.bounds
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K * (8 * M ^ 2 + 2 * A ^ 3))]
    with R hR hb
  have hp := zero_lt_one.trans_le hR
  exact ⟨hp, fun _ hr ↦ (h.wall_bound hr hk hR).trans ((div_le_iff₀ hp).mpr (by rwa [one_mul]))⟩

end DoubleExp.Heat
