module

public import DoubleExp.Heat.Perturb
public import DoubleExp.Energy.Balance
import Mathlib.Tactic.Ring

/-! # Local energy of the difference from the Gaussian comparison

Both the pressure and the pure transport contribution are moved to the boundary.
Half the dissipation is grouped with the remaining nonlinear term for absorption.
The cutoff error of the approximate heat equation is not multiplied by 2r.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Set MeasureTheory Conj Energy

def boundary (φ : ScalarField) (U a v : Velocity) (q : Pressure) :=
  lap φ * speed v + advect U φ * transportEnergy U a + (2 : ℝ) • (advect v φ * q)

def bulk (φ : ScalarField) (U a v : Velocity) :=
  (2 : ℝ) • (φ * transfer U a v) - loss φ v

def rate (φ : ScalarField) (u a e : Velocity) (p : Pressure) (r : ℝ) :=
  let U := run u
  let v := remainder u a
  2 * r * (total (boundary φ U a v (run p)) r + total (bulk φ U a v) r - total (loss φ v) r) -
    2 * total (φ * pairingError v e) r

variable {A M r : ℝ} {u a e U v : Velocity} {p : Pressure} {φ : ScalarField}

theorem total_scale (c : ℝ) (F : ScalarField) (r : ℝ) : total (c • F) r = c * total F r :=
  integral_const_mul _ (fun x : Space ↦ F (x, r))

theorem Profile.test_error (h : Profile A M u p a e) (ht : Test radii φ) :
    Test radii (φ * pairingError (remainder u a) e) := by
  apply test_mul ht
  exact ContDiffOn.sum (f := fun i ↦ component (remainder u a) i * component e i) fun i _ ↦
    (smooth_component i h.rest).mul (smooth_component i h.error)

theorem Profile.test_transfer (h : Profile A M u p a e) (ht : Test radii φ) :
    Test radii (φ * transfer (run u) a (remainder u a)) := by
  apply test_mul ht
  exact ContDiffOn.sum (f := fun i ↦ component a i * advect (run u) (component (remainder u a) i))
    fun i _ ↦ (smooth_component i h.regular).mul
      (smooth_advect radii_ok.unique h.velocity (smooth_component i h.rest))

theorem Profile.test_bulk (h : Profile A M u p a e) (ht : Test radii φ) :
    Test radii (bulk φ (run u) a (remainder u a)) :=
  ((h.test_transfer ht).const_smul 2).sub (test_loss radii_ok ht h.rest)

theorem Profile.test_boundary (h : Profile A M u p a e) (ht : Test radii φ) :
    Test radii (boundary φ (run u) a (remainder u a) (run p)) := by
  have hg : Smooth radii (transportEnergy (run u) a) :=
    (smooth_speed h.velocity).sub (smooth_speed h.regular)
  exact ((test_mul (ht.lap radii_ok) (smooth_speed h.rest)).add
    (test_mul (test_advect radii_ok h.velocity ht) hg)).add
      ((test_mul (test_advect radii_ok h.rest ht) h.scalar).const_smul 2)

def interior (φ : ScalarField) (U a v : Velocity) (q : Pressure) :=
  φ * lap (speed v) - φ * advect U (transportEnergy U a) - (2 : ℝ) • (φ * advect v q)

theorem Profile.parts (h : Profile A M u p a e) (ht : Test radii φ) (hr : r ∈ radii) :
    let U := run u
    let v := remainder u a
    Test radii (interior φ U a v (run p)) ∧
    total (interior φ U a v (run p)) r = total (boundary φ U a v (run p)) r := by
  have hg : Smooth radii (transportEnergy (run u) a) :=
    (smooth_speed h.velocity).sub (smooth_speed h.regular)
  have hv := smooth_speed h.rest
  have h₁ := test_mul ht (radii_ok.laplacian hv)
  have h₂ := test_mul ht (smooth_advect radii_ok.unique h.velocity hg)
  have h₃ := (test_mul ht (smooth_advect radii_ok.unique h.rest h.scalar)).const_smul 2
  have h₄ := test_mul (ht.lap radii_ok) hv
  have h₅ := test_mul (test_advect radii_ok h.velocity ht) hg
  have h₆ := (test_mul (test_advect radii_ok h.rest ht) h.scalar).const_smul 2
  refine ⟨(h₁.sub h₂).sub h₃, ?_⟩
  dsimp only [interior, boundary]
  rw [total_sub (h₁.sub h₂) h₃ hr, total_sub h₁ h₂ hr, total_add (h₄.add h₅) h₆ hr,
    total_add h₄ h₅ hr, total_scale, total_scale, lap_parts radii_ok ht hv hr,
    transport_parts radii_ok ht h.velocity hg (run_div h.toData) hr,
    transport_parts radii_ok ht h.rest h.scalar h.rest_div hr]
  ring

theorem Profile.energy_derivative (h : Profile A M u p a e) {ψ : Space → ℝ}
    (ht : Test radii (Cut.static ψ)) (hr : r ∈ radii) :
    HasDerivWithinAt (total (stored (Cut.static ψ) (remainder u a)))
      (rate (Cut.static ψ) u a e p r) radii r := by
  let φ := Cut.static ψ
  let U := run u
  let v := remainder u a
  have he (x : Space) : dt radii (stored φ v) (x, r) =
      ((2 * r) • (interior φ U a v (run p) + bulk φ U a v - loss φ v) -
        (2 : ℝ) • (φ * pairingError v e)) (x, r) := by
    have hx : (x, r) ∈ strip radii := ⟨mem_univ _, hr⟩
    have hd : dt radii (stored φ v) (x, r) = φ (x, r) * dt radii (speed v) (x, r) :=
      ((has_dt radii_ok.unique (smooth_speed h.rest) hx).const_smul (ψ x)).derivWithin
        (radii_ok.unique _ hr)
    have hh := h.pointwise hx
    dsimp only at hh
    rw [hd]
    simp only [interior, bulk, loss, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, U, v]
    linarith only [congrArg (fun t ↦ φ (x, r) * t) hh]
  obtain ⟨hi, hi'⟩ := h.parts ht hr
  have hb := h.test_bulk ht
  have hl := test_loss radii_ok ht h.rest
  have hf : total (dt radii (stored φ v)) r = rate φ u a e p r := by
    let G := interior φ U a v (run p) + bulk φ U a v - loss φ v
    have hG : Test radii G := (hi.add hb).sub hl
    have h₀ : total (dt radii (stored φ v)) r =
        total ((2 * r) • G - (2 : ℝ) • (φ * pairingError v e)) r :=
      integral_congr_ae (ae_of_all _ he)
    rw [h₀, total_sub (hG.const_smul _) ((h.test_error ht).const_smul _) hr,
      total_scale, total_scale]
    unfold G U v φ
    rw [total_sub (hi.add hb) hl hr, total_add hi hb hr, hi']
    rfl
  rw [show rate (Cut.static ψ) u a e p r = _ from hf.symm]
  exact integral_time_derivative radii_ok (test_stored ht h.rest) hr

end DoubleExp.Heat
