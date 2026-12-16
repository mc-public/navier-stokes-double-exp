module

public import DoubleExp.Setting
public import PoolProbe.Closure
public import PoolProbe.Young
public import PoolProbe.HeatKernel
public import PoolProbe.VelocityCutoff
public import PoolProbe.VelocityPieces
public import PoolProbe.HeatEnvelope
public import PoolProbe.HeatOffDiagonal
public import PoolProbe.VelocityDecay
public import PoolProbe.CenterVelocity
public import PoolProbe.OmegaBound
public import PoolProbe.Regularity
public import LeanPool.CaffarelliKohnNirenberg.Leray.Support.CarlemanCoreConjugation
public import LeanPool.EscauriazaSereginSverak.Linear.BUShortPolynomialGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compatibility tests for the pinned Lean Pool snapshot

Keep the upstream dependency out of the statement layer. This checks the spatial measure
and norm only: `ParabolicPoint` is not the product normed space in `DoubleExp`.
-/

public section
noncomputable section
namespace DoubleExp.Pool

open CKN.Foundation.Parabolic MeasureTheory Real

/-- Match the explicit Euclidean length, not the norm instance on the function type. -/
theorem norm_eq (x : Space) : vec3EuclideanNorm x.ofLp = ‖x‖ := by
  unfold vec3EuclideanNorm
  rw [← EuclideanSpace.real_norm_sq_eq x, Real.sqrt_sq (norm_nonneg x)]

/-- No multiplicative Jacobian is required when transporting a spatial slice. -/
theorem volume_eq : MeasurePreserving (fun x : Space ↦ (x.ofLp : Vec3)) volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

/-- Upper endpoint estimate in the proof of Proposition 4.3 (positive longitudinal axis).
The upstream polynomial-Gaussian bound absorbs the derivative of the spatial cutoff. -/
theorem upper_endpoint {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) :
    (1 + x ^ 2) * exp (κ * x ^ 2) ≤
      8 * (1 + 4 / κ ^ 2) * exp (2 * κ * x ^ 2) := by
  have hp : 1 + x ^ 2 ≤ (1 + x) ^ 4 := calc
    _ ≤ (1 + x) ^ 2 := by linarith
    _ ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  have h := hp.trans (ESS.bu_short_fourth_power_le_exp_sq κ x hκ)
  calc
    _ ≤ 8 * (1 + 4 / κ ^ 2) * exp (κ * x ^ 2) * exp (κ * x ^ 2) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

end DoubleExp.Pool
