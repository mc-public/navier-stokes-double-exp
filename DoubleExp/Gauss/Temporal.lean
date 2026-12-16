module

public import DoubleExp.Gauss.Spatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time derivatives, endpoints and the reduced potential of the decaying weight -/

public section
noncomputable section
namespace DoubleExp.Gauss

open Set Real

variable {σ s : ℝ} {p : SpaceTime}

theorem z_deriv (σ s : ℝ) : HasDerivAt (z σ) 1 s := (hasDerivAt_id' s).add_const σ

theorem scalar_deriv (m : Geometry) (r : ℝ) (hσ : 0 < σ) (hs : s ∈ times) :
    HasDerivAt (scalar m r σ) (potential r σ s + -(dim m) / (2 * z σ s)) s := by
  have hd := z_deriv σ s
  have hl := hd.log (z_pos hσ hs).ne'
  have he := ((hl.const_mul (-(dim m / 2))).fun_add
    ((hl.const_sub (log 3)).const_mul (α r))).fun_add ((hd.const_mul (α r)).div_const (Z σ))
  convert he using 1
  · rfl
  unfold potential
  ring

theorem coeff_deriv (hσ : 0 < σ) (hs : s ∈ times) :
    HasDerivAt (coeff σ) (1 / (4 * z σ s ^ 2)) s := by
  have hd := (z_deriv σ s).const_mul 4
  have h := (hasDerivAt_const s (-1 : ℝ)).fun_div hd
    (show 4 * z σ s ≠ 0 from (mul_pos (by norm_num) (z_pos hσ hs)).ne')
  convert h using 1
  · rfl
  ring

theorem phase_dt (m : Geometry) (r : ℝ) (hσ : 0 < σ) (hp : p ∈ strip times) :
    dt times (phase m r σ) p = potential r σ p.2 + -(dim m) / (2 * z σ p.2) +
      m.radius p.1 ^ 2 / (4 * z σ p.2 ^ 2) := by
  have hd := (scalar_deriv m r hσ hp.2).fun_add
    ((coeff_deriv hσ hp.2).mul_const (m.radius p.1 ^ 2))
  refine (hd.hasDerivWithinAt.derivWithin (time_ok.unique _ hp.2)).trans ?_
  ring

theorem phase_F (m : Geometry) (r : ℝ) (hσ : 0 < σ) (hp : p ∈ strip times) :
    Conj.F times (phase m r σ) p = potential r σ p.2 := by
  rw [Conj.F, phase_dt m r hσ hp, phase_lap, phase_grad]
  ring

theorem potential_deriv (r : ℝ) (hσ : 0 < σ) (hs : s ∈ times) :
    HasDerivAt (potential r σ) (α r / z σ s ^ 2) s := by
  have hd := (hasDerivAt_const s (α r)).fun_div (z_deriv σ s) (z_pos hσ hs).ne'
  convert hd.const_sub (α r / Z σ) using 1
  · rfl
  ring

theorem heat_F (m : Geometry) (r : ℝ) (hσ : 0 < σ) (hp : p ∈ strip times) :
    backwardHeat times (Conj.F times (phase m r σ)) p = α r / z σ p.2 ^ 2 := by
  have he : EqOn (Conj.F times (phase m r σ)) (fun q ↦ potential r σ q.2) (strip times) :=
    fun _ hq ↦ phase_F m r hσ hq
  have ht : dt times (Conj.F times (phase m r σ)) p = α r / z σ p.2 ^ 2 := by
    refine (derivWithin_congr (f := potential r σ) (fun t ht ↦
      phase_F m r hσ (show (p.1, t) ∈ strip times from ⟨mem_univ _, ht⟩)) (he hp)).trans ?_
    exact (potential_deriv r hσ hp.2).hasDerivWithinAt.derivWithin (time_ok.unique _ hp.2)
  rw [backwardHeat, ht, Conj.lap_congr_on he hp]
  simp [lap, dx]

theorem multiplier_bounds (hσ : 0 < σ) (hs : s ∈ times) :
    0 ≤ multiplier σ s ∧ multiplier σ s ≤ 2 * z σ s := by
  have hz := z_pos hσ hs
  have hZ := Z_pos hσ
  have he : z σ s ^ 2 / Z σ ≤ z σ s := by
    rw [div_le_iff₀ hZ, sq]
    exact mul_le_mul_of_nonneg_left (z_le σ hs) hz.le
  unfold multiplier
  exact ⟨by positivity, by linarith⟩

theorem multiplier_deriv (σ s : ℝ) : HasDerivAt (multiplier σ) (rate σ s) s := by
  have hd := z_deriv σ s
  convert hd.fun_add ((hd.pow 2).div_const (Z σ)) using 1
  · rfl
  simp [rate]

theorem time_weight (hσ : 0 < σ) : Conj.TimeWeight times (multiplier σ) (rate σ) := by
  refine ⟨fun _ hs ↦ (multiplier_bounds hσ hs).1,
    fun _ _ ↦ (multiplier_deriv _ _).hasDerivWithinAt, ?_⟩
  unfold rate z
  fun_prop

theorem gradient_identity (hσ : 0 < σ) (hs : s ∈ times) :
    rate σ s - multiplier σ s / z σ s = z σ s / Z σ := by
  have hz := z_pos hσ hs
  have hZ := Z_pos hσ
  unfold rate multiplier
  field_simp
  ring

theorem potential_identity (r : ℝ) (hσ : 0 < σ) (hs : s ∈ times) :
    (rate σ s * potential r σ s + multiplier σ s * (α r / z σ s ^ 2)) / 2 =
      α r * z σ s / Z σ ^ 2 := by
  have hz := z_pos hσ hs
  have hZ := Z_pos hσ
  unfold rate multiplier potential
  field_simp
  ring

theorem potential_final (r σ : ℝ) : potential r σ 100 = 0 := sub_self _

end DoubleExp.Gauss
