module

public import DoubleExp.Gauss.Temporal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Numerical exponent bounds in Lemma 4.2

For the outer layer we use log(u) ≤ u − 1 at u = 12/z and u = 1/z. This avoids
optimizing a real power and gives the required bound directly on the normalized phase.
-/

public section
noncomputable section
namespace DoubleExp.Gauss

open Real Set

variable {r σ s u : ℝ}

theorem log_four : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

theorem log_three : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem log_loss (hu : 0 < u) : log 3 - log u ≤ 12 / u - 2 := by
  have h := log_le_sub_one_of_pos (show 0 < 12 / u by positivity)
  rw [log_div (by norm_num) hu.ne', show (12 : ℝ) = 3 * 4 by norm_num,
    log_mul (by norm_num) (by norm_num)] at h
  linarith only [h, log_four]

theorem log_top (hσ : 0 < σ) : log 3 - log (Z σ) ≤ -2 := by
  have he : 3 * (4 * 4) ≤ Z σ := by unfold Z; linarith
  have ht := log_le_log (by norm_num) he
  rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)] at ht
  linarith only [ht, log_four]

theorem dim_cost (m : Geometry) (hu : 0 < u) : -(dim m / 2) * log u ≤ 2 / u := by
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at hl
  obtain ⟨h₁, h₂⟩ := dim_range m
  have hd : 0 ≤ dim m / 2 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hl hd
  have h₄ := mul_le_mul_of_nonneg_right h₂ (inv_pos.mpr hu).le
  rw [div_eq_mul_inv 2 u]
  linarith only [h₃, h₄, hd, inv_pos.mpr hu]

theorem scalar_upper (m : Geometry) (r : ℝ) (hσ : 0 < σ) (hs : s ∈ times) :
    scalar m r σ s ≤ -α r + (2 + 12 * α r) / z σ s := by
  have hz := z_pos hσ hs
  have hZ := Z_pos hσ
  have ha := alpha_nonneg r
  have h₁ : α r * z σ s / Z σ ≤ α r :=
    (div_le_iff₀ hZ).mpr (mul_le_mul_of_nonneg_left (z_le σ hs) ha)
  have h₂ := mul_le_mul_of_nonneg_left (log_loss hz) ha
  unfold scalar
  rw [show (2 + 12 * α r) / z σ s = 2 / z σ s + α r * (12 / z σ s) by ring]
  linarith only [dim_cost m hz, h₁, h₂]

theorem neg_term (x t : ℝ) : -1 / (4 * t) * x ^ 2 = -(x ^ 2 / (4 * t)) := by ring

theorem phase_outer (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (hs : s ∈ times)
    {x : Space} (hx : r / 2 ≤ m.radius x) : phase m r σ (x, s) ≤ -α r := by
  have hz := z_pos hσ hs
  have hl : 2 + 12 * α r ≤ m.radius x ^ 2 / 4 := by
    unfold α
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ r / 2) hx 2]
  have h := div_le_div_of_nonneg_right hl hz.le
  change scalar m r σ s + coeff σ s * m.radius x ^ 2 ≤ -α r
  rw [coeff, neg_term, show m.radius x ^ 2 / (4 * z σ s) = m.radius x ^ 2 / 4 / z σ s by ring]
  linarith only [h, scalar_upper m r hσ hs]

theorem phase_final (m : Geometry) (r : ℝ) (hσ : 0 < σ) (x : Space) :
    phase m r σ (x, 100) ≤ -α r := by
  have hz := Z_pos hσ
  have hl := log_nonneg (show 1 ≤ Z σ by unfold Z; linarith)
  have hd := mul_nonneg (show 0 ≤ dim m / 2 by linarith [(dim_range m).1]) hl
  have ht := mul_le_mul_of_nonneg_left (log_top hσ) (alpha_nonneg r)
  have hx : 0 ≤ m.radius x ^ 2 / (4 * Z σ) := by positivity
  change -(dim m / 2) * log (Z σ) + α r * (log 3 - log (Z σ)) + α r * Z σ / Z σ +
    -1 / (4 * Z σ) * m.radius x ^ 2 ≤ -α r
  rw [mul_div_cancel_right₀ _ hz.ne', neg_term]
  linarith only [ht, hd, hx]

theorem window_bounds (hσ : 0 < σ) (h₁ : σ ≤ 1) (hs : s ∈ Icc (1 : ℝ) 2) :
    1 ≤ z σ s ∧ z σ s ≤ 3 := by
  unfold z
  constructor <;> linarith [hs.1, hs.2]

theorem phase_window (m : Geometry) (r : ℝ) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    (hs : s ∈ Icc (1 : ℝ) 2) (x : Space) :
    exp (-3) * m.gauss s x ≤ exp (phase m r σ (x, s)) := by
  obtain ⟨hz, hz'⟩ := window_bounds hσ h₁ hs
  have ht : 0 < s := by linarith [hs.1]
  have hz₀ : 0 < z σ s := by linarith
  have hl := log_le_log hz₀ hz'
  have hd := mul_le_mul (dim_range m).2 (hl.trans log_three) (log_nonneg hz) (by norm_num)
  have ha := mul_nonneg (alpha_nonneg r) (sub_nonneg.mpr hl)
  have hb := div_nonneg (mul_nonneg (alpha_nonneg r) hz₀.le) (Z_pos hσ).le
  have hc := div_le_div_of_nonneg_left (sq_nonneg (m.radius x))
    (show 0 < 4 * s by positivity) (show 4 * s ≤ 4 * z σ s by unfold z; linarith)
  rw [Geometry.gauss, ← exp_add, exp_le_exp]
  change _ ≤ scalar m r σ s + coeff σ s * m.radius x ^ 2
  rw [scalar, coeff, neg_term, neg_div]
  linarith only [hd, ha, hb, hc]

theorem scalar_initial (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) :
    α r + scalar m r σ 0 ≤ r ^ 2 * log (exp 1 / σ) := by
  have ha := alpha_ge hr
  have hu := alpha_nonneg r
  have hl := log_nonpos hσ.le h₁
  have ht : α r * σ / Z σ ≤ α r := by
    rw [div_le_iff₀ (Z_pos hσ)]
    exact mul_le_mul_of_nonneg_left (by unfold Z; linarith) hu
  have hd := mul_le_mul_of_nonneg_right (dim_range m).2 (neg_nonneg.mpr hl)
  have hc := mul_le_mul_of_nonneg_left log_three hu
  have hx := mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr hl)
  rw [scalar, show z σ 0 = σ from zero_add _, log_div (exp_pos _).ne' hσ.ne', log_exp,
    show r ^ 2 = 400 * α r by unfold α; ring]
  linarith only [ha, ht, hd, hc, hx, hl]

theorem initial_trace_bound (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    (x : Space) : α r * exp (phase m r σ (x, 0)) ≤
      exp (r ^ 2 * log (exp 1 / σ)) * m.gauss σ x := by
  have ha : α r ≤ exp (α r) := by linarith [add_one_le_exp (α r)]
  refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_
  rw [Geometry.gauss, ← exp_add, ← exp_add, exp_le_exp]
  change α r + (scalar m r σ 0 + coeff σ 0 * m.radius x ^ 2) ≤ _
  rw [coeff, show z σ 0 = σ from zero_add _, neg_term, neg_div]
  linarith only [scalar_initial m hr hσ h₁]

end DoubleExp.Gauss
