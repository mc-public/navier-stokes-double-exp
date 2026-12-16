module

public import DoubleExp.Energy.Cutoff
public import DoubleExp.Analysis.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reading real local energies as upper and lower bounds for ball integrals

The stored energy and dissipation have compact support. On the inner ball the test
equals one. No integrability of the original field outside the larger ball is needed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Energy

open MeasureTheory Real Set Metric Conj Spatial
open scoped ENNReal

def dissipation (u : Velocity) (D : Set Space) (s : ℝ) :=
  ∫⁻ y in D, ENNReal.ofReal (gradSq u (y, s))

variable {J : Set ℝ} {u : Velocity} {r t : ℝ} {g : ScalarField}

theorem weighted_nonneg (r : ℝ) (t : ℝ) (hg : ∀ z, 0 ≤ g z) :
    0 ≤ total (test r * g) t :=
  integral_nonneg fun _ ↦ mul_nonneg (test_range _ _).1 (hg _)

theorem weighted_integral (hr : 0 < r) (ht : t ∈ J) (hg : Smooth J g) (hn : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (total (test r * g) t) =
      ∫⁻ y : Space, ENNReal.ofReal (test r (y, t) * g (y, t)) :=
  ofReal_integral_eq_lintegral_ofReal ((test_mul (test_valid hr J) hg).integrable ht)
    (ae_of_all _ fun _ ↦ mul_nonneg (test_range _ _).1 (hn _))

theorem weighted_lower (hr : 0 < r) (ht : t ∈ J) (hg : Smooth J g) (hn : ∀ z, 0 ≤ g z) :
    (∫⁻ y in ball (0 : Space) (r / 2), ENNReal.ofReal (g (y, t))) ≤
      ENNReal.ofReal (total (test r * g) t) := by
  rw [weighted_integral hr ht hg hn]
  refine le_trans ?_ (setLIntegral_le_lintegral (ball 0 (r / 2)) _)
  exact (setLIntegral_congr_fun measurableSet_ball (fun y hy ↦ by
    rw [test_inner hr hy, one_mul])).le

theorem weighted_upper (hr : 0 < r) (ht : t ∈ J) (hg : Smooth J g) (hn : ∀ z, 0 ≤ g z) :
    ENNReal.ofReal (total (test r * g) t) ≤
      ∫⁻ y in ball (0 : Space) r, ENNReal.ofReal (g (y, t)) := by
  rw [weighted_integral hr ht hg hn, ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ ball (0 : Space) r
  · rw [indicator_of_mem hy]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hn _) (test_range _ _).2)
  · simp [test_outer hr hy, hy]

theorem kinetic_lower (hr : 0 < r) (ht : t ∈ J) (hu : Smooth J u) :
    kinetic u (ball 0 (r / 2)) t ≤ ENNReal.ofReal (total (stored (test r) u) t) :=
  weighted_lower hr ht (smooth_speed hu) fun _ ↦ sq_nonneg _

theorem kinetic_upper (hr : 0 < r) (ht : t ∈ J) (hu : Smooth J u) :
    ENNReal.ofReal (total (stored (test r) u) t) ≤ kinetic u (ball 0 r) t :=
  weighted_upper hr ht (smooth_speed hu) fun _ ↦ sq_nonneg _

theorem stored_nonneg (u : Velocity) (r t : ℝ) : 0 ≤ total (stored (test r) u) t :=
  weighted_nonneg r t (g := speed u) fun _ ↦ sq_nonneg _

theorem loss_nonneg (u : Velocity) (r t : ℝ) : 0 ≤ total (loss (test r) u) t :=
  weighted_nonneg r t (gradSq_nonneg u)

theorem dissipation_lower {a b : ℝ} (hab : a < b) (hr : 0 < r) (hu : Smooth (Icc a b) u) :
    (∫⁻ t in Icc a b, dissipation u (ball 0 (r / 2)) t) ≤
      ENNReal.ofReal (∫ t in Icc a b, total (loss (test r) u) t) := by
  have h := interval_closed hab
  have hi : IntegrableOn (total (loss (test r) u)) (Icc a b) volume :=
    (total_continuous h (test_loss h (test_valid hr _) hu)).integrableOn_Icc
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (loss_nonneg u r))]
  exact setLIntegral_mono' measurableSet_Icc fun _ ht ↦
    weighted_lower hr ht (smooth_dissipation h hu) (gradSq_nonneg u)

end DoubleExp.Energy
