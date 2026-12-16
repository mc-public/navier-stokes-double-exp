module

public import DoubleExp.Slab.Growing
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform two-layer cutoff with no lateral boundary conditions

The two transitions have fixed width one, lie strictly inside the slab (a,b), and
are separated by the whole inner region. Translation leaves their derivative bounds
unchanged. Only the longitudinal coordinate is cut off here.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set Real Filter Conj.Cut
open scoped Topology

def middle (a B : ℝ) := slab (2 * a) (right B / 2)
def transitions (a B : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x - (a + 1)) - φ (x - (right B - 2))
def liftAxis (φ : ℝ → ℝ) (y : Space) := φ (y 0)
def cutoff (a B : ℝ) := liftAxis (transitions a B smoothTransition)

variable {a B : ℝ} {φ : ℝ → ℝ} {y : Space}

theorem middle_sub (h : Params a B) : middle a B ⊆ core a B := by
  intro y hy
  constructor <;> linarith [h.a_pos, h.b_pos, hy.1, hy.2]

theorem cutoff_range (h : Params a B) (y : Space) : 0 ≤ cutoff a B y ∧ cutoff a B y ≤ 1 := by
  unfold cutoff liftAxis transitions
  constructor
  · exact sub_nonneg.mpr (smoothTransition.monotone (by linarith [h.left, h.width]))
  · exact sub_le_self _ (smoothTransition.nonneg _) |>.trans (smoothTransition.le_one _)

theorem cutoff_inner (h : Params a B) (hy : y ∈ middle a B) : cutoff a B =ᶠ[𝓝 y] 1 := by
  have he : ContinuousAt (fun u : Space ↦ u 0) y := (Gauss.proj 0).continuous.continuousAt
  have h₁ : a + 2 < y 0 := by linarith [h.left, hy.1]
  have h₂ : y 0 < right B - 2 := by linarith [h.left, h.width, hy.2]
  filter_upwards [he (Ioi_mem_nhds h₁), he (Iio_mem_nhds h₂)] with x hx hx'
  change a + 2 < x 0 at hx
  change x 0 < right B - 2 at hx'
  change transitions a B smoothTransition (x 0) = 1
  rw [transitions, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cutoff_outside (h : Params a B) (hy : y ∉ core a B) : cutoff a B =ᶠ[𝓝 y] 0 := by
  have he : ContinuousAt (fun u : Space ↦ u 0) y := (Gauss.proj 0).continuous.continuousAt
  by_cases hl : y 0 ≤ a
  · filter_upwards [he (Iio_mem_nhds (by linarith : y 0 < a + 1))] with x hx
    change x 0 < a + 1 at hx
    change transitions a B smoothTransition (x 0) = 0
    rw [transitions, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith [h.left, h.width]), sub_zero]
  · have hu : right B ≤ y 0 := le_of_not_gt fun hy' ↦ hy ⟨lt_of_not_ge hl, hy'⟩
    filter_upwards [he (Ioi_mem_nhds (by linarith : right B - 1 < y 0))] with x hx
    change right B - 1 < x 0 at hx
    change transitions a B smoothTransition (x 0) = 0
    rw [transitions, smoothTransition.one_of_one_le (by linarith [h.left, h.width]),
      smoothTransition.one_of_one_le (by linarith), sub_self]

theorem deriv_smooth (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
  apply ContDiff.deriv'
  simpa using hφ

theorem transition_support : HasCompactSupport (deriv smoothTransition) := by
  refine HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc ?_
  intro x hx
  by_cases hl : x < 0
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hl] with y hy using smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  · have hu : 1 < x := lt_of_not_ge fun ht ↦ hx ⟨le_of_not_gt hl, ht⟩
    have he : smoothTransition =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hu] with y hy using smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]

theorem transition_deriv (a B : ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    deriv (transitions a B φ) = transitions a B (deriv φ) := by
  funext x
  have hd (c : ℝ) : HasDerivAt (fun y ↦ φ (y - c)) (deriv φ (x - c)) x := by
    have he := (hφ.differentiable (by simp) (x - c)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const c)
    rw [mul_one] at he
    exact he
  exact ((hd (a + 1)).fun_sub (hd (right B - 2))).deriv

theorem axis_dx (i : Fin 3) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    dx i (static (liftAxis φ)) = if i = 0 then static (liftAxis (deriv φ)) else 0 := by
  funext p
  have hp : HasFDerivAt (Gauss.proj 0) (Gauss.proj 0) p.1 := (Gauss.proj 0).hasFDerivAt
  have hd := (hφ.differentiable (by simp) (Gauss.proj 0 p.1)).hasDerivAt.comp_hasFDerivAt p.1 hp
  change fderiv ℝ (φ ∘ Gauss.proj 0) p.1 (EuclideanSpace.single i 1) = _
  rw [hd.fderiv, smul_apply, smul_eq_mul, Gauss.proj_single]
  by_cases hi : i = 0 <;> simp [hi, eq_comm, static, liftAxis, Gauss.proj, EuclideanSpace.proj]

theorem cutoff_grad (a B : ℝ) (p : SpaceTime) :
    √(gradSq (static (cutoff a B)) p) = |transitions a B (deriv smoothTransition) (p.1 0)| := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (transitions a B smoothTransition) := by
    unfold transitions; fun_prop
  simp [cutoff, gradSq, Fin.sum_univ_succ, axis_dx _ hs,
    transition_deriv a B smoothTransition.contDiff, static, liftAxis, sqrt_sq_eq_abs]

theorem cutoff_lap (a B : ℝ) (p : SpaceTime) :
    lap (static (cutoff a B)) p = transitions a B (deriv (deriv smoothTransition)) (p.1 0) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (transitions a B smoothTransition) := by
    unfold transitions; fun_prop
  have h₀ (i : Fin 3) : dx i (0 : Conj.Scalar) p = 0 := by simp [dx]
  simp [lap, cutoff, Fin.sum_univ_succ, axis_dx _ hs, h₀]
  rw [axis_dx 0 (deriv_smooth hs)]
  simp [transition_deriv a B smoothTransition.contDiff,
    transition_deriv a B (deriv_smooth smoothTransition.contDiff), static, liftAxis]

theorem transition_bound (a B x : ℝ) {C : ℝ} (hc : ∀ x, ‖φ x‖ ≤ C) :
    |transitions a B φ x| ≤ 2 * |C| := by
  rw [transitions, two_mul]
  exact (abs_sub _ _).trans (add_le_add ((hc _).trans (le_abs_self _))
    ((hc _).trans (le_abs_self _)))

theorem uniform_cutoff : ∃ K : ℝ, 1 ≤ K ∧ ∀ {a B : ℝ}, Params a B →
    Localization (core a B) (cutoff a B) K := by
  have hd := deriv_smooth smoothTransition.contDiff
  obtain ⟨C, hc⟩ := transition_support.exists_bound_of_continuous hd.continuous
  obtain ⟨D, hd'⟩ :=
    transition_support.deriv.exists_bound_of_continuous (deriv_smooth hd).continuous
  refine ⟨1 + 2 * |C| + 2 * |D|, by linarith [abs_nonneg C, abs_nonneg D], ?_⟩
  intro a B h
  refine ⟨?_, fun _ hy ↦ cutoff_outside h hy, ?_, ?_, ?_⟩
  · have hx : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space ↦ x 0) := (Gauss.proj 0).contDiff
    unfold cutoff liftAxis transitions
    fun_prop
  · intro y
    rw [abs_of_nonneg (cutoff_range h y).1]
    linarith [(cutoff_range h y).2, abs_nonneg C, abs_nonneg D]
  · intro p
    rw [cutoff_grad]
    exact (transition_bound _ _ _ hc).trans (by linarith [abs_nonneg D])
  · intro p
    rw [cutoff_lap]
    exact (transition_bound _ _ _ hd').trans (by linarith [abs_nonneg C])

end DoubleExp.Slab
