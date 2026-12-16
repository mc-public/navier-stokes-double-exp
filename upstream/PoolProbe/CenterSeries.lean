module

public import PoolProbe.CenterCancellation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum the exact shell integrals at the top center

Every point of the open time interval lies outside a sufficiently small
backward cylinder. Thus the partition loses no time slice at the top.
-/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Real
open scoped ENNReal Function

variable {θ ε M : ℝ}

theorem cylinders_antitone (hθ : 0 < θ) (ht : θ < 1) :
    Antitone (fun n : ℕ ↦ Q (θ ^ n)) := by
  intro n m h z hz
  have hr := pow_le_pow_of_le_one hθ.le ht.le h
  exact ⟨ball_subset_ball hr hz.1, sub_le_sub_left
    (pow_le_pow_left₀ (pow_pos hθ m).le hr 2) 0 |>.trans_lt hz.2.1, hz.2.2⟩

theorem shells_disjoint (hθ : 0 < θ) (ht : θ < 1) :
    Pairwise (Disjoint on fun n : ℕ ↦ shell θ (θ ^ n)) := by
  have hd {m n : ℕ} (hmn : m < n) : Disjoint (shell θ (θ ^ m)) (shell θ (θ ^ n)) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    apply hz.2
    rw [← pow_succ']
    exact cylinders_antitone hθ ht (Nat.succ_le_of_lt hmn) hw.1
  intro m n hmn
  exact (lt_or_gt_of_ne hmn).elim (fun h ↦ hd h) (fun h ↦ (hd h).symm)

theorem shells_cover (hθ : 0 < θ) (ht : θ < 1) :
    (⋃ n : ℕ, shell θ (θ ^ n)) = Q 1 := by
  ext z
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    simpa only [pow_zero] using cylinders_antitone hθ ht (Nat.zero_le n) hn.1
  · intro hz
    by_contra h
    have ha (n : ℕ) : z ∈ Q (θ ^ n) := by
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih =>
        rw [pow_succ']
        by_contra hn
        exact h (mem_iUnion.mpr ⟨n, ih, hn⟩)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (neg_pos.mpr hz.2.2) ht
    have hs : (θ ^ n) ^ 2 ≤ θ ^ n := by
      rw [pow_two]
      exact mul_le_of_le_one_right (pow_pos hθ _).le (pow_le_one₀ hθ.le ht.le)
    linarith only [hn, hs, (ha n).2.1]

theorem center_principal (h : DecayAt θ ε M) : ∃ B₀ : ℝ, 0 < B₀ ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ i j,
        ‖conv (lag (dKernel j)) (timeWindow (fullPrincipal u (atUnit p) i j)) 0‖ ≤ B₀ * E := by
  obtain ⟨A, hA, hb⟩ := shell_decay h
  have ht : θ < 1 := by linarith only [h.small]
  have hs : √θ < 1 := by nlinarith only [Real.sq_sqrt h.pos.le, ht]
  have hp := sub_pos.mpr hs
  refine ⟨A * (1 - √θ)⁻¹, by positivity, ?_⟩
  intro u p E hc hn he hy i j
  obtain ⟨hi, hconv⟩ := center_convolution hc i j
  rw [hconv]
  rw [← shells_cover h.pos ht] at hi ⊢
  have hsum := hasSum_integral_iUnion (fun n : ℕ ↦ shell_measurable θ (θ ^ n))
    (shells_disjoint h.pos ht) hi
  have hg := (hasSum_geometric_of_lt_one (Real.sqrt_nonneg θ) hs).mul_left (A * E)
  exact (hsum.norm_le_of_bounded hg (hb hc hn he hy i j)).trans_eq (by ring)

end DoubleExp.Pool.HeatKernel
