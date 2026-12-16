module

public import PoolProbe.VelocitySeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Cutoffs between two nested backward cylinders

Both radii of the transition are strictly inside the larger cylinder. On the
past time window this ensures vanishing of all required derivatives outside
the open cylinder, including its lower and lateral boundary.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness Conj Conj.Cut

structure NestedCut (ρ R : ℝ) (φ : ScalarField) : Prop extends Test univ φ where
  inner : ∀ z ∈ Q ρ, φ z = 1
  lower : ∀ y, φ (y, -1) = 0
  outer : ∀ z : SpaceTime, z.2 ∈ times 1 → z ∉ Q R →
    φ z = 0 ∧ (∀ j, dx j φ z = 0) ∧ dt univ φ z = 0 ∧ lap φ z = 0

variable {ρ R : ℝ} {φ : ScalarField}

theorem nested_cut (hρ : 0 < ρ) (hr : ρ < R) (hR : R ≤ 1) : ∃ φ, NestedCut ρ R φ := by
  let a := (ρ + R) / 2
  have ha : ρ < a := by unfold a; linarith
  have hb : a < R := by unfold a; linarith
  have hp := hρ.trans ha
  have hs : ρ ^ 2 < a ^ 2 := by nlinarith
  have ht : a ^ 2 < R ^ 2 := by nlinarith
  let X : ContDiffBump (0 : Space) := ⟨ρ, a, hρ, ha⟩
  let T : ContDiffBump (0 : ℝ) := ⟨ρ ^ 2, a ^ 2, by positivity, hs⟩
  let f := fun z : SpaceTime ↦ X z.1 * T z.2
  have hx (z : SpaceTime) (hz : z.1 ∉ closedBall 0 a) : f z = 0 := by
    rw [show f z = X z.1 * T z.2 from rfl, X.zero_of_le_dist (le_of_not_ge hz), zero_mul]
  have hu (z : SpaceTime) (hz : z.2 < -a ^ 2) : f z = 0 := by
    have hd : T.rOut ≤ dist z.2 0 := by
      rw [Real.dist_eq, sub_zero]
      exact (show a ^ 2 ≤ -z.2 by linarith).trans (neg_le_abs _)
    rw [show f z = X z.1 * T z.2 from rfl, T.zero_of_le_dist hd, mul_zero]
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (X.contDiff.comp contDiff_fst).mul (T.contDiff.comp contDiff_snd)
  refine ⟨f, ⟨hf.contDiffOn, closedBall 0 a, isCompact_closedBall _ _,
    fun s _ y hy ↦ hx (y, s) hy⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hm : z.2 ∈ closedBall (0 : ℝ) T.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      change -ρ ^ 2 ≤ z.2 ∧ z.2 ≤ ρ ^ 2
      exact ⟨by linarith only [hz.2.1], hz.2.2.le.trans (sq_nonneg _)⟩
    exact (congrArg₂ (· * ·) (X.one_of_mem_closedBall (ball_subset_closedBall hz.1))
      (T.one_of_mem_closedBall hm)).trans (one_mul _)
  · intro y
    apply hu
    change (-1 : ℝ) < -a ^ 2
    nlinarith only [hb, hp, hR]
  · intro z htime hz
    by_cases h : z.1 ∈ closedBall 0 a
    · have hg : z.2 < -a ^ 2 := by
        by_contra! hh
        exact hz ⟨closedBall_subset_ball hb h, by linarith only [ht, hh], htime.2⟩
      exact ⟨hu z hg, constant_derivatives (D := univ) (J := Iio (-a ^ 2))
        isOpen_univ isOpen_Iio (c := 0) (fun w hw ↦ hu w hw.2) ⟨mem_univ _, hg⟩⟩
    · exact ⟨hx z h, constant_derivatives (D := (closedBall 0 a)ᶜ) (J := univ)
        isClosed_closedBall.isOpen_compl isOpen_univ (c := 0) (fun w hw ↦ hx w hw.1)
        ⟨h, mem_univ _⟩⟩

theorem NestedCut.bounds (h : NestedCut ρ R φ) : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Q 1,
    ‖φ z‖ ≤ K ∧ (∀ j, ‖dx j φ z‖ ≤ K) ∧ ‖dt univ φ z + lap φ z‖ ≤ K := by
  have hs : chamber ⊆ strip univ := fun z _ ↦ whole z
  let g := fun z ↦ ‖φ z‖ + (∑ j, ‖dx j φ z‖) + ‖dt univ φ z + lap φ z‖
  have hc : ContinuousOn g chamber := by
    have hj := continuousOn_finsetSum Finset.univ fun j _ ↦
      (univ_interval.spatial h.smooth j).continuousOn.norm
    have ht := ((univ_interval.temporal h.smooth).continuousOn.add
      (univ_interval.laplacian h.smooth).continuousOn).norm
    exact ((h.smooth.continuousOn.norm.add hj).add ht).mono hs
  obtain ⟨K, hK⟩ := chamber_compact.exists_bound_of_continuousOn hc
  refine ⟨1 + |K|, by positivity, ?_⟩
  intro z hz
  have he : g z ≤ 1 + |K| := (le_abs_self _).trans
    ((hK z (open_in_box 0 0 1 hz)).trans (by linarith [le_abs_self K]))
  have hm := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (dx j φ z)
  have ht := norm_nonneg (dt univ φ z + lap φ z)
  have hf := norm_nonneg (φ z)
  dsimp only [g] at he
  refine ⟨by linarith, fun j ↦ ?_, by linarith⟩
  exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (dx k φ z)) (Finset.mem_univ j)).trans
    (by linarith)

end DoubleExp.Pool.HeatKernel
