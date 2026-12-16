module

public import DoubleExp.Smallness.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed energy cutoff on the normalized cylinder

The cutoff is one on the closed cylinder of radius 15/16, vanishes initially
and is spatially supported in the closed 31/32 ball. Bounds on all derivatives
entering the local energy identity are taken before choosing the solution.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Energy Filter

def radius : ℝ := 15 / 16
def outer : ℝ := 31 / 32
def epoch := Icc (-1 : ℝ) 0
def chamber := box 0 0 1
def wall : ContDiffBump (0 : Space) := ⟨radius, outer, by norm_num [radius], by
  norm_num [radius, outer]⟩
def gate : ContDiffBump (0 : ℝ) := ⟨radius ^ 2, outer, by norm_num [radius], by
  norm_num [radius, outer]⟩
def ψ (z : SpaceTime) := wall z.1 * gate z.2

theorem radius_pos : 0 < radius := by norm_num [radius]
theorem radius_lt : radius < 1 := by norm_num [radius]
theorem chamber_compact : IsCompact chamber := (isCompact_closedBall _ _).prod isCompact_Icc

theorem unit_times : times 1 = Ioo (-1 : ℝ) 0 := by norm_num [times]
theorem unit_Q : Q 1 = B 1 ×ˢ Ioo (-1 : ℝ) 0 := by norm_num [Q, B, cylinder]

theorem ψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
  (wall.contDiff.comp contDiff_fst).mul (gate.contDiff.comp contDiff_snd)

theorem ψ_range (z : SpaceTime) : 0 ≤ ψ z ∧ ψ z ≤ 1 :=
  ⟨mul_nonneg wall.nonneg gate.nonneg,
    (mul_le_of_le_one_right wall.nonneg gate.le_one).trans wall.le_one⟩

theorem ψ_zero (x : Space) : ψ (x, -1) = 0 := by
  have he : gate.rOut ≤ dist (-1 : ℝ) 0 := by norm_num [Real.dist_eq, gate, outer]
  rw [ψ, gate.zero_of_le_dist he, mul_zero]

theorem ψ_one {z : SpaceTime} (hz : z ∈ box 0 0 radius) : ψ z = 1 := by
  have ht : z.2 ∈ closedBall (0 : ℝ) gate.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -radius ^ 2 ≤ z.2 ∧ z.2 ≤ radius ^ 2
    constructor <;> linarith [hz.2.1, hz.2.2, sq_nonneg radius]
  rw [ψ, wall.one_of_mem_closedBall hz.1, gate.one_of_mem_closedBall ht, one_mul]

theorem ψ_outer {x : Space} (hx : x ∉ closedBall 0 outer) (t : ℝ) : ψ (x, t) = 0 := by
  rw [ψ, wall.zero_of_le_dist (le_of_not_ge hx), zero_mul]

theorem outside {x : Space} (hx : x ∉ B 1) : x ∉ closedBall 0 outer :=
  fun h ↦ hx (closedBall_subset_ball (by norm_num [outer] : outer < 1) h)

theorem ψ_valid : LocalTest ψ :=
  ⟨⟨ψ_smooth.contDiffOn, closedBall 0 outer, isCompact_closedBall _ _,
    fun t _ _ hx ↦ ψ_outer hx t⟩, fun z hz ↦ ψ_outer (outside hz) z.2⟩

theorem work_outer (u : Velocity) (p : Pressure) {x : Space} (hx : x ∉ B 1) (t : ℝ) :
    work univ ψ u p (x, t) = 0 := by
  let D := (closedBall (0 : Space) outer)ᶜ
  have ho : IsOpen D := isClosed_closedBall.isOpen_compl
  have he : EqOn ψ 0 (D ×ˢ (univ : Set ℝ)) := fun _ hz ↦ ψ_outer hz.1 _
  have hz : (x, t) ∈ D ×ˢ (univ : Set ℝ) := ⟨outside hx, mem_univ _⟩
  have ht : dt univ ψ (x, t) = 0 := by
    have hi : (fun s ↦ ψ (x, s)) = fun _ ↦ (0 : ℝ) := funext (ψ_outer (outside hx))
    simp [dt, hi]
  have h₁ (i) := dx_congr ho he i hz
  have h₂ (i) := dx_congr ho (dx_congr ho he i) i hz
  simp only [work, flux, Pi.add_apply, Pi.mul_apply, ht, lap, advect, h₂, h₁]
  simp [dx]

structure TestBound (K : ℝ) : Prop where
  pos : 0 < K
  time : ∀ z ∈ Q 1, |dt univ ψ z| ≤ K
  second : ∀ z ∈ Q 1, |lap ψ z| ≤ K
  first : ∀ z ∈ Q 1, √(gradSq ψ z) ≤ K

theorem test_bound : ∃ K, TestBound K := by
  let W := fun z ↦ |dt univ ψ z| + |lap ψ z| + √(gradSq ψ z)
  have ht := ψ_valid.toTest
  have hw : ContinuousOn W chamber := by
    have hm : chamber ⊆ strip univ := fun z _ ↦ whole z
    exact ((((ht.dt univ_interval).smooth.continuousOn.abs).add
      (ht.lap univ_interval).smooth.continuousOn.abs).add
        (ht.grad_sq univ_interval).smooth.continuousOn.sqrt).mono hm
  obtain ⟨K, hk⟩ := chamber_compact.exists_bound_of_continuousOn hw
  have h (z : SpaceTime) (hz : z ∈ Q 1) : W z ≤ 1 + |K| :=
    (le_abs_self _).trans ((hk z (open_in_box 0 0 1 hz)).trans (by linarith [le_abs_self K]))
  refine ⟨1 + |K|, by positivity, ?_, ?_, ?_⟩
  all_goals
    intro z hz
    have he := h z hz
    unfold W at he
    linarith [abs_nonneg (dt univ ψ z), abs_nonneg (lap ψ z), sqrt_nonneg (gradSq ψ z)]

end DoubleExp.Smallness
