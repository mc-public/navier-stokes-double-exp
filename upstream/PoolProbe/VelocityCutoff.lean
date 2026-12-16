module

public import PoolProbe.VelocitySource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The first velocity representation on the closed inner cylinder -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Real Conj Smallness
open scoped Topology

def spaceCut : ContDiffBump (0 : Space) := ⟨5 / 8, 11 / 16, by norm_num, by norm_num⟩
def timeCut : ContDiffBump (0 : ℝ) := ⟨25 / 64, 1 / 2, by norm_num, by norm_num⟩
def velocityCut (z : SpaceTime) := spaceCut z.1 * timeCut z.2

theorem velocityCut_range (z : SpaceTime) : 0 ≤ velocityCut z ∧ velocityCut z ≤ 1 :=
  ⟨mul_nonneg spaceCut.nonneg timeCut.nonneg,
    (mul_le_of_le_one_right spaceCut.nonneg timeCut.le_one).trans spaceCut.le_one⟩

theorem velocityCut_outer (x : Space) (hx : x ∉ closedBall 0 (11 / 16)) (s : ℝ) :
    velocityCut (x, s) = 0 := by
  rw [velocityCut, spaceCut.zero_of_le_dist (le_of_not_ge hx), zero_mul]

theorem velocityCut_test : LocalTest velocityCut := by
  refine ⟨⟨((spaceCut.contDiff.comp contDiff_fst).mul
    (timeCut.contDiff.comp contDiff_snd)).contDiffOn, closedBall 0 (11 / 16),
      isCompact_closedBall _ _, fun s _ x hx ↦ velocityCut_outer x hx s⟩, ?_⟩
  exact fun z hz ↦ velocityCut_outer z.1 (fun hx ↦ hz
    (closedBall_subset_ball (by norm_num : (11 / 16 : ℝ) < 1) hx)) z.2

theorem velocityCut_bottom (x : Space) : velocityCut (x, -1) = 0 := by
  have ht : timeCut.rOut ≤ dist (-1 : ℝ) 0 := by norm_num [timeCut, Real.dist_eq]
  rw [velocityCut, timeCut.zero_of_le_dist ht, mul_zero]

theorem velocityCut_one {x : Space} {s : ℝ} (hx : x ∈ closedBall 0 (5 / 8))
    (hs : s ∈ Icc (-(25 / 64) : ℝ) 0) : velocityCut (x, s) = 1 := by
  have ht : s ∈ closedBall (0 : ℝ) timeCut.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨hs.1, hs.2.trans (by norm_num [timeCut])⟩
  rw [velocityCut, spaceCut.one_of_mem_closedBall hx, timeCut.one_of_mem_closedBall ht, one_mul]

theorem first_representation {u : Velocity} {p : Pressure} (h : Core u p) (i : Fin 3)
    {x : Space} {t : ℝ} (hx : x ∈ closedBall 0 (5 / 8)) (ht : t ∈ Icc (-(25 / 64) : ℝ) 0) :
    u (x, t) i = (∑ j, ∫ s in (-1 : ℝ)..t, fluxOrbit (fluxSource velocityCut u p i j) j t x s) +
      ∫ s in (-1 : ℝ)..t, moving (errorSource velocityCut u p i) t x s := by
  have ha : -1 < t := lt_of_lt_of_le (by norm_num) ht.1
  have he := cutoff_representation h velocityCut_test velocityCut_bottom i ha ht.2 x
  rwa [velocityCut_one hx ht, one_mul] at he

end DoubleExp.Pool.HeatKernel
