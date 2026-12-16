module

public import DoubleExp.Smallness.Equation
public import DoubleExp.Smallness.Recenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer of the local equation, oscillation and spatial jets

The equation is assumed only in a larger open cylinder. Replacing a field by
one agreeing on a smaller cylinder does not change the local equation there.
Spatial agreement up to the top suffices for all four terms of the conclusion.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open MeasureTheory Set Metric Filter Scale
open scoped ENNReal Topology

def box (x : Space) (t r : ℝ) := closedBall x r ×ˢ Icc (t - r ^ 2) t

variable {D : Set Space} {J : Set ℝ} {u v : Velocity} {p q : Pressure}
  {x y : Space} {r b ρ t : ℝ} {z : SpaceTime}

theorem open_in_top (x : Space) (t r : ℝ) : cylinder x t r ⊆ topCylinder x t r :=
  fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.le⟩

theorem top_in_box (x : Space) (t r : ℝ) : topCylinder x t r ⊆ box x t r :=
  fun _ hz ↦ ⟨ball_subset_closedBall hz.1, hz.2.1.le, hz.2.2⟩

theorem open_in_box (x : Space) (t r : ℝ) : cylinder x t r ⊆ box x t r :=
  (open_in_top _ _ _).trans (top_in_box _ _ _)

theorem quarter_in_half : Q (1 / 4) ⊆ Q (1 / 2) := by
  intro z hz
  exact ⟨ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz.1,
    by linarith [hz.2.1], hz.2.2⟩

theorem half_in_one : Q (1 / 2) ⊆ Q 1 := by
  intro z hz
  exact ⟨ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz.1,
    by linarith [hz.2.1], hz.2.2⟩

theorem quarter_inside (hz : z ∈ Q (1 / 2)) : box z.1 z.2 (1 / 4) ⊆ Q 1 := by
  intro w hw
  refine ⟨?_, by linarith [hw.2.1, hz.2.1], hw.2.2.trans_lt hz.2.2⟩
  rw [mem_ball]
  exact (dist_triangle _ z.1 _).trans_lt (by linarith [mem_closedBall.mp hw.1, mem_ball.mp hz.1])

theorem size_agree (hD : IsOpen D) (hu : EqOn v u (D ×ˢ J)) (hz : z ∈ D ×ˢ J) (r : ℝ) :
    scaledSize v r z = scaledSize u r z := by
  have hc : EqOn (curl v) (curl u) (D ×ˢ J) := by
    intro w hw
    simp only [curl, dx_congr hD hu _ hw]
  simp only [scaledSize, hu hz, hc hz, gradNorm, gradSq, dx_congr hD hu _ hz, dx_congr hD hc _ hz]

theorem restrict_solution (h : LocalSolution u p y b r) (hs : cylinder x t ρ ⊆ cylinder y b r)
    (hu : EqOn v u (cylinder x t ρ)) (hp : EqOn q p (cylinder x t ρ)) :
    LocalSolution v q x t ρ := by
  refine ⟨(h.1.mono hs).congr hu, (h.2.1.mono hs).congr hp, ?_⟩
  intro w hw
  have hm := hs hw
  obtain ⟨hd, he⟩ := h.2.2 _ hm
  have hv (i : Fin 3) : EqOn (fun z ↦ v z i) (fun z ↦ u z i) (cylinder x t ρ) :=
    fun _ hz ↦ congrArg (fun a : Space ↦ a i) (hu hz)
  constructor
  · exact (Finset.sum_congr rfl fun i _ ↦ dx_congr isOpen_ball (hv i) i hw).trans hd
  intro i
  have ht : (fun s ↦ v (w.1, s) i) =ᶠ[𝓝 w.2] (fun s ↦ u (w.1, s) i) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw.2] with s hs' using hv i ⟨hw.1, hs'⟩
  have ht' : dt (Ioo (t - ρ ^ 2) t) (fun z ↦ v z i) w =
      dt (Ioo (b - r ^ 2) b) (fun z ↦ u z i) w := by
    rw [dt, dt, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hw.2),
      derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm.2)]
    exact ht.deriv_eq
  have hL : lap (fun z ↦ v z i) w = lap (fun z ↦ u z i) w :=
    Finset.sum_congr rfl fun j _ ↦ dx_congr isOpen_ball (dx_congr isOpen_ball (hv i) j) j hw
  have hf (j : Fin 3) : EqOn (fun z ↦ v z i * v z j) (fun z ↦ u z i * u z j) (cylinder x t ρ) :=
    fun _ hz ↦ congrArg (fun a : Space ↦ a i * a j) (hu hz)
  have hh (j : Fin 3) := dx_congr isOpen_ball (hf j) j hw
  simp only [ht', hL, hh, dx_congr isOpen_ball hp i hw]
  exact he i

theorem same_mean (hp : EqOn q p (cylinder x t ρ)) {s : ℝ} (hs : s ∈ Ioo (t - ρ ^ 2) t) :
    pressureMean q x ρ s = pressureMean p x ρ s := by
  unfold pressureMean
  congr 1
  exact setIntegral_congr_fun measurableSet_ball fun _ hy ↦ hp ⟨hy, hs⟩

theorem same_size (hu : EqOn v u (cylinder x t ρ)) (hp : EqOn q p (cylinder x t ρ)) :
    localSize v q x t ρ = localSize u p x t ρ := by
  have hm : MeasurableSet (cylinder x t ρ) := measurableSet_ball.prod measurableSet_Ioo
  have he : EqOn (centered q x ρ) (centered p x ρ) (cylinder x t ρ) := by
    intro w hw
    rw [centered, centered, hp hw, same_mean hp hw.2]
  have hv := eLpNorm_congr_ae (p := 3) (hu.aeEq_restrict (μ := volume) hm)
  have hq := eLpNorm_congr_ae (p := 3 / 2) (he.aeEq_restrict (μ := volume) hm)
  unfold localSize localVelocity pressureOscillation
  unfold centered at hq
  rw [hv, hq]

end DoubleExp.Smallness
