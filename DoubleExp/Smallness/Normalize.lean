module

public import DoubleExp.Smallness.Center
public import DoubleExp.Energy.Flux
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized local data with a genuine pressure gauge

The fields are auxiliary smooth representatives. On them the mean over the unit
ball is a smooth function of time by differentiation of a parameter integral.
Subtracting it changes neither the equation nor any smaller pressure oscillation.
The unit budget is the sum of two norms, not the sum of their powers.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Conj Conj.Cut Energy
open scoped ENNReal

def B (r : ℝ) := ball (0 : Space) r
def atUnit (f : Pressure) := centered f 0 1

structure Controlled (E : ℝ) (u : Velocity) (p : Pressure) : Prop extends Core u p where
  nonneg : 0 ≤ E
  small : E ≤ 1
  speed_bound : eLpNorm u 3 (volume.restrict (Q 1)) ≤ ENNReal.ofReal E
  pressure_bound : eLpNorm p (3 / 2) (volume.restrict (Q 1)) ≤ ENNReal.ofReal E

variable {u : Velocity} {p : Pressure} {E : ℝ} {z : SpaceTime}

theorem Core.vel (h : Core u p) : Smooth univ u := h.velocity.contDiffOn
theorem Core.pres (h : Core u p) : Smooth univ p := h.pressure.contDiffOn

theorem Core.mean_smooth (h : Core u p) : ContDiff ℝ (⊤ : ℕ∞) (pressureMean p 0 1) := by
  let F := fun t x ↦ p (x, t)
  have hs : ContDiff ℝ (⊤ : ℕ∞) F.uncurry := h.pressure.comp (contDiff_snd.prodMk contDiff_fst)
  have hi := hs.parametric_integral (isCompact_closedBall 0 1)
    (ball_subset_closedBall (x := (0 : Space)) (ε := 1)) (μ := volume) measure_ball_lt_top.ne
  exact hi.div_const _

theorem gauge_dx (p : Pressure) (c : ℝ → ℝ) (i : Fin 3) (z : SpaceTime) :
    dx i (gauge p c) z = dx i p z := by
  simp only [dx, gauge, fderiv_sub_const]

theorem Core.normalize (h : Core u p) : Core u (atUnit p) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (atUnit p) := h.pressure.sub (h.mean_smooth.comp contDiff_snd)
  refine ⟨h.velocity, hp, h.solves.1, hp.contDiffOn, ?_⟩
  intro z hz
  obtain ⟨hd, he⟩ := h.solves.2.2 z hz
  refine ⟨hd, fun i ↦ ?_⟩
  rw [show dx i (atUnit p) z = dx i p z from gauge_dx p (pressureMean p 0 1) i z]
  exact he i

theorem Core.oscillation (h : Core u p) (x : Space) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    pressureOscillation (atUnit p) x t r = pressureOscillation p x t r := by
  have hp := h.normalize.pressure.continuous.continuousOn.integrableOn_compact
    ((isCompact_closedBall x r).prod (isCompact_Icc (a := t - r ^ 2) (b := t))) (μ := volume)
  have hi : IntegrableOn (gauge p (pressureMean p 0 1)) (cylinder x t r) volume :=
    hp.mono_set (open_in_box _ _ _)
  unfold pressureOscillation
  exact congrArg (_ * ·) (eLpNorm_congr_ae (gauge_cancel hr hi).symm)

theorem Core.control (h : Core u p) (hn : 0 ≤ E) (hs : E ≤ 1)
    (hy : localSize u p 0 0 1 ≤ ENNReal.ofReal E) : Controlled E u (atUnit p) := by
  rw [localSize, unit_velocity, unit_oscillation] at hy
  exact ⟨h.normalize, hn, hs, le_self_add.trans hy, le_add_self.trans hy⟩

theorem Core.momentum (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    dt univ (component u i) z - lap (component u i) z + advect u (component u i) z + dx i p z =
      0 := by
  obtain ⟨hd, he⟩ := h.solves.2.2 _ hz
  have ht : dt (times 1) (component u i) z = dt univ (component u i) z := by
    rw [dt, dt, times, derivWithin_univ, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz.2)]
  rw [← ht, ← flux_eq_advect i h.vel (show z ∈ strip univ from ⟨mem_univ _, mem_univ _⟩) hd]
  exact he i

theorem Core.pointwise (h : Core u p) (hz : z ∈ Q 1) :
    dt univ (speed u) z + 2 * gradSq u z = lap (speed u) z - advect u (Energy.head u p) z := by
  have hm : z ∈ strip univ := ⟨mem_univ _, mem_univ _⟩
  rw [speed_dt univ_interval h.vel hm, speed_lap univ_interval h.vel hm,
    head_advect h.vel h.pres hm, speed_advect h.vel hm]
  have he (i : Fin 3) : 2 * component u i z * dt univ (component u i) z =
      2 * component u i z * lap (component u i) z -
      2 * component u i z * advect u (component u i) z - 2 * (component u i z * dx i p z) := by
    linarith only [congrArg (fun r ↦ 2 * component u i z * r) (h.momentum hz i)]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, advect]
  ring

end DoubleExp.Smallness
