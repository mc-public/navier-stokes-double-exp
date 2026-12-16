module

public import PoolProbe.CenterSeries
public import PoolProbe.CenterRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear pointwise velocity estimate on the open half cylinder

The estimate at the top center is used only on smooth auxiliary models.
To obtain the uniform velocity bound for an open-cylinder solution, extend
on a closed quarter cylinder strictly inside the given domain and rescale.
-/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Scale
open scoped ENNReal

theorem three_components {x : Space} {B₀ : ℝ} (h : ∀ i, ‖x i‖ ≤ B₀) : ‖x‖ ≤ 3 * B₀ := by
  calc
    ‖x‖ = ‖∑ i, x i • (EuclideanSpace.single i 1 : Space)‖ := by rw [← Spatial.expand]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B₀)
        (fun i _ ↦ ?_)).trans_eq ?_)
      · rw [norm_smul, show ‖(EuclideanSpace.single i 1 : Space)‖ = 1 by
          simp [EuclideanSpace.single], mul_one]
        exact h i
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

theorem center_speed : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ‖u 0‖ ≤ C * E := by
  obtain ⟨θ, ε, M, hd⟩ := heat_scale_decay
  obtain ⟨A, hA, ha⟩ := center_principal hd
  obtain ⟨D, hD, hd'⟩ := center_rims
  refine ⟨ε, 3 * (3 * A + D), hd.threshold, hd.unit, by positivity, ?_⟩
  intro u p E hc hn he hy
  have h := hc.control hn (he.trans hd.unit) hy
  rw [mul_assoc]
  apply three_components
  intro i
  have hs : ‖∑ j, conv (lag (dKernel j)) (timeWindow (fullPrincipal u (atUnit p) i j)) 0‖ ≤
      3 * (A * E) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ ↦ ha hc hn he hy i j)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  change ‖u (0, 0) i‖ ≤ _
  rw [full_representation h.toCore i, add_assoc]
  exact (norm_add_le _ _).trans ((add_le_add hs (hd' h i)).trans_eq (by ring))

theorem speed_model {u : Velocity} {p : Pressure} {z : SpaceTime}
    (hs : LocalSolution u p 0 0 1) (hz : z ∈ Q (1 / 2)) :
    ∃ v q, Core v q ∧ localSize v q 0 0 1 = localSize u p z.1 z.2 (1 / 4) ∧
      ‖v 0‖ = 1 / 4 * ‖u z‖ := by
  obtain ⟨v, hv, hv'⟩ := extension hs.1 hz
  obtain ⟨q, hq, hq'⟩ := extension hs.2.1 hz
  have hi := open_in_box z.1 z.2 (1 / 4)
  have hsol := restrict_solution hs (hi.trans (quarter_inside hz)) (hv'.mono hi) (hq'.mono hi)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨velocity z.1 z.2 (1 / 4) v, pressure z.1 z.2 (1 / 4) q,
    ⟨scaled_smooth hv _ _ _ _, scaled_smooth hq _ _ _ _, unit_solution hr hsol⟩, ?_, ?_⟩
  · rw [unit_size _ _ _ _ hr, same_size (hv'.mono hi) (hq'.mono hi)]
  · have ht : z ∈ box z.1 z.2 (1 / 4) :=
      ⟨mem_closedBall_self hr.le, sub_le_self _ (sq_nonneg _), le_rfl⟩
    have he : Scale.image z.1 z.2 (1 / 4) 0 = z := by simp [Scale.image, Parabolic.point, clock]
    change ‖(1 / 4 : ℝ) • v (Scale.image z.1 z.2 (1 / 4) 0)‖ = _
    rw [he, hv' ht, norm_smul, Real.norm_of_nonneg hr.le]

theorem half_speed : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, LocalSolution u p 0 0 1 → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ z ∈ Q (1 / 2), ‖u z‖ ≤ C * E := by
  obtain ⟨ε, C, hε, _, hc, test⟩ := center_speed
  have hk := shiftCost_pos
  refine ⟨min 1 (ε / shiftCost), 4 * C * shiftCost, by positivity, min_le_left _ _,
    by positivity, ?_⟩
  intro u p E hs hn he hy z hz
  obtain ⟨v, q, h, hY, hv⟩ := speed_model hs hz
  have hb : shiftCost * E ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (he.trans (min_le_right _ _))
  have hsize : localSize v q 0 0 1 ≤ ENNReal.ofReal (shiftCost * E) := by
    rw [hY, ENNReal.ofReal_mul hk.le]
    exact (quarter_size u p hz).trans (mul_le_mul_right hy _)
  have hu := test h (by positivity) hb hsize
  rw [hv] at hu
  linarith only [hu]

theorem local_speed : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ), 0 < r → LocalSolution u p y b r →
      localSize u p y b r ≤ ENNReal.ofReal ε → ∀ z ∈ cylinder y b (r / 2),
        ENNReal.ofReal (r * ‖u z‖) ≤ ENNReal.ofReal C * localSize u p y b r := by
  obtain ⟨ε, C, hε, _, hc, test⟩ := half_speed
  refine ⟨ε, C, hε, hc, ?_⟩
  intro u p y b r hr hs hy z hz
  let E := (localSize u p y b r).toReal
  have ht := (hy.trans_lt ENNReal.ofReal_lt_top).ne
  have he : E ≤ ε := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans_eq
    (ENNReal.toReal_ofReal hε.le)
  have hE : ENNReal.ofReal E = localSize u p y b r := ENNReal.ofReal_toReal ht
  have hi : z ∈ cylinder y b (1 / 2 * r) := by rwa [show (1 : ℝ) / 2 * r = r / 2 by ring]
  obtain ⟨w, hw, hw'⟩ := inverse_point hr hi
  have hsize := (unit_size u p y b hr).trans hE.symm
  have hu := test (unit_solution hr hs) ENNReal.toReal_nonneg he hsize.le w hw
  change ‖r • u (Scale.image y b r w)‖ ≤ _ at hu
  rw [hw', norm_smul, Real.norm_of_nonneg hr.le] at hu
  exact (ENNReal.ofReal_le_ofReal hu).trans_eq (by rw [ENNReal.ofReal_mul hc.le, hE])

end DoubleExp.Pool.HeatKernel
