module

public import PoolProbe.VelocityRimL1
public import PoolProbe.HeatEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pointwise linear error in the first velocity representation -/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness MeasureTheory

theorem first_remainder : ∃ D : ℝ, 0 < D ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ i, ∀ {x : Space} {t : ℝ}, x ∈ closedBall 0 (1 / 2) →
    t ∈ Icc (-(1 / 4) : ℝ) 0 → ‖u (x, t) i - principal u p i (x, t)‖ ≤ D * E := by
  obtain ⟨K, hK, hfar⟩ := remote_rims
  obtain ⟨L, hL, hL1⟩ := rim_lone
  obtain ⟨R, hR, hreg⟩ := regular_potential_linear
  refine ⟨4 * K * L + R, by positivity, ?_⟩
  intro u p E h i x t hx ht
  have hax : x ∈ closedBall 0 (5 / 8) := closedBall_subset_closedBall (by norm_num) hx
  have hat : t ∈ Icc (-(25 / 64) : ℝ) 0 := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨hf, hg⟩ := hfar (u := u) (p := p) hx ht.1 i
  obtain ⟨hf', hg'⟩ := hL1 h i
  have hf'' (j : Fin 3) := (hf j (hf' j).1).trans (mul_le_mul_of_nonneg_left (hf' j).2 hK.le)
  have hg'' := (hg hg'.1).trans (mul_le_mul_of_nonneg_left hg'.2 hK.le)
  have hr := hreg h i (by linarith [ht.1]) ht.2 x
  have he := first_pieces h.toCore i hax hat
  let v := ∑ j, conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) (x, t)
  let w := conv (lag kernel) (timeWindow (rimSource u p i)) (x, t)
  let q := conv (lag kernel) (timeWindow (regularSource p i)) (x, t)
  have heq : u (x, t) i - principal u p i (x, t) = v + w + q := by
    calc
      u (x, t) i - principal u p i (x, t) =
          principal u p i (x, t) + v + w + q - principal u p i (x, t) :=
        congrArg (· - principal u p i (x, t)) he
      _ = _ := by ring
  have hs : ‖v‖ ≤ 3 * (K * (L * E)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hf'' j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hs hg'')) hr).trans_eq (by ring))

end DoubleExp.Pool.HeatKernel
