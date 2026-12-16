module

public import PoolProbe.GradientAbsorb
import Mathlib.Tactic.NormNum

/-! # Lemma 2.1 with the original quantifiers, scale and top-face condition -/

public section
namespace DoubleExp.Pool

open Smallness Metric
open scoped ENNReal

theorem center_estimate : CenterEstimate := by
  obtain ⟨ε, C, hε, hc, test⟩ := HeatKernel.four_terms
  refine ⟨ε, C, hε, hc, ?_⟩
  intro u p h hy
  let E := (localSize u p 0 0 1).toReal
  have he : E ≤ ε := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans_eq
    (ENNReal.toReal_ofReal hε.le)
  have hE : ENNReal.ofReal E = localSize u p 0 0 1 :=
    ENNReal.ofReal_toReal (hy.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : SmoothToTop u p 0 0 1 := ⟨h.velocity.contDiffOn, h.pressure.contDiffOn⟩
  apply Smallness.top zero_lt_one hs _ (mem_ball_self (by norm_num))
  intro z hz
  exact (ENNReal.ofReal_le_ofReal (test h ENNReal.toReal_nonneg he hE.ge z hz)).trans_eq
    (by rw [ENNReal.ofReal_mul hc.le, hE])

theorem local_smallness : LocalSmallness := of_center center_estimate

end DoubleExp.Pool
