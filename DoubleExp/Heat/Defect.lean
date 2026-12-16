module

public import DoubleExp.Heat.Equation
public import DoubleExp.Analysis.Slices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform L² smallness of the comparison error

The truncation index may depend on the qualitative norms of the particular solution.
It is chosen once for all radii. The quantitative L³ and weighted L⁶ estimates have
constants independent of that index.
-/

public section
noncomputable section
namespace DoubleExp.Heat

open MeasureTheory Set Filter Conj Conj.Cut Spatial
open scoped Topology ENNReal

variable {f : Space → Space} {K : ℝ} {a b t : ℝ} {u : Velocity}

theorem direction_bound (hab : a < b) (hu : SmoothL2 u (Icc a b)) (ht : t ∈ Icc a b) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ i, eLpNorm (diff i (fun x ↦ u (x, t))) 2 volume ≤ L := by
  obtain ⟨L, hl, h⟩ := jet_uniform hab hu 1
  refine ⟨L, hl, fun i ↦ le_trans ?_ (h t ht)⟩
  have hc := (diff_smooth (smooth_slice hu.1 ht) i).continuous
  exact eLpNorm_mono hc.aestronglyMeasurable (partial_le_jet hab hu.1 ht i)

theorem defect_bound (hf : ContDiff ℝ (⊤ : ℕ∞) f) {L : ℝ≥0∞}
    (hl : ∀ i, eLpNorm (diff i f) 2 volume ≤ L) (hk : 0 < K)
    (hb : ∀ n i y, |rim n i y| ≤ K * factor n * gaussian y) (n : ℕ) (r : ℝ) :
    sliceNorm (defect n f) 2 r ≤ ENNReal.ofReal (K * factor n) * (3 * L) := by
  let F := fun i ↦ average (rim n i) (diff i f) r
  have he (i : Fin 3) : eLpNorm (F i) 2 volume ≤ ENNReal.ofReal (K * factor n) * L := by
    have hi := average_bound gaussian_prob (rim_smooth n i).continuous
      (mul_pos hk (factor_pos n)).le (hb n i) (diff_smooth hf i).continuous r (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat] at hi
    exact hi.trans (mul_le_mul_right (hl i) _)
  have heq : (fun x ↦ defect n f (x, r)) = ∑ i, F i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [sliceNorm, heq]
  refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum (fun i _ ↦ he i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_left_comm]

theorem defect_small (hab : a < b) (hu : SmoothL2 u (Icc a b)) (ht : t ∈ Icc a b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, sliceNorm (defect n (fun x ↦ u (x, t))) 2 r ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hk, hb⟩ := rim_bound
  obtain ⟨L, hl, h⟩ := direction_bound hab hu ht
  have hi := error_limit K (ENNReal.mul_ne_top (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hl.ne)
  filter_upwards [hi.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with n hn
  exact fun r ↦ (defect_bound (smooth_slice hu.1 ht) h hk hb n r).trans hn.le

end DoubleExp.Heat
