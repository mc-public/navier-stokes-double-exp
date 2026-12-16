module

public import DoubleExp.Growth.Tail
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A finite continuation integral on a translated terminal interval

Only a majorant is integrated in real form. The conclusion for the unknown essential
supremum is the nonnegative integral in the continuation statement, without converting
the latter to its real-valued counterpart.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Growth

open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def majorant (T b K s : ℝ) :=
  K ^ 2 * (√(exp (exp 1)) + √T * (T - b - s) ^ (-(1 / 2) : ℝ))

variable {T b K : ℝ} {u : Velocity} {p : Pressure}

theorem majorant_integrable (hb : b < T) (K : ℝ) :
    IntegrableOn (majorant T b K) (Ico 0 (T - b)) volume := by
  have hd := sub_pos.mpr hb
  have hr := intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := T - b) (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
  have hw := (hr.comp_sub_left (T - b)).symm
  rw [sub_self, sub_zero] at hw
  have hi := (intervalIntegrable_iff_integrableOn_Ico_of_le hd.le).mp hw
  have hc : IntegrableOn (fun _ : ℝ ↦ √(exp (exp 1))) (Ico 0 (T - b)) volume :=
    integrableOn_const (by simp)
  exact (hc.add (hi.const_mul (√T))).const_mul (K ^ 2)

theorem majorant_nonneg {s : ℝ} (hs : s ∈ Ico 0 (T - b)) (K : ℝ) : 0 ≤ majorant T b K s := by
  have hd := sub_pos.mpr hs.2
  unfold majorant
  positivity

theorem norm_majorized (ht : 0 < T) (hk : 0 < K)
    (h : ∀ t ∈ Ico b T, sliceNorm u ⊤ t ≤ ENNReal.ofReal (K * exp (H T t / 4)))
    {s : ℝ} (hs : s ∈ Ico 0 (T - b)) :
    sliceNorm (shift b u) ⊤ s ^ 2 ≤ ENNReal.ofReal (majorant T b K s) := by
  have he : b + s ∈ Ico b T := ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
  rw [shift_norm]
  refine (ENNReal.pow_le_pow_left (n := 2) (h _ he)).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, majorant, sub_sub]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_square_le ht he.2) (sq_nonneg K))

theorem integral_finite (ht : 0 < T) (hb : b < T) (hk : 0 < K)
    (h : ∀ t ∈ Ico b T, sliceNorm u ⊤ t ≤ ENNReal.ofReal (K * exp (H T t / 4))) :
    (∫⁻ s in Ico 0 (T - b), sliceNorm (shift b u) ⊤ s ^ 2) < ⊤ := by
  have hi := majorant_integrable hb K
  have hn : 0 ≤ᵐ[volume.restrict (Ico 0 (T - b))] majorant T b K := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs using majorant_nonneg hs K
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ico
    (fun _ hs ↦ norm_majorized ht hk h hs)) ?_
  exact (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral

theorem extend_tail (reg : Regularity) (cont : Continuation) (ht : 0 < T)
    (hs : ClassicalOn u p (Ico 0 T)) (hf : ¬ Critical u T) :
    ∃ b ∈ Ioo 0 T, ExtendsPast (shift b u) (shift b p) (T - b) := by
  obtain ⟨K, hk, hK⟩ := tail_bound reg ht hs hf
  obtain ⟨b, hb, he⟩ := tail_start ht hK
  refine ⟨b, hb, cont _ _ _ (sub_pos.mpr hb.2) (shift_classical hs ?_)
    (integral_finite ht hb.2 hk he)⟩
  intro s hm
  constructor <;> linarith [hm.1, hm.2, hb.1]

end DoubleExp.Growth
