module

public import DoubleExp.Gauss.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time integration and the two endpoint contributions in Lemma 4.2 -/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open MeasureTheory Set Real Conj.Cut
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Geometry} {r σ K M : ℝ} {w : SpaceTime → E}

def expenses (K : ℝ) : ℝ := 404 * K ^ 2 + 100 * 101 * cost K (1 / 1000)

theorem expenses_nonneg (K : ℝ) : 0 ≤ expenses K := by
  have h := cost_nonneg K (1 / 1000)
  unfold expenses
  positivity

theorem time_integral (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    IntegrableOn (budget m r σ K M w) times volume ∧
    (∫ s in times, budget m r σ K M w s) ≤
      endpoint m r σ w 100 - endpoint m r σ w 0 + 100 * (loss K r * cap r M) := by
  have ht : (0 : ℝ) < 100 := by norm_num
  have ha := admissible hr hσ hw hc
  have hg := phase_quadratic m r hσ
  have hk := time_weight hσ
  have hi : IntegrableOn (Conj.total (bulk m r σ (field m r w))) times volume :=
    (bulk_limit .second ht hg ha hk).1
  have hcost : IntegrableOn (fun _ ↦ loss K r * cap r M) times volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have he : (∫ s in times, Conj.total (bulk m r σ (field m r w)) s) ≤
      endpoint m r σ w 100 - endpoint m r σ w 0 := integrated .second ht hg ha hk
  refine ⟨hi.add hcost, ?_⟩
  have hv : volume.real times = 100 := by rw [times, volume_real_Icc_of_le ht.le, sub_zero]
  unfold budget
  rw [integral_add hi hcost, setIntegral_const, hv, smul_eq_mul]
  exact add_le_add_left he _

theorem bulk_lintegral (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    gaussianBulk m r w ≤ ENNReal.ofReal (gain * ∫ s in times, budget m r σ K M w s) := by
  have hi := (time_integral hr hσ hw hc).1.const_mul gain
  have hm : MeasurableSet times := measurableSet_Icc
  have hn : 0 ≤ᵐ[volume.restrict times] (fun s ↦ gain * budget m r σ K M w s) := by
    filter_upwards [ae_restrict_mem hm] with s hs
    exact mul_nonneg gain_pos.le (budget_nonneg hr hσ h₁ hw hc hs)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans ?_ (lintegral_mono_set window_subset)
  exact setLIntegral_mono' measurableSet_Icc (fun _ hs ↦ window_slice hr hσ h₁ hw hc hs)

theorem combined (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    (∫ s in times, budget m r σ K M w s) ≤ expenses K * exp (-α r) * cap r M +
      exp (r ^ 2 * log (exp 1 / σ)) * initial m r σ w := by
  refine (time_integral hr hσ hw hc).2.trans ?_
  unfold expenses loss
  linarith only [final_bound hr hσ h₁ hw hc, initial_bound hr hσ h₁ hw hc]

end DoubleExp.Gauss
