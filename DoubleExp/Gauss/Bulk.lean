module

public import DoubleExp.Gauss.Traces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the Gaussian mass on each time slice

Adding the full outer-layer cost on the whole region gives a nonnegative quantity
at every time. This allows restriction to [1,2] without any sign assumption on E.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open Set MeasureTheory Real Conj.Cut
open scoped ENNReal

def loss (K r : ℝ) : ℝ := exp (-α r) * (101 * cost K (1 / 1000))
def gain : ℝ := 1000 * exp 3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Geometry} {r σ M s K : ℝ} {w : SpaceTime → E}

def paid (m : Geometry) (r σ K : ℝ) (w : SpaceTime → E) (p : SpaceTime) : ℝ :=
  bulk m r σ (field m r w) p + loss K r * energy w p

def budget (m : Geometry) (r σ K M : ℝ) (w : SpaceTime → E) (s : ℝ) : ℝ :=
  Conj.total (bulk m r σ (field m r w)) s + loss K r * cap r M

theorem loss_nonneg (K r : ℝ) : 0 ≤ loss K r :=
  mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (cost_nonneg _ _))

theorem gain_pos : 0 < gain := by unfold gain; positivity

theorem window_subset : Icc (1 : ℝ) 2 ⊆ times := Icc_subset_Icc (by norm_num) (by norm_num)

theorem inner_subset (m : Geometry) (hr : 100 ≤ r) : m.region (r / 2) ⊆ m.region r :=
  fun _ hx ↦ lt_trans hx (by linarith : r / 2 < r)

theorem inner_bound (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hs : s ∈ times) {x : Space} (hx : x ∈ m.region (r / 2)) :
    exp (phase m r σ (x, s)) * (z σ s / 1000 * energy w (x, s)) ≤
      bulk m r σ (field m r w) (x, s) :=
  absorb_local m hr hσ h₁ (cutoff_inner m (by linarith) hx) ⟨mem_univ _, hs⟩
    (hw.2.1 _ ⟨inner_subset m hr hx, hs⟩)

theorem paid_nonneg (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) (hs : s ∈ times)
    (x : Space) (hx : x ∈ m.region r) : 0 ≤ paid m r σ K w (x, s) := by
  unfold paid
  by_cases hi : x ∈ m.region (r / 2)
  · have hz := z_pos hσ hs
    exact add_nonneg ((mul_nonneg (exp_pos _).le
      (mul_nonneg (by positivity) (energy_nonneg _ _))).trans (inner_bound hr hσ h₁ hw hs hi))
      (mul_nonneg (loss_nonneg _ _) (energy_nonneg _ _))
  · have he := exp_le_exp.mpr (phase_outer m hr hσ hs (le_of_not_gt hi))
    have hp : (x, s) ∈ m.region r ×ˢ times := ⟨hx, hs⟩
    have ht := outer_cost m hr hσ h₁ hc hw.1 hp (hw.2.1 _ hp)
    have hm := mul_le_mul_of_nonneg_right he (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 101) (cost_nonneg K (1 / 1000)))
      (energy_nonneg w (x, s)))
    unfold loss field
    linarith only [hm, ht]

theorem window_point (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hs : s ∈ Icc (1 : ℝ) 2) (K : ℝ) (x : Space) (hx : x ∈ m.region (r / 2)) :
    m.gauss s x * energy w (x, s) ≤ gain * paid m r σ K w (x, s) := by
  have ha := inner_bound hr hσ h₁ hw (window_subset hs) hx
  have hd := phase_window m r hσ h₁ hs x
  have hg : m.gauss s x ≤ exp 3 * exp (phase m r σ (x, s)) := by
    have h := mul_le_mul_of_nonneg_left hd (exp_pos 3).le
    rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
  have hz := (window_bounds hσ h₁ hs).1
  have hn := energy_nonneg w (x, s)
  have hv := mul_le_mul_of_nonneg_right hz hn
  unfold paid
  calc
    _ ≤ exp 3 * exp (phase m r σ (x, s)) * energy w (x, s) := mul_le_mul_of_nonneg_right hg hn
    _ ≤ gain * (exp (phase m r σ (x, s)) * (z σ s / 1000 * energy w (x, s))) := by
      unfold gain
      linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (exp_pos 3).le
        (exp_pos (phase m r σ (x, s))).le)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ha.trans (le_add_of_nonneg_right (mul_nonneg (loss_nonneg _ _) hn))) gain_pos.le

theorem bulk_zero (hσ : 0 < σ) (hs : s ∈ times) (w : SpaceTime → E)
    (hc : Localization (m.region r) (cutoff m r) K) (x : Space) (hx : x ∉ m.region r) :
    bulk m r σ (field m r w) (x, s) = 0 := by
  obtain ⟨hv, hd, ht⟩ := local_zero (z := (x, s)) w (hc.outside x hx)
  rw [bulk_eq m r hσ _ (show (x, s) ∈ strip times from ⟨mem_univ _, hs⟩)]
  simp [activeGrad, gradSq, field, hv, hd, ht]

theorem paid_slice (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) (hs : s ∈ times) :
    IntegrableOn (fun x ↦ paid m r σ K w (x, s)) (m.region r) volume ∧
    (∫ x in m.region r, paid m r σ K w (x, s)) ≤ budget m r σ K M w s := by
  have hi : Integrable (fun y ↦ bulk m r σ (field m r w) (y, s)) volume :=
    (bulk_slice_limit .second time_ok isCompact_Icc (phase_quadratic m r hσ)
      (admissible hr hσ hw hc) (time_weight hσ) hs).1
  obtain ⟨hm, hb⟩ := slice_mass hr hw hs
  have hl := hm.const_mul (loss K r)
  refine ⟨hi.integrableOn.add hl, ?_⟩
  have he : (∫ x in m.region r, bulk m r σ (field m r w) (x, s)) =
      Conj.total (bulk m r σ (field m r w)) s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (bulk_zero hσ hs w hc)
  unfold paid budget
  rw [integral_add hi.integrableOn hl, he, integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (loss_nonneg _ _)) _

theorem budget_nonneg (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) (hs : s ∈ times) :
    0 ≤ budget m r σ K M w s := by
  refine le_trans ?_ (paid_slice hr hσ hw hc hs).2
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (region_open m r).measurableSet] with x hx
  exact paid_nonneg hr hσ h₁ hw hc hs x hx

theorem window_slice (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) (hs : s ∈ Icc (1 : ℝ) 2) :
    (∫⁻ y in m.region (r / 2), ENNReal.ofReal (m.gauss s y * energy w (y, s))) ≤
      ENNReal.ofReal (gain * budget m r σ K M w s) := by
  have ht := window_subset hs
  have hu := inner_subset m hr
  obtain ⟨hi, hb⟩ := paid_slice hr hσ hw hc ht
  have hpos : 0 < s := by linarith [hs.1]
  have hg := (weighted_integrable hr hw ht hpos (energy_continuous hw ht)
    (fun _ ↦ energy_nonneg _ _) (fun _ ↦ le_rfl)).mono_set hu
  have hn : 0 ≤ᵐ[volume.restrict (m.region r)] (fun y ↦ paid m r σ K w (y, s)) := by
    filter_upwards [ae_restrict_mem (region_open m r).measurableSet] with x hx
    exact paid_nonneg hr hσ h₁ hw hc ht x hx
  rw [← ofReal_integral_eq_lintegral_ofReal hg
    (ae_of_all _ fun _ ↦ mul_nonneg (exp_pos _).le (energy_nonneg _ _))]
  apply ENNReal.ofReal_le_ofReal
  refine (setIntegral_mono_on hg ((hi.mono_set hu).const_mul gain)
    (region_open m _).measurableSet (window_point hr hσ h₁ hw hs K)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set (s := m.region (r / 2)) hi hn
      (ae_of_all _ fun _ hx ↦ hu hx)).trans hb) gain_pos.le

end DoubleExp.Gauss
