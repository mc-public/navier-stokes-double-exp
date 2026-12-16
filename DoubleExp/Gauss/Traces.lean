module

public import DoubleExp.Gauss.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both endpoint estimates for the normalized decaying weight

At the final time the potential is exactly zero. At the initial time only the positive
gradient term in E is discarded. The weight on the original trace is not removed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open MeasureTheory Real Set Conj.Cut
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Geometry} {r σ M s K : ℝ} {w : SpaceTime → E}

def endpoint (m : Geometry) (r σ : ℝ) (w : SpaceTime → E) (s : ℝ) : ℝ :=
  multiplier σ s * Conj.total (density m r σ (field m r w)) s

def initial (m : Geometry) (r σ : ℝ) (w : SpaceTime → E) : ℝ :=
  ∫ y in m.region r, m.gauss σ y * ‖w (y, 0)‖ ^ 2

theorem initial_time : (0 : ℝ) ∈ times := left_mem_Icc.mpr (by norm_num)
theorem final_time : (100 : ℝ) ∈ times := right_mem_Icc.mpr (by norm_num)

theorem gauss_continuous (m : Geometry) (s : ℝ) : Continuous (m.gauss s) := by
  have h : Continuous m.radius := by
    cases m with
    | axial => exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.abs
    | radial => exact continuous_norm
  exact Real.continuous_exp.comp ((h.pow 2).neg.div_const (4 * s))

theorem gauss_le (m : Geometry) (hs : 0 < s) (x : Space) : m.gauss s x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

theorem weighted_integrable (hr : 100 ≤ r) (hw : GaussianInput m r M w)
    (hs : s ∈ times) {t : ℝ} (ht : 0 < t) {v : Space → ℝ}
    (hc : ContinuousOn v (m.region r)) (hn : ∀ x, 0 ≤ v x)
    (he : ∀ x, v x ≤ energy w (x, s)) :
    IntegrableOn (fun x ↦ m.gauss t x * v x) (m.region r) volume := by
  have hm := ((gauss_continuous m t).continuousOn.mul hc).aestronglyMeasurable
    (μ := volume) (region_open m r).measurableSet
  refine (slice_mass hr hw hs).1.mono' hm (ae_of_all _ fun x ↦ ?_)
  change ‖m.gauss t x * v x‖ ≤ _
  have hg : 0 ≤ m.gauss t x := (exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (hn x))]
  exact (mul_le_of_le_one_left (hn x) (gauss_le m ht x)).trans (he x)

theorem initial_integrable (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w) :
    IntegrableOn (fun x ↦ m.gauss σ x * ‖w (x, 0)‖ ^ 2) (m.region r) volume := by
  have hc : ContinuousOn (fun y ↦ w (y, 0)) (m.region r) := hw.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hy ↦ ⟨hy, initial_time⟩)
  exact weighted_integrable hr hw initial_time hσ (hc.norm.pow 2) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ le_add_of_nonneg_right (gradSq_nonneg _ _))

omit [InnerProductSpace ℝ E] in
theorem initial_nonneg (m : Geometry) (r σ : ℝ) (w : SpaceTime → E) :
    0 ≤ initial m r σ w := integral_nonneg fun _ ↦ mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem initial_trace (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w) :
    ENNReal.ofReal (initial m r σ w) = gaussianTrace m r σ w :=
  ofReal_integral_eq_lintegral_ofReal (initial_integrable hr hσ hw)
    (ae_of_all _ fun _ ↦ mul_nonneg (exp_pos _).le (sq_nonneg _))

theorem endpoint_integral (hr : 100 ≤ r) (hσ : 0 < σ) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) (hs : s ∈ times) :
    IntegrableOn (fun x ↦ multiplier σ s * density m r σ (field m r w) (x, s))
        (m.region r) volume ∧
    endpoint m r σ w s = ∫ x in m.region r,
      multiplier σ s * density m r σ (field m r w) (x, s) := by
  have hi := (density_limit .second time_ok (phase_quadratic m r hσ)
    (admissible hr hσ hw hc) hs).1
  refine ⟨(hi.const_mul _).integrableOn, ?_⟩
  rw [endpoint, Conj.total, integral_const_mul]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  obtain ⟨hv, hd, _⟩ := local_zero (z := (x, s)) w (hc.outside _ hx)
  simp [density, Conj.Mode.density, field, gradSq, hv, hd]

theorem final_point (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) {x : Space} (hx : x ∈ m.region r) :
    multiplier σ 100 * density m r σ (field m r w) (x, 100) ≤
      404 * K ^ 2 * exp (-α r) * energy w (x, 100) := by
  have hq : (x, (100 : ℝ)) ∈ strip times := ⟨mem_univ _, final_time⟩
  have hd := local_grad hc (region_open m r) hw.1 (show (x, (100 : ℝ)) ∈ m.region r ×ˢ times from
    ⟨hx, final_time⟩)
  have hm : multiplier σ 100 ≤ 202 := by
    linarith [(multiplier_bounds hσ final_time).2, z_le σ final_time, Z_le h₁]
  rw [density_eq m r hσ _ hq, potential_final, zero_div, zero_mul, add_zero, ← mul_assoc]
  have he := mul_le_mul hm (exp_le_exp.mpr (phase_final m r hσ x)) (exp_pos _).le (by norm_num)
  refine (mul_le_mul he hd (gradSq_nonneg _ _) (by positivity)).trans_eq ?_
  ring

theorem final_bound (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    endpoint m r σ w 100 ≤ 404 * K ^ 2 * exp (-α r) * cap r M := by
  obtain ⟨hi, he⟩ := endpoint_integral hr hσ hw hc final_time
  obtain ⟨hm, hb⟩ := slice_mass hr hw final_time
  rw [he]
  refine (setIntegral_mono_on hi (hm.const_mul _) (region_open m r).measurableSet
    (fun _ hx ↦ final_point hσ h₁ hw hc hx)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem initial_coefficient (r : ℝ) (hσ : 0 < σ) :
    -(multiplier σ 0 * (potential r σ 0 / 2)) ≤ α r := by
  obtain ⟨hl, hu⟩ := multiplier_bounds hσ initial_time
  have ha := alpha_nonneg r
  have hz := z_pos hσ initial_time
  have hb := mul_nonneg hl (div_nonneg ha (Z_pos hσ).le)
  have he := mul_le_mul_of_nonneg_right hu (div_nonneg ha hz.le)
  rw [mul_assoc, mul_div_cancel₀ _ hz.ne'] at he
  rw [potential]
  linarith only [he, hb]

theorem initial_point (m : Geometry) (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1)
    (w : SpaceTime → E) (x : Space) :
    -(multiplier σ 0 * density m r σ (field m r w) (x, 0)) ≤
      exp (r ^ 2 * log (exp 1 / σ)) * (m.gauss σ x * ‖w (x, 0)‖ ^ 2) := by
  let V := field m r w
  let p : SpaceTime := (x, 0)
  have hp : p ∈ strip times := ⟨mem_univ _, initial_time⟩
  have hu : ‖V p‖ ^ 2 ≤ ‖w p‖ ^ 2 := by
    change ‖cutoff m r x • w p‖ ^ 2 ≤ _
    rw [norm_smul_of_nonneg (cutoff_mem m r x).1]
    exact pow_le_pow_left₀ (mul_nonneg (cutoff_mem m r x).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _)
      (cutoff_mem m r x).2) 2
  have he := mul_le_mul (initial_trace_bound m hr hσ h₁ x) hu (sq_nonneg _)
    (mul_nonneg (exp_pos _).le (exp_pos _).le)
  rw [mul_assoc (exp _) (m.gauss _ _)] at he
  refine le_trans ?_ he
  rw [density_eq m r hσ V hp]
  have hq := mul_nonneg (mul_nonneg (multiplier_bounds hσ initial_time).1
    (exp_pos (phase m r σ p)).le) (gradSq_nonneg V p)
  have hd := mul_le_mul_of_nonneg_right (initial_coefficient r hσ)
    (mul_nonneg (exp_pos (phase m r σ p)).le (sq_nonneg ‖V p‖))
  change -(multiplier σ 0 * (exp (phase m r σ p) *
    (gradSq V p + potential r σ 0 / 2 * ‖V p‖ ^ 2))) ≤ α r * exp (phase m r σ p) * ‖V p‖ ^ 2
  linarith only [hq, hd]

theorem initial_bound (hr : 100 ≤ r) (hσ : 0 < σ) (h₁ : σ ≤ 1) (hw : GaussianInput m r M w)
    (hc : Localization (m.region r) (cutoff m r) K) :
    -endpoint m r σ w 0 ≤ exp (r ^ 2 * log (exp 1 / σ)) * initial m r σ w := by
  obtain ⟨hi, he⟩ := endpoint_integral hr hσ hw hc initial_time
  rw [he, ← integral_neg, initial, ← integral_const_mul]
  exact setIntegral_mono_on hi.neg ((initial_integrable hr hσ hw).const_mul _)
    (region_open m r).measurableSet (fun x _ ↦ initial_point m hr hσ h₁ w x)

end DoubleExp.Gauss
