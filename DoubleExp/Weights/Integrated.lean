module

public import DoubleExp.Weights.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # The time-integrated estimate for both choices of commutator form

Only the positive square is discarded. There are no second derivatives of V on the
right or left apart from those appearing together as the backward heat operator. This
is the form suitable for the transverse cutoff limit.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open MeasureTheory Set

structure TimeWeight (J : Set ℝ) (k k' : ℝ → ℝ) : Prop where
  nonneg : ∀ s ∈ J, 0 ≤ k s
  deriv : ∀ s ∈ J, HasDerivWithinAt k (k' s) J s
  continuous : ContinuousOn k' J

variable {J : Set ℝ} {s a b : ℝ} {k k' : ℝ → ℝ} {g : Scalar}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : SpaceTime → E}

theorem interval_closed (hab : a < b) : IntervalOK (Icc a b) :=
  ⟨ordConnected_Icc, a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩

theorem total_continuous (h : IntervalOK J) {v : Scalar} (hv : Test J v) :
    ContinuousOn (total v) J := fun _ hs ↦ (integral_time_derivative h hv hs).continuousWithinAt

theorem total_bulk_eq (m : Mode) (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hs : s ∈ J) (k k' : ℝ → ℝ) :
    total (m.bulk J g V k k') s = k' s * total (m.density J g V) s +
      k s * (total (m.exchange J g V) s - total (heatCost J g V) s / 2) := by
  rw [total_density m h hg.smooth hV hs, total_exchange m h hg hV hs, total_heatCost]
  exact integrate_bulk m h hg hV hs k k'

theorem bulk_continuous (m : Mode) (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hk : TimeWeight J k k') : ContinuousOn (total (m.bulk J g V k k')) J := by
  have hv := total_continuous h (test_density m h hg.smooth hV)
  have hc := total_continuous h (test_exchange m h hg.smooth hV)
  have ht := total_continuous h (test_heatCost h hg.smooth hV)
  have h₀ : ContinuousOn k J := fun _ hs ↦ (hk.deriv _ hs).continuousWithinAt
  exact ((hk.continuous.mul hv).add (h₀.mul (hc.sub (ht.div_const 2)))).congr
    fun _ hs ↦ total_bulk_eq m h hg hV hs k k'

theorem bulk_derivative (m : Mode) (h : IntervalOK J) (hg : Quadratic J g) (hV : Test J V)
    (hk : TimeWeight J k k') (hs : s ∈ J) :
    let f := conjugate g V
    HasDerivWithinAt (fun t ↦ k t * total (m.density J g V) t)
      (total (m.bulk J g V k k') s + k s * (square (D J g f + A J g f) s / 2)) J s := by
  have he := evolution h hg.smooth hV hs
  have hd := (hk.deriv s hs).fun_mul he
  dsimp only
  rw [integrate_bulk m h hg hV hs]
  refine HasDerivWithinAt.congr_of_mem ?_ (fun t ht ↦
    congrArg (fun u ↦ k t * u) (total_density m h hg.smooth hV ht)) hs
  convert hd using 1
  ring

/-- A compact-support inequality ready for passing to limits. The time integral includes
the entire closed interval. Neither endpoint value is changed to zero. -/
def Integrated (m : Mode) (a b : ℝ) (g : Scalar) (V : SpaceTime → E) (k k' : ℝ → ℝ) : Prop :=
  let J := Icc a b
  (∫ s in J, total (m.bulk J g V k k') s) ≤
    k b * total (m.density J g V) b - k a * total (m.density J g V) a

theorem integrated_compact (m : Mode) (hab : a < b) (hg : Quadratic (Icc a b) g)
    (hV : Test (Icc a b) V) (hk : TimeWeight (Icc a b) k k') : Integrated m a b g V k k' := by
  let J := Icc a b
  let f := conjugate g V
  let e := fun t ↦ k t * total (m.density J g V) t
  let B := total (m.bulk J g V k k')
  let e' := fun t ↦ B t + k t * (square (D J g f + A J g f) t / 2)
  have h := interval_closed hab
  have he (t) (ht : t ∈ J) : HasDerivWithinAt e (e' t) J t := bulk_derivative m h hg hV hk ht
  have hc : ContinuousOn e J := fun t ht ↦ (he t ht).continuousWithinAt
  have hd (t) (ht : t ∈ Ioo a b) : HasDerivWithinAt e (e' t) (Ioi t) t :=
    ((he t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have hi : IntegrableOn B J volume := (bulk_continuous m h hg hV hk).integrableOn_Icc
  have hle (t) (ht : t ∈ Ioo a b) : B t ≤ e' t := by
    have hsq : 0 ≤ square (D J g f + A J g f) t := integral_nonneg fun _ ↦ sq_nonneg _
    exact le_add_of_nonneg_right (mul_nonneg (hk.nonneg t (Ioo_subset_Icc_self ht))
      (div_nonneg hsq zero_le_two))
  have hb := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hc hd hi hle
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hb
  exact hb

end DoubleExp.Conj
