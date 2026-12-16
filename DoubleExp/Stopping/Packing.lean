module

public import DoubleExp.Stopping.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packing of bad unit cylinders

The estimates on the integral of the actual density are explicit parameters here.
This lemma uses no monotonicity of reverse times and no bound on the transverse drift.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Stopping

open Set MeasureTheory Metric Real
open scoped ENNReal

def unit (z : SpaceTime) := cylinder z.1 (-z.2) 1
def full := strip (Icc (-2) 0)
def amount (u : Velocity) (p : Pressure) (z : SpaceTime) := ENNReal.ofReal (density u p z)

def BadMass (u : Velocity) (p : Pressure) (ε : ℝ) :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Space, Bad u s x → ENNReal.ofReal ε < cylinderMass u p x (-s) 1

def TotalMass (A D : ℝ) (u : Velocity) (p : Pressure) :=
  (∫⁻ z in full, amount u p z) ≤ ENNReal.ofReal (D * A ^ 3)

variable {A D ε : ℝ} {p : Pressure} {u : Velocity} {F : Finset SpaceTime} {z w : SpaceTime}

theorem unit_measurable (z : SpaceTime) : MeasurableSet (unit z) :=
  measurableSet_ball.prod measurableSet_Ioo

theorem unit_subset (hz : z.2 ∈ Icc 0 1) : unit z ⊆ full := by
  intro y hy
  obtain ⟨h₁, h₂⟩ := hy.2
  exact ⟨mem_univ _, by linarith [hz.2], by linarith [hz.1]⟩

theorem unit_disjoint (h : separated z w) : Disjoint (unit z) (unit w) := by
  apply disjoint_left.mpr
  intro y hz hw
  have h₁ := mem_ball.mp hz.1
  have h₂ := mem_ball.mp hw.1
  have hd : dist z.1 w.1 < 2 := by
    linarith only [dist_triangle z.1 y.1 w.1, dist_comm z.1 y.1, h₁, h₂]
  have he : |z.1 0 - w.1 0| ≤ dist z.1 w.1 := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (z.1 - w.1) 0
  unfold separated at h
  linarith only [h, he, hd]

theorem Family.lower (hf : Family u F) (hb : BadMass u p ε) :
    ENNReal.ofReal ((F.card : ℝ) * ε) ≤ ∫⁻ y in full, amount u p y := by
  have hd : (F : Set SpaceTime).PairwiseDisjoint unit :=
    fun _ hz _ hw hn ↦ unit_disjoint (hf.apart hz hw hn)
  have hu : (⋃ z ∈ F, unit z) ⊆ full := iUnion₂_subset fun z hz ↦ unit_subset (hf.valid z hz).1
  refine le_trans ?_ (lintegral_mono_set hu)
  rw [lintegral_biUnion_finset hd (fun z _ ↦ unit_measurable z),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hs, hv⟩ := hf.valid z hz
  have he := hb z.2 hs z.1 hv
  simpa only [cylinderMass, one_pow, ENNReal.ofReal_one, div_one, unit, amount] using he.le

theorem packing (ha : 2 ≤ A) (hd : 0 < D) (he : 0 < ε) (hb : BadMass u p ε)
    (ht : TotalMass A D u p) : Packing u (limit A (D / ε)) := by
  intro F hf
  have hp : 0 < A := by linarith
  have hc := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D * A ^ 3)).mp
    ((hf.lower hb).trans ht)
  have hu : (F.card : ℝ) ≤ D / ε * A ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    exact hc
  exact Nat.cast_le.mp (hu.trans (Nat.le_ceil _))

theorem stop_of_bounds (ha : 4 ≤ A) (hd : 0 < D) (he : 0 < ε) (hc : D / ε ≤ A)
    (data : OneScale A u p) (hb : BadMass u p ε) (ht : TotalMass A D u p) :
    ∃ P : Stop, P.Valid A u ∧ P.Placed A (D / ε) :=
  choose_stop ha (div_pos hd he) hc data (packing (by linarith) hd he hb ht)

end DoubleExp.Stopping
