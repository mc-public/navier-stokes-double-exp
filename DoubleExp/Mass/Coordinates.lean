module

public import DoubleExp.Lower.Theorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical time zero in the translated slab of Proposition 1.3

Only space is translated. The common time interval is unchanged and the velocity
and its actual curl are translated by the same map. No estimate on the other two
coordinates of the stopping point is used.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Mass

open Set MeasureTheory Real
open scoped ENNReal

def times := Icc (-2 : ℝ) 0
def region (L : ℝ) := slab 0 L
def origin (P : Stop) := P.x + EuclideanSpace.single 0 4
def shifted (P : Stop) (u : Velocity) (z : SpaceTime) := u (origin P + z.1, z.2)

structure Clear (L : ℝ) (v : Velocity) : Prop where
  smooth : Conj.Smooth times v
  control : ∀ y ∈ region L, scaledSize v 1 (y, 0) ≤ 1

variable {P : Stop} {u v : Velocity} {p : Pressure} {L A : ℝ} {y : Space}

theorem times_ok : Conj.IntervalOK times := Conj.interval_closed (by norm_num)
theorem final_time : (0 : ℝ) ∈ times := right_mem_Icc.mpr (by norm_num)
theorem at_zero (y : Space) : (y, (0 : ℝ)) ∈ strip times := ⟨mem_univ _, final_time⟩
theorem region_measurable (L : ℝ) : MeasurableSet (region L) := Restart.slab_measurable _ _

theorem width_ge (hA : 2 ≤ A) : 32 ≤ slabWidth A := by
  refine le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ 5) ?_
  exact (pow_le_pow_left₀ (by norm_num) hA 5).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ A) (show 5 ≤ F₀ by decide))

theorem origin_first (P : Stop) (y : Space) : (origin P + y) 0 = P.x 0 + 4 + y 0 := by
  simp [origin, EuclideanSpace.single]

theorem origin_join (P : Stop) (z : ℝ) (ξ : Transverse) :
    origin P + join z ξ = P.x + join (4 + z) ξ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [origin, join, EuclideanSpace.single, add_assoc]

theorem shifted_dx (P : Stop) (u : Velocity) (i : Fin 3) (z : SpaceTime) :
    dx i (shifted P u) z = dx i u (origin P + z.1, z.2) := by
  have he := fderiv_comp_add_left (𝕜 := ℝ) (f := fun x ↦ u (x, z.2)) (x := z.1) (origin P)
  exact congrArg (fun M : Space →L[ℝ] Space ↦ M (EuclideanSpace.single i 1)) he

theorem shifted_curl (P : Stop) (u : Velocity) : curl (shifted P u) = shifted P (curl u) := by
  funext z
  change curl (shifted P u) z = curl u (origin P + z.1, z.2)
  simp only [curl, shifted_dx]

theorem shifted_size (P : Stop) (u : Velocity) (z : SpaceTime) :
    scaledSize (shifted P u) 1 z = scaledSize u 1 (origin P + z.1, z.2) := by
  simp only [scaledSize, gradNorm, gradSq, shifted_curl, shifted_dx]
  rfl

theorem shifted_clear (data : OneScale A u p) (hP : P.Valid A u) :
    Clear (slabWidth A) (shifted P u) := by
  have hu := (data.1 (-2) 0 (by norm_num) Subset.rfl).1.1
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpaceTime ↦ (origin P + z.1, z.2)) := by fun_prop
  refine ⟨hu.comp hc.contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz.2⟩), ?_⟩
  intro x hx
  have h₀' : 0 ≤ P.S := by
    have hp : 0 < A := by
      by_contra! hn
      have hl : 0 < A ^ F₀ := lt_trans hx.1 hx.2
      have hf : Odd F₀ := ⟨D₀ + 87, by unfold F₀; omega⟩
      exact (not_lt_of_ge (hf.pow_nonpos hn)) hl
    have ht : 0 < h₀ A := by unfold h₀; positivity
    linarith [hP.1, hP.2.1]
  rw [shifted_size]
  have he : (origin P + x) 0 - P.x 0 ∈ Icc 4 (4 + slabWidth A) := by
    rw [origin_first]
    constructor <;> linarith [hx.1, hx.2]
  simpa only [neg_zero] using hP.2.2.2.2 0 ⟨le_rfl, h₀'⟩ (origin P + x) he

theorem Clear.bounds (hv : Clear L v) (hy : y ∈ region L) :
    ‖v (y, 0)‖ ≤ 1 ∧ gradNorm v (y, 0) ≤ 1 ∧ ‖curl v (y, 0)‖ ≤ 1 ∧
      gradNorm (curl v) (y, 0) ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := Restart.regular_parts (hv.control y hy)
  exact ⟨h₁, h₂, (le_add_of_nonneg_right (gradNorm_nonneg _ _)).trans h₃,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₃⟩

theorem Clear.curl_smooth (hv : Clear L v) : Conj.Smooth times (curl v) :=
  smooth_curl times_ok.unique hv.smooth

theorem Clear.omega_eq (P : Stop) (u : Velocity) (x : ℝ) (ξ : Transverse) :
    curl (shifted P u) (join x ξ, 0) = P.omega u 0 x ξ := by
  rw [shifted_curl, shifted, origin_join, Stop.omega, neg_zero]

end DoubleExp.Mass
