module

public import DoubleExp.Slab.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The growing quadratic phase of Proposition 4.3

The parameter S is the selected time in [δ/2,δ]. We use the first form of Lemma 4.1
and keep the gradient of the conjugated field, including its transverse components.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set Real Conj

def span (S : ℝ) := Icc 0 S
def β (B : ℝ) := right B / (2 * δ)
def linearPart (B S s : ℝ) := β B * (S - s)
def grow (B S : ℝ) (p : SpaceTime) := linearPart B S p.2 * p.1 0 + κ * p.1 0 ^ 2
def slope (B S : ℝ) (p : SpaceTime) := linearPart B S p.2 + 2 * κ * p.1 0
def multiplier (s : ℝ) := exp (1000 * s)
def rate (s : ℝ) := 1000 * multiplier s

variable {a B S : ℝ} {p : SpaceTime}

theorem selected_pos (hS : S ∈ latter) : 0 < S := lt_of_lt_of_le (half_pos δ_pos) hS.1

theorem span_ok (hS : S ∈ latter) : IntervalOK (span S) := interval_closed (selected_pos hS)

theorem span_sub (hS : S ∈ latter) : span S ⊆ unitTime :=
  Icc_subset_Icc le_rfl (hS.2.trans δ_le_one)

theorem Params.beta_pos (h : Params a B) : 0 < β B := div_pos h.b_pos (mul_pos zero_lt_two δ_pos)

theorem grow_axial (B S : ℝ) : Cut.Axial (span S) (grow B S) := by
  intro s _ x y he
  simp only [grow, he]

theorem grow_quadratic (B S : ℝ) : Quadratic (span S) (grow B S) := by
  let b := fun i : Fin 3 ↦ if i = 0 then linearPart B S else fun _ ↦ (0 : ℝ)
  let c := fun i j : Fin 3 ↦ fun _ : ℝ ↦ if i = 0 ∧ j = 0 then κ else 0
  refine ⟨fun _ ↦ 0, b, c, contDiffOn_const, ?_, fun _ _ ↦ contDiffOn_const, ?_⟩
  · intro i
    unfold b
    split
    · unfold linearPart
      fun_prop
    · exact contDiffOn_const
  · intro t _ y
    simp [b, c, grow, Fin.sum_univ_succ, pow_two, mul_assoc]

theorem grow_dx (B S : ℝ) (i : Fin 3) :
    dx i (grow B S) = if i = 0 then slope B S else 0 := by
  funext p
  have hp : HasFDerivAt (Gauss.proj 0) (Gauss.proj 0) p.1 := (Gauss.proj 0).hasFDerivAt
  have hh := (hp.const_mul (linearPart B S p.2)).fun_add ((hp.fun_mul hp).const_mul κ)
  change fderiv ℝ (fun y : Space ↦ linearPart B S p.2 * Gauss.proj 0 y + κ * (Gauss.proj 0 y) ^ 2)
    p.1 (EuclideanSpace.single i 1) = _
  simp only [pow_two, hh.fderiv, add_apply, smul_apply, smul_eq_mul, Gauss.proj_single]
  by_cases hi : i = 0
  · simp [hi, slope, Gauss.proj, EuclideanSpace.proj]
    ring
  · simp [hi, Ne.symm hi]

theorem slope_dx (B S : ℝ) (i : Fin 3) (p : SpaceTime) :
    dx i (slope B S) p = if i = 0 then 2 * κ else 0 := by
  have hp : HasFDerivAt (Gauss.proj 0) (Gauss.proj 0) p.1 := (Gauss.proj 0).hasFDerivAt
  have he := (hp.const_mul (2 * κ)).const_add (linearPart B S p.2)
  change fderiv ℝ (fun y : Space ↦ linearPart B S p.2 + 2 * κ * Gauss.proj 0 y)
    p.1 (EuclideanSpace.single i 1) = _
  rw [he.fderiv, smul_apply, smul_eq_mul, Gauss.proj_single]
  by_cases hi : i = 0 <;> simp [hi, eq_comm]

theorem grow_grad (B S : ℝ) (p : SpaceTime) : gradSq (grow B S) p = slope B S p ^ 2 := by
  simp [gradSq, grow_dx, Fin.sum_univ_succ]

theorem grow_dt (B : ℝ) (hS : S ∈ latter) (hp : p ∈ strip (span S)) :
    dt (span S) (grow B S) p = -β B * p.1 0 := by
  have hd := ((((hasDerivAt_id' p.2).const_sub S).const_mul (β B)).mul_const (p.1 0)).add_const
    (κ * p.1 0 ^ 2)
  refine (hd.hasDerivWithinAt.derivWithin ((span_ok hS).unique _ hp.2)).trans ?_
  ring

theorem grow_q (B : ℝ) (hS : S ∈ latter) (hp : p ∈ strip (span S)) :
    q (span S) (grow B S) p = -β B * p.1 0 / 2 - slope B S p ^ 2 / 4 := by
  rw [q, grow_dt B hS hp, grow_grad]

theorem dt_drift (B : ℝ) (hS : S ∈ latter) (hp : p ∈ strip (span S)) :
    drift (grow B S) (dt (span S) (grow B S)) p = slope B S p * (-β B) := by
  have he : EqOn (dt (span S) (grow B S)) (fun y ↦ -β B * y.1 0) (strip (span S)) :=
    fun _ hy ↦ grow_dt B hS hy
  have hc : dx 0 (fun y ↦ -β B * y.1 0) p = -β B := by
    have ha : HasFDerivAt (Gauss.proj 0) (Gauss.proj 0) p.1 := (Gauss.proj 0).hasFDerivAt
    change fderiv ℝ (fun x ↦ -β B * Gauss.proj 0 x) p.1 (EuclideanSpace.single 0 1) = _
    rw [(ha.const_mul _).fderiv, smul_apply, Gauss.proj_single, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  have hd := (dx_congr isOpen_univ he 0 hp).trans hc
  simp [drift, Fin.sum_univ_succ, grow_dx, hd]

theorem grow_remainder (B : ℝ) (hS : S ∈ latter) (hp : p ∈ strip (span S)) :
    remainder (span S) (grow B S) p = β B * slope B S p + κ * slope B S p ^ 2 := by
  have h := span_ok hS
  have hg := (grow_quadratic B S).smooth
  have he : dt (span S) (dt (span S) (grow B S)) p = 0 := by
    have hc : EqOn (fun t ↦ dt (span S) (grow B S) (p.1, t)) (fun _ ↦ -β B * p.1 0) (span S) :=
      fun t ht ↦ grow_dt B hS (show (p.1, t) ∈ strip (span S) from ⟨mem_univ _, ht⟩)
    rw [dt, derivWithin_congr hc (hc hp.2), derivWithin_fun_const]
    rfl
  have hd : drift (grow B S) (gradSq (grow B S)) p = 4 * κ * slope B S p ^ 2 := by
    simp [drift, Fin.sum_univ_succ, grow_dx, dx_grad h hg hp, slope_dx]
    ring
  rw [remainder_expand h hg hp, he, dt_grad h hg hp, dt_drift B hS hp, hd]
  ring

theorem grow_time (S : ℝ) : TimeWeight (span S) multiplier rate := by
  refine ⟨fun _ _ ↦ (exp_pos _).le, ?_, ?_⟩
  · intro t _
    have ht := ((hasDerivAt_id' t).const_mul 1000).exp
    rw [mul_one, mul_comm (exp _)] at ht
    exact ht.hasDerivWithinAt
  · unfold rate multiplier
    fun_prop

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem grow_hessian (B S : ℝ) (f : SpaceTime → E) (p : SpaceTime) :
    hessianTerm (grow B S) f p = 4 * κ * ‖dx 0 f p‖ ^ 2 := by
  have he (i : Fin 3) : dx i (0 : Scalar) p = 0 := by simp [dx]
  simp [hessianTerm, Fin.sum_univ_succ, grow_dx, slope_dx, he]
  left
  ring

def costCoeff (B S : ℝ) (p : SpaceTime) :=
  (κ - 250) * slope B S p ^ 2 + β B * (slope B S p - 500 * p.1 0)

def bulk (B S : ℝ) (V : SpaceTime → E) := Mode.first.bulk (span S) (grow B S) V multiplier rate

theorem bulk_eq (B : ℝ) (hS : S ∈ latter) (V : SpaceTime → E) (hp : p ∈ strip (span S)) :
    let f := conjugate (grow B S) V
    bulk B S V p = multiplier p.2 * (4 * κ * ‖dx 0 f p‖ ^ 2 + 1000 * gradSq f p +
      costCoeff B S p * ‖f p‖ ^ 2 - exp (grow B S p) * ‖backwardHeat (span S) V p‖ ^ 2 / 2) := by
  simp only [bulk, Mode.bulk, Mode.density, Mode.exchange, heatCost, grow_hessian,
    grow_q B hS hp, grow_remainder B hS hp, rate, costCoeff]
  ring

end DoubleExp.Slab
