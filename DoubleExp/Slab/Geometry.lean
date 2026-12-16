module

public import DoubleExp.Gauss.Theorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-slab parameters and the domains of the longitudinal averages -/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set Real

def R : ℝ := 2 ^ 14
def κ : ℝ := 10 ^ 4
def right (B : ℝ) : ℝ := η * B
def domain (a B : ℝ) := slab (a / 2) (2 * B)
def centers (a B : ℝ) := Ioo (3 * a / 4) (5 * right B / 4)
def short := Ioc (0 : ℝ) δ
def unitTime := Icc (0 : ℝ) 1
def tube (z t : ℝ) := slab (z - √t) (z + √t)
def window (t : ℝ) := Icc t (2 * t)

structure Params (a B : ℝ) : Prop where
  left : 10 ≤ a
  width : 100 * a ≤ right B

variable {a B z t x s : ℝ}

theorem δ_pos : 0 < δ := by norm_num [δ]
theorem δ_small : 100 * δ ≤ 1 := by norm_num [δ]
theorem η_pos : 0 < η := by norm_num [η]
theorem R_pos : 0 < R := by norm_num [R]
theorem κ_pos : 0 < κ := by norm_num [κ]

theorem Params.a_pos (h : Params a B) : 0 < a := by linarith [h.left]
theorem Params.b_pos (h : Params a B) : 0 < right B := by linarith [h.left, h.width]
theorem Params.B_pos (h : Params a B) : 0 < B := pos_of_mul_pos_right h.b_pos η_pos.le
theorem Params.b_le (h : Params a B) : right B ≤ B :=
  mul_le_of_le_one_left h.B_pos.le (by norm_num [η])
theorem Params.B_ge (h : Params a B) : 1000 ≤ B := by linarith [h.width, h.left, h.b_le]

theorem time_ok : Conj.IntervalOK unitTime := Conj.interval_closed zero_lt_one

theorem sqrt_small (ht : t ∈ short) : √t ≤ 1 / 2 ^ 20 := by
  refine sqrt_le_iff.mpr ⟨by positivity, ht.2.trans ?_⟩
  norm_num [δ]

theorem scale_small (ht : t ∈ short) : √t * R ≤ 1 / 64 := by
  refine (mul_le_mul_of_nonneg_right (sqrt_small ht) R_pos.le).trans ?_
  norm_num [R]

theorem time_le (ht : t ∈ short) : t ≤ 1 := by linarith [ht.2, δ_small, δ_pos]

theorem window_sub (ht : t ∈ short) : window t ⊆ unitTime := by
  exact Icc_subset_Icc ht.1.le (by linarith [ht.2, δ_small, δ_pos])

theorem time_map (ht : t ∈ short) : MapsTo (fun θ ↦ t * θ) Gauss.times unitTime := by
  intro θ hθ
  refine ⟨mul_nonneg ht.1.le hθ.1, ?_⟩
  have hu := mul_le_mul ht.2 hθ.2 hθ.1 δ_pos.le
  linarith only [hu, δ_small]

theorem Params.center_ge (h : Params a B) (hz : z ∈ centers a B) : 7 ≤ z := by
  linarith [h.left, hz.1]

theorem Params.radius_ge (h : Params a B) (hz : z ∈ centers a B) : 100 ≤ R * z := by
  unfold R
  linarith [h.center_ge hz]

theorem Params.within (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hx : |x| < R * z) :
    z + √t * x ∈ Ioo (a / 2) (2 * B) ∧ 9 / 10 * z ≤ z + √t * x := by
  have hz' : 0 < z := by linarith [h.center_ge hz]
  have h₁ := mul_le_mul_of_nonneg_right (scale_small ht) hz'.le
  have h₂ := mul_lt_mul_of_pos_left (abs_lt.mp hx).1 (sqrt_pos.mpr ht.1)
  have h₃ := mul_lt_mul_of_pos_left (abs_lt.mp hx).2 (sqrt_pos.mpr ht.1)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [h₁, h₂, h₃, hz.1, hz.2, hz', h.b_le]

theorem Params.tube_sub (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short) :
    tube z t ⊆ domain a B := by
  intro y hy
  obtain ⟨hl, hu⟩ := hy
  have hk := sqrt_small ht
  constructor <;> linarith only [hz.1, hz.2, hk, hl, hu, h.left, h.B_ge, h.b_le]

theorem Params.cover (h : Params a B) (hx : x ∈ Ioo a (right B)) (ht : t ∈ short)
    (hz : z ∈ Ioo (x - √t) (x + √t)) :
    z ∈ centers a B ∧ x ∈ Ioo (z - √t) (z + √t) ∧ 2 * x ^ 2 ≤ 4 * z ^ 2 := by
  have hk := sqrt_small ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [h.left, hx.1, hz.1]
  · linarith [h.left, h.width, hx.2, hz.2]
  · linarith [hz.2]
  · linarith [hz.1]
  · have hx' : 10 ≤ x := h.left.trans hx.1.le
    have he : 3 * x ≤ 4 * z := by linarith [hz.1]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 3 * x) he 2]

end DoubleExp.Slab
