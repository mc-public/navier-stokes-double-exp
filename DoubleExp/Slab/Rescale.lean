module

public import DoubleExp.Calculus.OpenScale
public import DoubleExp.Slab.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled field for a longitudinal average in Proposition 4.3

At scale t the axial Gaussian has radius Rz and transverse bound M² = 128/t.
All derivatives below are local to the original open slab and closed time interval.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open MeasureTheory Set Real
open scoped ENNReal

def center (z : ℝ) : Space := EuclideanSpace.single 0 z
def affine (z ρ : ℝ) (y : Space) : Space := center z + ρ • y
def chart (z t : ℝ) := Parabolic.point (center z) (√t) (fun θ ↦ t * θ)
def box (z : ℝ) := Geometry.axial.region (R * z) ×ˢ Gauss.times

variable {a B z t θ : ℝ} {p : SpaceTime}

theorem affine_first (z ρ : ℝ) (y : Space) : affine z ρ y 0 = z + ρ * y 0 := by
  simp [affine, center, EuclideanSpace.single]

theorem affine_join (z ρ X : ℝ) (Ξ : Transverse) :
    affine z ρ (join X Ξ) = join (z + ρ * X) (ρ • Ξ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [affine, center, join, EuclideanSpace.single]

theorem chart_eq (z t : ℝ) (p : SpaceTime) : chart z t p = (affine z (√t) p.1, t * p.2) := rfl

theorem Params.affine_domain (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    {y : Space} (hy : y ∈ Geometry.axial.region (R * z)) :
    affine z (√t) y ∈ domain a B ∧ 9 / 10 * z ≤ affine z (√t) y 0 := by
  change affine z (√t) y 0 ∈ Ioo (a / 2) (2 * B) ∧ _
  rw [affine_first]
  exact h.within hz ht hy

theorem Params.maps (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short) :
    MapsTo (chart z t) (box z) (domain a B ×ˢ unitTime) :=
  fun _ hp ↦ ⟨(h.affine_domain hz ht hp.1).1, time_map ht hp.2⟩

theorem remove_factor {u : ℝ} (hu : 0 < u) {A B : ℝ≥0∞}
    (h : ENNReal.ofReal u * A ≤ B) : A ≤ ENNReal.ofReal u⁻¹ * B := by
  have h' := mul_le_mul_right h (ENNReal.ofReal u⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hu).le, inv_mul_cancel₀ hu.ne',
    ENNReal.ofReal_one, one_mul] at h'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : SpaceTime → E}

def rescale (v : SpaceTime → E) (z t : ℝ) := Parabolic.pull (center z) (√t) (fun θ ↦ t * θ) v

theorem scaled_smooth (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) : ContDiffOn ℝ (⊤ : ℕ∞) (rescale v z t) (box z) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (chart z t) := by unfold chart Parabolic.point; fun_prop
  exact hv.1.comp hc.contDiffOn (h.maps hz ht)

theorem scaled_heat (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hp : p ∈ box z) :
    backwardHeat Gauss.times (rescale v z t) p = t • backwardHeat unitTime v (chart z t p) := by
  have hd : HasDerivAt (fun θ ↦ t * θ) (√t ^ 2) p.2 := by
    rw [sq_sqrt ht.1.le]
    simpa using (hasDerivAt_id' p.2).const_mul t
  have he := Parabolic.heat_local (x := center z) (ρ := √t) (τ := fun θ ↦ t * θ)
    (p := p) (isOpen_slab _ _) Gauss.time_ok.unique time_ok.unique hv.1
    (h.maps hz ht hp) (time_map ht) hd hp.2
  rw [sq_sqrt ht.1.le] at he
  exact he

theorem scaled_grad (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hp : p ∈ box z) :
    gradSq (rescale v z t) p = t * gradSq v (chart z t p) := by
  have he := Parabolic.gradSq_local (x := center z) (ρ := √t) (τ := fun θ ↦ t * θ)
    (p := p) (isOpen_slab _ _) hv.1 (h.maps hz ht hp)
  rw [sq_sqrt ht.1.le] at he
  exact he

theorem scaled_energy (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hp : p ∈ box z) :
    t * energy v (chart z t p) ≤ energy (rescale v z t) p ∧
      energy (rescale v z t) p ≤ energy v (chart z t p) := by
  rw [energy, energy, scaled_grad h hz ht hv hp, mul_add]
  change _ ≤ ‖v (chart z t p)‖ ^ 2 + _ ∧ _
  exact ⟨add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) (time_le ht)) _,
    add_le_add_right (mul_le_of_le_one_left (gradSq_nonneg _ _) (time_le ht)) _⟩

theorem scaled_inequality (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hp : p ∈ box z) :
    ‖backwardHeat Gauss.times (rescale v z t) p‖ ≤
      1 / 1000 * (‖rescale v z t p‖ + √(gradSq (rescale v z t) p)) := by
  rw [scaled_heat h hz ht hv hp, norm_smul_of_nonneg ht.1.le,
    scaled_grad h hz ht hv hp, sqrt_mul ht.1.le]
  refine (mul_le_mul_of_nonneg_left (hv.2.1 _ (h.maps hz ht hp)) ht.1.le).trans ?_
  have hρ : 10 * √t ≤ 1 / 1000 := by linarith [sqrt_small ht]
  have ht' : 10 * t ≤ 1 / 1000 := by linarith [ht.2, show δ = 1 / 2 ^ 40 from rfl]
  have hg : t * 10 ≤ (1 / 1000) * √t := by
    have he := mul_le_mul_of_nonneg_right hρ (sqrt_nonneg t)
    rwa [mul_assoc, mul_self_sqrt ht.1.le, mul_comm 10 t] at he
  change t * (10 * (‖v (chart z t p)‖ + √(gradSq v (chart z t p)))) ≤
    1 / 1000 * (‖v (chart z t p)‖ + √t * √(gradSq v (chart z t p)))
  linarith only [mul_le_mul_of_nonneg_right ht' (norm_nonneg (v (chart z t p))),
    mul_le_mul_of_nonneg_right hg (sqrt_nonneg (gradSq v (chart z t p)))]

theorem scaled_section (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) (hθ : θ ∈ Gauss.times) :
    SectionBound .axial (R * z) (√(128 / t)) (rescale v z t) θ := by
  intro X hX
  have hx := (h.within hz ht hX).1
  have hs := hv.2.2.1 _ (time_map ht hθ) _ hx
  rw [Restart.dilate_transverse (sqrt_pos.mpr ht.1), sq_sqrt ht.1.le] at hs
  have hu := remove_factor ht.1 hs
  refine le_trans ?_ (hu.trans_eq ?_)
  · apply lintegral_mono
    intro Ξ
    have hp : (join X Ξ, θ) ∈ box z := ⟨hX, hθ⟩
    have he := (scaled_energy h hz ht hv hp).2
    rw [chart_eq] at he
    dsimp only at he
    rw [affine_join] at he
    exact ENNReal.ofReal_le_ofReal he
  · rw [sq_sqrt (div_nonneg (by norm_num) ht.1.le), div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
    norm_num

theorem gaussian_input (h : Params a B) (hz : z ∈ centers a B) (ht : t ∈ short)
    (hv : SlabInput a B v) : GaussianInput .axial (R * z) (√(128 / t)) (rescale v z t) :=
  ⟨scaled_smooth h hz ht hv, fun _ hp ↦ scaled_inequality h hz ht hv hp,
    fun _ hθ ↦ scaled_section h hz ht hv hθ⟩

end DoubleExp.Slab
