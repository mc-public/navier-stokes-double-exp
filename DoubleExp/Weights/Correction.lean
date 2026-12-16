module

public import DoubleExp.Weights.Pairing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Returning a pair of spatial derivatives to the original field

After conjugation, each pair (i,j) contributes a correction gᵢⱼ/2 + gᵢ gⱼ/4.
The same formula will be traced for the energy and contracted against the Hessian for
the second representation of the commutator. The mixed terms are integrated, not
discarded pointwise.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {g a b : Scalar} {f v V : SpaceTime → E}

def potential (a : Scalar) (f : SpaceTime → E) (s : ℝ) := pairing (a • f) f s

theorem potential_eq (a : Scalar) (f : SpaceTime → E) (s : ℝ) :
    potential a f s = ∫ x : Space, a (x, s) * ‖f (x, s)‖ ^ 2 := by
  change (∫ x : Space, inner ℝ (a (x, s) • f (x, s)) (f (x, s))) = _
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem potential_congr (he : EqOn a b (strip J)) (hf : SpaceTime → E) (hs : s ∈ J) :
    potential a hf s = potential b hf s := by
  apply pairing_congr _ hs
  exact fun z hz ↦ congrArg (fun c : ℝ ↦ c • hf z) (he hz)

theorem potential_sub (ha : Smooth J a) (hb : Smooth J b) (hf : Test J f) (hs : s ∈ J) :
    potential (a - b) f s = potential a f s - potential b f s := by
  have e : (a - b) • f = a • f - b • f := by
    funext z
    exact sub_smul (a z) (b z) (f z)
  rw [potential, e]
  exact pairing_sub (hf.smul ha) (hf.smul hb) hf hs

theorem potential_sum {ι : Type} [Fintype ι] (a : ι → Scalar) (ha : ∀ i, Smooth J (a i))
    (hf : Test J f) (hs : s ∈ J) :
    potential (fun z ↦ ∑ i, a i z) f s = ∑ i, potential (a i) f s := by
  have he : (fun z ↦ ∑ i, a i z) • f = fun z ↦ ∑ i, (a i • f) z := by
    funext z
    exact Finset.sum_smul
  rw [potential, he]
  exact pairing_sum (fun i ↦ a i • f) (fun i ↦ hf.smul (ha i)) hf hs

theorem potential_const (r : ℝ) (a : Scalar) (f : SpaceTime → E) (s : ℝ) :
    potential (r • a) f s = r * potential a f s := by
  have he : (r • a) • f = r • (a • f) := by funext z; exact mul_smul r (a z) (f z)
  rw [potential, he, pairing_const, potential]

theorem Test.const_smul (hf : Test J f) (r : ℝ) : Test J (r • f) :=
  hf.smul (g := fun _ ↦ r) contDiffOn_const

theorem pairing_sub_right (hf : Test J f) (hv : Test J v) {w : SpaceTime → E} (hw : Test J w)
    (hs : s ∈ J) : pairing f (v - w) s = pairing f v s - pairing f w s := by
  rw [pairing_comm f, pairing_sub hv hw hf hs, pairing_comm v f, pairing_comm w f]

theorem mixed_pair (h : IntervalOK J) (ha : Smooth J a) (hf : Test J f) (hs : s ∈ J)
    (i : Fin 3) : pairing (a • f) (dx i f) s = -potential (dx i a) f s / 2 := by
  have he : EqOn (dx i (a • f)) (a • dx i f + dx i a • f) (strip J) :=
    fun _ hz ↦ dx_smul i isOpen_univ ha hf.smooth hz
  have hp := pairing_dx h (hf.smul ha) hf hs i
  rw [pairing_congr he hs, pairing_add ((hf.dx h i).smul ha) (hf.smul (h.spatial ha i)) hf hs,
    pairing_smul a (dx i f), pairing_comm (dx i f)] at hp
  unfold potential
  linarith only [hp]

def correction (g : Scalar) (i j : Fin 3) : Scalar :=
  fun z ↦ dx i (dx j g) z / 2 + dx i g z * dx j g z / 4

theorem smooth_correction (h : IntervalOK J) (hg : Smooth J g) (i j : Fin 3) :
    Smooth J (correction g i j) :=
  ((h.spatial (h.spatial hg j) i).div_const 2).add
    (((h.spatial hg i).mul (h.spatial hg j)).div_const 4)

theorem correction_split (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hs : s ∈ J)
    (i j : Fin 3) : potential (correction g i j) f s =
      potential (dx i (dx j g)) f s / 2 + potential (dx i g * dx j g) f s / 4 := by
  have he : correction g i j • f = (1 / 2 : ℝ) • (dx i (dx j g) • f) +
      (1 / 4 : ℝ) • ((dx i g * dx j g) • f) := by
    funext z
    change (dx i (dx j g) z / 2 + dx i g z * dx j g z / 4) • f z =
      (1 / 2 : ℝ) • dx i (dx j g) z • f z + (1 / 4 : ℝ) • (dx i g z * dx j g z) • f z
    module
  have ht := hf.smul (h.spatial (h.spatial hg j) i)
  have hu : Test J ((dx i g * dx j g) • f) := hf.smul ((h.spatial hg i).mul (h.spatial hg j))
  unfold potential
  rw [he, pairing_add (ht.const_smul _) (hu.const_smul _) hf hs, pairing_const, pairing_const]
  ring

theorem conjugate_derivative (hg : Smooth J g) (hV : Smooth J V) (i : Fin 3) :
    EqOn (conjugate g (dx i V))
      (dx i (conjugate g V) - (1 / 2 : ℝ) • (dx i g • conjugate g V)) (strip J) := by
  intro z hz
  change weight g z • dx i V z =
    dx i (conjugate g V) z - (1 / 2 : ℝ) • dx i g z • (weight g z • V z)
  rw [dx_conjugate hg hV hz i]
  module

theorem pairing_product (a b : Scalar) (f : SpaceTime → E) (s : ℝ) :
    pairing (b • f) (a • f) s = potential (a * b) f s := by
  have he : (a * b) • f = a • (b • f) := by funext z; exact mul_smul (a z) (b z) (f z)
  rw [potential, he, pairing_smul a]

theorem pairing_derivatives (h : IntervalOK J) (hg : Smooth J g) (hV : Test J V)
    (hs : s ∈ J) (i j : Fin 3) :
    let f := conjugate g V
    pairing (dx i f) (dx j f) s = pairing (conjugate g (dx i V)) (conjugate g (dx j V)) s -
      potential (correction g i j) f s := by
  let f := conjugate g V
  have hf : Test J f := hV.conjugate hg
  have hp (k : Fin 3) := hf.smul (h.spatial hg k)
  have hd (k : Fin 3) := hf.dx h k
  have he (k : Fin 3) := (hp k).const_smul (1 / 2)
  have hji := potential_congr (a := dx j (dx i g)) (b := dx i (dx j g))
    (fun _ hz ↦ h.dx_swap hg hz j i) f hs
  dsimp only
  rw [pairing_congr (conjugate_derivative hg hV.smooth i) hs, pairing_comm _ (conjugate g _),
    pairing_congr (conjugate_derivative hg hV.smooth j) hs,
    pairing_sub (hd j) (he j) ((hd i).sub (he i)) hs,
    pairing_sub_right (hd j) (hd i) (he i) hs, pairing_sub_right (he j) (hd i) (he i) hs,
    pairing_const, pairing_const, pairing_comm (dx j f) ((1 / 2 : ℝ) • _), pairing_const,
    pairing_comm (dx j f) (dx i f), pairing_comm (dx j g • f) ((1 / 2 : ℝ) • _), pairing_const,
    pairing_product, mixed_pair h (h.spatial hg i) hf hs j,
    mixed_pair h (h.spatial hg j) hf hs i, correction_split h hg hf hs, hji]
  rw [mul_comm (dx j g) (dx i g)]
  ring

end DoubleExp.Conj
