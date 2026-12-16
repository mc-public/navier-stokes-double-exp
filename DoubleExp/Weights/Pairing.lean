module

public import DoubleExp.Weights.Test
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The real spatial pairing and its adjoint rules

All statements are at a single time. Integrability follows from spatial support;
we do not integrate by parts in time.
-/

public section
noncomputable section
namespace DoubleExp.Conj

open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {s : ℝ} {f v w : SpaceTime → E} {g : Scalar}

theorem pairing_comm (f v : SpaceTime → E) (s : ℝ) : pairing f v s = pairing v f s := by
  unfold pairing
  exact integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)

theorem pairing_congr (hv : EqOn f v (strip J)) (hs : s ∈ J) (w : SpaceTime → E) :
    pairing f w s = pairing v w s := by
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ congrArg (fun a ↦ inner ℝ a (w (x, s)))
    (hv (show (x, s) ∈ strip J from ⟨mem_univ _, hs⟩))

theorem pairing_self (f : SpaceTime → E) (s : ℝ) : pairing f f s = square f s := by
  simp only [pairing, square, real_inner_self_eq_norm_sq]

theorem pairing_add (hf : Test J f) (hv : Test J v) (hw : Test J w) (hs : s ∈ J) :
    pairing (f + v) w s = pairing f w s + pairing v w s := by
  simp only [pairing, Pi.add_apply, inner_add_left]
  exact integral_add ((hf.pair hw.smooth).integrable hs) ((hv.pair hw.smooth).integrable hs)

theorem pairing_neg (f w : SpaceTime → E) (s : ℝ) : pairing (-f) w s = -pairing f w s := by
  simp only [pairing, Pi.neg_apply, inner_neg_left, integral_neg]

theorem pairing_sub (hf : Test J f) (hv : Test J v) (hw : Test J w) (hs : s ∈ J) :
    pairing (f - v) w s = pairing f w s - pairing v w s := by
  rw [sub_eq_add_neg, pairing_add hf hv.neg hw hs, pairing_neg, sub_eq_add_neg]

theorem pairing_smul (g : Scalar) (f w : SpaceTime → E) (s : ℝ) :
    pairing (g • f) w s = pairing f (g • w) s := by
  change (∫ x : Space, inner ℝ (g (x, s) • f (x, s)) (w (x, s))) =
    ∫ x : Space, inner ℝ (f (x, s)) (g (x, s) • w (x, s))
  simp only [real_inner_smul_left, real_inner_smul_right]

theorem pairing_const (r : ℝ) (f w : SpaceTime → E) (s : ℝ) :
    pairing (r • f) w s = r * pairing f w s := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem pairing_sum {ι : Type} [Fintype ι] (V : ι → SpaceTime → E)
    (hV : ∀ i, Test J (V i)) (hw : Test J w) (hs : s ∈ J) :
    pairing (fun z ↦ ∑ i, V i z) w s = ∑ i, pairing (V i) w s := by
  simp only [pairing, sum_inner]
  exact integral_finsetSum _ (fun i _ ↦ ((hV i).pair hw.smooth).integrable hs)

theorem pairing_dx (h : IntervalOK J) (hf : Test J f) (hv : Test J v) (hs : s ∈ J)
    (i : Fin 3) : pairing f (dx i v) s = -pairing (dx i f) v s := by
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (f := fun x : Space ↦ f (x, s)) (g := fun x ↦ v (x, s))
    (v := EuclideanSpace.single i 1) (B := innerSL ℝ)
    (((hf.dx h i).pair hv.smooth).integrable hs) ((hf.pair (hv.dx h i).smooth).integrable hs)
    ((hf.pair hv.smooth).integrable hs)
    (fun x _ ↦ slice_differentiable (z := (x, s)) isOpen_univ hf.smooth ⟨mem_univ _, hs⟩)
    (fun x _ ↦ slice_differentiable (z := (x, s)) isOpen_univ hv.smooth ⟨mem_univ _, hs⟩)

theorem pairing_lap (h : IntervalOK J) (hf : Test J f) (hv : Test J v) (hs : s ∈ J) :
    pairing (lap f) v s = -∑ i, pairing (dx i f) (dx i v) s := by
  refine (pairing_sum (fun i ↦ dx i (dx i f))
    (fun i ↦ (hf.dx h i).dx h i) hv hs).trans ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairing_dx h (hf.dx h i) hv hs, neg_neg]

theorem lap_symmetric (h : IntervalOK J) (hf : Test J f) (hv : Test J v) (hs : s ∈ J) :
    pairing (lap f) v s = pairing f (lap v) s := by
  rw [pairing_comm f, pairing_lap h hf hv hs, pairing_lap h hv hf hs]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ pairing_comm _ _ _)

theorem A_symmetric (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hv : Test J v)
    (hs : s ∈ J) : pairing (A J g f) v s = pairing f (A J g v) s := by
  have he (u : SpaceTime → E) : A J g u = -lap u + q J g • u := rfl
  rw [he, he, pairing_add (hf.lap h).neg (hf.smul (h.smooth_q hg)) hv hs,
    pairing_comm f, pairing_add (hv.lap h).neg (hv.smul (h.smooth_q hg)) hf hs,
    pairing_neg, pairing_neg, lap_symmetric h hf hv hs, pairing_smul, pairing_comm f,
    pairing_comm f]

theorem drift_component (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hv : Test J v)
    (hs : s ∈ J) (i : Fin 3) :
    pairing (dx i g • dx i f) v s =
      -pairing (dx i g • dx i v) f s - pairing (dx i (dx i g) • v) f s := by
  have hi := h.spatial hg i
  have he : EqOn (dx i (dx i g • v)) (dx i g • dx i v + dx i (dx i g) • v) (strip J) :=
    fun _ hz ↦ dx_smul i isOpen_univ hi hv.smooth hz
  rw [pairing_smul, pairing_comm (dx i f), pairing_dx h (hv.smul hi) hf hs,
    pairing_congr he hs, pairing_add ((hv.dx h i).smul hi) (hv.smul (h.spatial hi i)) hf hs]
  ring

theorem drift_adjoint (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hv : Test J v)
    (hs : s ∈ J) :
    pairing (drift g f) v s = -pairing (drift g v) f s - pairing (lap g • v) f s := by
  have he : lap g • v = fun z ↦ ∑ i, (dx i (dx i g) • v) z := by
    funext z
    exact Finset.sum_smul
  rw [he]
  have hd {w : SpaceTime → E} (hw : Test J w) (i : Fin 3) :=
    (hw.dx h i).smul (h.spatial hg i)
  refine (pairing_sum (fun i ↦ dx i g • dx i f) (hd hf) hv hs).trans ?_
  have hv' : pairing (drift g v) f s = ∑ i, pairing (dx i g • dx i v) f s :=
    pairing_sum _ (hd hv) hf hs
  rw [hv', pairing_sum (fun i ↦ dx i (dx i g) • v)
    (fun i ↦ hv.smul (h.spatial (h.spatial hg i) i)) hf hs,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ drift_component h hg hf hv hs i

theorem pairing_half (g : Scalar) (f v : SpaceTime → E) (s : ℝ) :
    pairing ((fun z ↦ g z / 2) • f) v s = pairing (g • f) v s / 2 := by
  have he : (fun z ↦ g z / 2) • f = (1 / 2 : ℝ) • (g • f) := by
    funext z
    change (g z / 2) • f z = (1 / 2 : ℝ) • g z • f z
    rw [smul_smul, one_div, div_eq_inv_mul]
  rw [he, pairing_const]
  ring

theorem D_left (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hv : Test J v)
    (hs : s ∈ J) : pairing (D J g f) v s =
      pairing (dt J f) v s - pairing (drift g f) v s - pairing (lap g • f) v s / 2 := by
  change pairing (dt J f - drift g f - (fun z ↦ lap g z / 2) • f) v s = _
  rw [pairing_sub ((hf.dt h).sub (hf.drift h hg)) (hf.smul ((h.laplacian hg).div_const 2)) hv hs,
    pairing_sub (hf.dt h) (hf.drift h hg) hv hs, pairing_half]

theorem D_skew (h : IntervalOK J) (hg : Smooth J g) (hf : Test J f) (hv : Test J v)
    (hs : s ∈ J) : pairing (D J g f) v s + pairing (D J g v) f s =
      pairing (dt J f) v s + pairing (dt J v) f s := by
  rw [D_left h hg hf hv hs, D_left h hg hv hf hs, drift_adjoint h hg hf hv hs,
    pairing_smul (lap g) f, pairing_comm f]
  ring

end DoubleExp.Conj
