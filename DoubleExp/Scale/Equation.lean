module

public import DoubleExp.Scale.Jets
public import DoubleExp.Calculus.Components
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Invariance of the unforced equations and of the classical solution class

We keep the divergence of the tensor in the momentum equation. Each of its summands
gets the same factor r³ as the time derivative, Laplacian and pressure gradient.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Scale

open Set Real Conj

def velocity (x : Space) (T r : ℝ) (u : Velocity) := scaled x T r r u
def pressure (x : Space) (T r : ℝ) (p : Pressure) := scaled x T r (r ^ 2) p
def image (x : Space) (T r : ℝ) := Parabolic.point x r (clock T r)

variable {a b T r : ℝ} {x : Space} {z : SpaceTime} {f : ScalarField}
  {u : Velocity} {p : Pressure}

theorem interval_ok (T : ℝ) (hr : 0 < r) (hab : a < b) : IntervalOK (interval T r a b) :=
  interval_closed (clock_strict T hr hab)

theorem clock_deriv (T r s : ℝ) : HasDerivAt (clock T r) (r ^ 2) s := by
  have ht := ((hasDerivAt_id' s).const_mul (r ^ 2)).const_add T
  rwa [mul_one] at ht

theorem scaled_dx (x : Space) (k : ℝ) (hr : 0 < r) (hf : Smooth (interval T r a b) f)
    (hz : z ∈ strip (Icc a b)) (i : Fin 3) :
    dx i (scaled x T r k f) z = k * r * dx i f (image x T r z) := by
  rw [scaled, space_const k (pull_smooth x hr hf) hz,
    Parabolic.space i x r hf (clock_maps T hr a b hz.2), smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

theorem scaled_lap (x : Space) (hr : 0 < r) (hab : a < b) (hf : Smooth (interval T r a b) f)
    (hz : z ∈ strip (Icc a b)) :
    lap (scaled x T r r f) z = r ^ 3 * lap f (image x T r z) := by
  have hi := interval_ok T hr hab
  rw [scaled, lap_const r (interval_closed hab) (pull_smooth x hr hf) hz,
    Parabolic.laplacian x r hi.unique hf (clock_maps T hr a b hz.2), smul_eq_mul, smul_eq_mul,
    image]
  ring

theorem scaled_dt (x : Space) (hr : 0 < r) (hab : a < b) (hf : Smooth (interval T r a b) f)
    (hz : z ∈ strip (Icc a b)) :
    dt (Icc a b) (scaled x T r r f) z = r ^ 3 * dt (interval T r a b) f (image x T r z) := by
  have hi := interval_closed hab
  rw [scaled, time_const r hi (pull_smooth x hr hf) hz,
    Parabolic.time x r (r ^ 2) hi.unique (interval_ok T hr hab).unique hf
      (clock_maps T hr a b) (clock_deriv T r z.2) hz.2, smul_eq_mul, smul_eq_mul, image]
  ring

theorem velocity_component (x : Space) (T r : ℝ) (u : Velocity) (i : Fin 3) :
    component (velocity x T r u) i = scaled x T r r (component u i) := rfl

theorem flux (x : Space) (T r : ℝ) (u : Velocity) (i j : Fin 3) :
    component (velocity x T r u) i * component (velocity x T r u) j =
      scaled x T r (r ^ 2) (component u i * component u j) := by
  funext z
  rw [Pi.mul_apply, velocity_component, velocity_component, scaled_apply, scaled_apply,
    scaled_apply, Pi.mul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem divergence (x : Space) (hr : 0 < r) (hu : Smooth (interval T r a b) u)
    (hz : z ∈ strip (Icc a b)) :
    (∑ j, dx j (component (velocity x T r u) j) z) =
      r ^ 2 * ∑ j, dx j (component u j) (image x T r z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [velocity_component, scaled_dx x r hr (smooth_component i hu) hz, pow_two]

theorem transport (x : Space) (hr : 0 < r) (hu : Smooth (interval T r a b) u)
    (hz : z ∈ strip (Icc a b)) (i : Fin 3) :
    (∑ j, dx j (component (velocity x T r u) i * component (velocity x T r u) j) z) =
      r ^ 3 * ∑ j, dx j (component u i * component u j) (image x T r z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : Smooth (interval T r a b) (component u i * component u j) :=
    (smooth_component i hu).mul (smooth_component j hu)
  rw [flux, scaled_dx x _ hr hs hz, ← pow_succ]

theorem solves (x : Space) (hr : 0 < r) (hab : a < b) (hu : Smooth (interval T r a b) u)
    (hp : Smooth (interval T r a b) p) (hns : SolvesOn u p (interval T r a b)) :
    SolvesOn (velocity x T r u) (pressure x T r p) (Icc a b) := by
  intro z hz
  obtain ⟨hdiv, heq⟩ := hns (image x T r z) ⟨mem_univ _, clock_maps T hr a b hz.2⟩
  let v := velocity x T r u
  constructor
  · change (∑ j, dx j (component v j) z) = 0
    exact (divergence x hr hu hz).trans (by rw [show
      (∑ j, dx j (component u j) (image x T r z)) = 0 from hdiv, mul_zero])
  intro i
  change dt (Icc a b) (component v i) z - lap (component v i) z +
    (∑ j, dx j (component v i * component v j) z) + dx i (scaled x T r (r ^ 2) p) z = 0
  unfold v
  rw [transport x hr hu hz, velocity_component, scaled_dt x hr hab (smooth_component i hu) hz,
    scaled_lap x hr hab (smooth_component i hu) hz, scaled_dx x _ hr hp hz, ← pow_succ,
    ← mul_sub, ← mul_add, ← mul_add]
  exact mul_eq_zero_of_right _ (heq i)

theorem classical (x : Space) (hr : 0 < r) {I J : Set ℝ} (hm : MapsTo (clock T r) I J)
    (hs : ClassicalOn u p J) : ClassicalOn (velocity x T r u) (pressure x T r p) I := by
  intro a b hab hi
  have hsub : interval T r a b ⊆ J := by
    intro t ht
    have he : clock T r ((t - T) / r ^ 2) = t := by
      rw [clock, mul_div_cancel₀ _ (pow_pos hr 2).ne', add_sub_cancel]
    have h₁ := (clock_strict T hr).le_iff_le.mp (ht.1.trans_eq he.symm)
    have h₂ := (clock_strict T hr).le_iff_le.mp (le_trans he.le ht.2)
    exact he ▸ hm (hi ⟨h₁, h₂⟩)
  obtain ⟨hu, hp, hns⟩ := hs _ _ (clock_strict T hr hab) hsub
  exact ⟨scaled_L2 x _ hr hab hu, scaled_L2 x _ hr hab hp, solves x hr hab hu.1 hp.1 hns⟩

end DoubleExp.Scale
