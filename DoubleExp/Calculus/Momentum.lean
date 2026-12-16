module

public import DoubleExp.Calculus.Components
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiated momentum equation in transport form

The input has the divergence of the tensor, as in (1.1). Incompressibility is used here,
not built into the definition of the nonlinear term. The pressure is still present.
-/

@[expose] public section
noncomputable section
namespace DoubleExp

open Set

def advect (u : Velocity) (f : ScalarField) (z : SpaceTime) : ℝ :=
  ∑ j, component u j z * dx j f z

def shear (u : Velocity) (i k : Fin 3) (z : SpaceTime) : ℝ :=
  ∑ j, dx i (component u j) z * dx j (component u k) z

variable {J : Set ℝ} {a b : ℝ} {z : SpaceTime} {u : Velocity} {p : Pressure}
  {f g : ScalarField}

theorem dx_mul (i : Fin 3) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (strip J)) (hz : z ∈ strip J) :
    dx i (f * g) z = f z * dx i g z + dx i f z * g z :=
  dx_smul i isOpen_univ hf hg hz

theorem advect_congr (h : EqOn f g (strip J)) (hz : z ∈ strip J) :
    advect u f z = advect u g z := by
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_congr isOpen_univ h j hz]

theorem advect_sub (u : Velocity) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (strip J)) (hz : z ∈ strip J) :
    advect u (f - g) z = advect u f z - advect u g z := by
  unfold advect
  simp only [dx_sub _ hf hg hz, mul_sub, Finset.sum_sub_distrib]

theorem smooth_advect (hJ : UniqueDiffOn ℝ J) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (strip J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (advect u f) (strip J) := by
  exact ContDiffOn.sum (f := fun j ↦ component u j * dx j f) fun j _ ↦
    (smooth_component j hu).mul (smooth_dx j isOpen_univ hJ hf)

theorem flux_eq_advect (k : Fin 3) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J))
    (hz : z ∈ strip J) (hdiv : (∑ j, dx j (component u j) z) = 0) :
    (∑ j, dx j (component u k * component u j) z) = advect u (component u k) z := by
  calc
    _ = ∑ j, (component u k z * dx j (component u j) z +
        component u j z * dx j (component u k) z) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [dx_mul j (smooth_component k hu) (smooth_component j hu) hz, mul_comm (dx j _ z)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, zero_add]; rfl

theorem momentum_eq (k : Fin 3) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip J))
    (hns : SolvesOn u p J) :
    EqOn (lap (component u k) - dt J (component u k))
      (advect u (component u k) + dx k p) (strip J) := by
  intro z hz
  obtain ⟨hdiv, h⟩ := hns z hz
  have hm : dt J (component u k) z - lap (component u k) z +
      (∑ j, dx j (component u k * component u j) z) + dx k p z = 0 := h k
  rw [flux_eq_advect k hu hz hdiv] at hm
  rw [Pi.sub_apply, Pi.add_apply]
  linarith only [hm]

theorem dx_advect (i k : Fin 3) (hab : a < b)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b))) (hz : z ∈ strip (Icc a b)) :
    dx i (advect u (component u k)) z =
      advect u (dx i (component u k)) z + shear u i k z := by
  have hj j := smooth_dx j isOpen_univ (uniqueDiffOn_Icc hab) (smooth_component k hu)
  refine (dx_sum i (fun j ↦ component u j * dx j (component u k))
    (fun j ↦ (smooth_component j hu).mul (hj j)) hz).trans ?_
  unfold advect shear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_mul i (smooth_component j hu) (hj j) hz,
    dx_comm i j isOpen_univ hab (smooth_component k hu) hz]

theorem momentum_derivative (i k : Fin 3) (hab : a < b)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (strip (Icc a b)))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p (strip (Icc a b))) (hns : SolvesOn u p (Icc a b))
    (hz : z ∈ strip (Icc a b)) :
    lap (dx i (component u k)) z - dt (Icc a b) (dx i (component u k)) z =
      advect u (dx i (component u k)) z + shear u i k z + dx i (dx k p) z := by
  have ht := uniqueDiffOn_Icc hab
  have hk := smooth_component k hu
  have he := dx_congr isOpen_univ (momentum_eq k hu hns) i hz
  rw [dx_sub i (smooth_lap ht hk) (smooth_dt isOpen_univ ht hk) hz,
    dx_add i isOpen_univ (smooth_advect ht hu hk) (smooth_dx k isOpen_univ ht hp) hz,
    dx_advect i k hab hu hz, dx_lap i hab hk hz, ← dt_dx_comm i isOpen_univ hab hk hz] at he
  exact he

end DoubleExp
