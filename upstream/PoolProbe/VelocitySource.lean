module

public import PoolProbe.HeatFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact equation for the cutoff velocity with split pressure -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Conj Conj.Cut Smallness Elliptic Energy

def stress (u : Velocity) (p : Pressure) (i j : Fin 3) : ScalarField :=
  tensor u i j + if j = i then quadraticPart p else 0

def fluxSource (φ : ScalarField) (u : Velocity) (p : Pressure) (i j : Fin 3) : ScalarField :=
  -(φ * stress u p i j + (2 : ℝ) • (dx j φ * component u i))

def errorSource (φ : ScalarField) (u : Velocity) (p : Pressure) (i : Fin 3) : ScalarField :=
  (fun z ↦ ∑ j, (dx j φ * stress u p i j) z) +
    (dt univ φ + lap φ) * component u i - φ * dx i (regularPart p)

variable {φ : ScalarField} {u : Velocity} {p : Pressure}

theorem stress_smooth (h : Core u p) (i j : Fin 3) : Smooth univ (stress u p i j) := by
  unfold stress
  apply (tensor_smooth h.vel i j).add
  split
  · exact (quadratic_smooth h.pressure).contDiffOn
  · exact contDiffOn_const

theorem flux_test (h : Core u p) (hφ : Test univ φ) (i j : Fin 3) :
    Test univ (fluxSource φ u p i j) :=
  ((test_mul hφ (stress_smooth h i j)).add
    ((test_mul (hφ.dx univ_interval j) (smooth_component i h.vel)).const_smul 2)).neg

theorem error_test (h : Core u p) (hφ : Test univ φ) (i : Fin 3) :
    Test univ (errorSource φ u p i) :=
  ((Test.sum _ fun j ↦ test_mul (hφ.dx univ_interval j) (stress_smooth h i j)).add
    (test_mul ((hφ.dt univ_interval).add (hφ.lap univ_interval)) (smooth_component i h.vel))).sub
    (test_mul hφ (univ_interval.spatial (regular_smooth h.pressure).contDiffOn i))

theorem stress_div (h : Core u p) (z : SpaceTime) (i : Fin 3) :
    (∑ j, dx j (stress u p i j) z) + dx i (regularPart p) z = row u i z + dx i p z := by
  have hc (j : Fin 3) : Smooth univ (if j = i then quadraticPart p else 0 : ScalarField) := by
    split
    · exact (quadratic_smooth h.pressure).contDiffOn
    · exact contDiffOn_const
  have he (j : Fin 3) : dx j (if j = i then quadraticPart p else 0 : ScalarField) z =
      if j = i then dx i (quadraticPart p) z else 0 := by
    split <;> rename_i hj
    · subst j
      simp
    · simp [dx]
  simp only [stress, dx_add _ isOpen_univ (tensor_smooth h.vel _ _) (hc _) (whole z),
    Finset.sum_add_distrib, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, row]
  rw [quadraticPart, dx_sub i h.pres (regular_smooth h.pressure).contDiffOn (whole z)]
  ring

theorem flux_dx (h : Core u p) (hφ : Test univ φ) (i j : Fin 3) (z : SpaceTime) :
    dx j (fluxSource φ u p i j) z = -(φ z * dx j (stress u p i j) z +
      dx j φ z * stress u p i j z + 2 * (dx j (dx j φ) z * component u i z +
        dx j φ z * dx j (component u i) z)) := by
  have hs := stress_smooth h i j
  have hi := smooth_component i h.vel
  have hd := univ_interval.spatial hφ.smooth j
  let A := φ * stress u p i j + (2 : ℝ) • (dx j φ * component u i)
  have hA : Smooth univ A := (hφ.smooth.mul hs).add ((hd.mul hi).const_smul (2 : ℝ))
  have he : fluxSource φ u p i j = 0 - A := by
    rw [zero_sub]
    rfl
  have h0 : Smooth univ (0 : ScalarField) := contDiffOn_const
  rw [he, dx_sub j h0 hA (whole z)]
  unfold A
  have hB : Smooth univ (φ * stress u p i j) := hφ.smooth.mul hs
  have hC : Smooth univ ((2 : ℝ) • (dx j φ * component u i)) :=
    (hd.mul hi).const_smul (2 : ℝ)
  have hD : Smooth univ (dx j φ * component u i) := hd.mul hi
  rw [dx_add j isOpen_univ hB hC (whole z),
    space_const 2 hD (whole z) j, dx_mul j hφ.smooth hs (whole z),
    dx_mul j hd hi (whole z)]
  simp only [smul_eq_mul, dx, Pi.zero_apply, fderiv_fun_const, zero_apply,
    zero_sub]
  ring

theorem cutoff_equation (h : Core u p) (hφ : LocalTest φ) (i : Fin 3)
    (z : SpaceTime) (ht : z.2 ∈ times 1) :
    forward (φ * component u i) z =
      (∑ j, dx j (fluxSource φ u p i j) z) + errorSource φ u p i z := by
  have hi := smooth_component i h.vel
  have he : φ z * (dt univ (component u i) z - lap (component u i) z) =
      -(φ z * (row u i z + dx i p z)) := by
    by_cases hz : z.1 ∈ B 1
    · have hm := h.row_eq i ⟨hz, ht⟩
      change lap (component u i) z - dt univ (component u i) z = row u i z + dx i p z at hm
      linarith only [congrArg (fun v : ℝ ↦ φ z * v) hm]
    · simp [hφ.vanishes z hz]
  have hm := stress_div h z i
  have hw := whole z
  rw [forward, Pi.sub_apply, show φ * component u i = φ • component u i by rfl,
    time_smul univ_interval hφ.smooth hi hw,
    lap_smul isOpen_univ univ_interval.unique hφ.smooth hi hw]
  simp only [flux_dx h hφ.toTest, errorSource, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  linarith only [he, congrArg (fun v : ℝ ↦ φ z * v) hm,
    show (∑ j, dx j (dx j φ) z) * component u i z = lap φ z * component u i z from rfl]

theorem cutoff_representation (h : Core u p) (hφ : LocalTest φ)
    (hz : ∀ y, φ (y, -1) = 0) (i : Fin 3) {t : ℝ} (ht : -1 < t) (hu : t ≤ 0) (x : Space) :
    φ (x, t) * u (x, t) i =
      (∑ j, ∫ s in (-1 : ℝ)..t, fluxOrbit (fluxSource φ u p i j) j t x s) +
        ∫ s in (-1 : ℝ)..t, moving (errorSource φ u p i) t x s := by
  refine flux_representation (test_mul hφ.toTest (smooth_component i h.vel))
    (flux_test h hφ.toTest i) (error_test h hφ.toTest i) ht x (fun y ↦ ?_) (fun s hs y ↦ ?_)
  · simp [hz]
  · apply cutoff_equation h hφ
    rw [unit_times]
    exact ⟨hs.1, hs.2.trans_le hu⟩

end DoubleExp.Pool.HeatKernel
