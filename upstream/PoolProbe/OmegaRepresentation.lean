module

public import PoolProbe.OmegaEquation
public import PoolProbe.NestedCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Localized heat potential for the divergence-form vorticity equation -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Smallness Conj Conj.Cut Energy

def cutFlux (φ f : ScalarField) (F : Fin 3 → ScalarField) (j : Fin 3) :=
  φ * F j - (2 : ℝ) • (dx j φ * f)

def cutSource (φ f : ScalarField) (F : Fin 3 → ScalarField) :=
  (dt univ φ + lap φ) * f - (fun z ↦ ∑ j, (dx j φ * F j) z)

variable {φ f : ScalarField} {F : Fin 3 → ScalarField} {ρ R : ℝ} {u : Velocity} {p : Pressure}

theorem cutFlux_test (hφ : Test univ φ) (hf : Smooth univ f) (hF : ∀ j, Smooth univ (F j))
    (j : Fin 3) : Test univ (cutFlux φ f F j) :=
  (test_mul hφ (hF j)).sub ((test_mul (hφ.dx univ_interval j) hf).const_smul 2)

theorem cutSource_test (hφ : Test univ φ) (hf : Smooth univ f) (hF : ∀ j, Smooth univ (F j)) :
    Test univ (cutSource φ f F) :=
  (test_mul ((hφ.dt univ_interval).add (hφ.lap univ_interval)) hf).sub
    (Test.sum _ fun j ↦ test_mul (hφ.dx univ_interval j) (hF j))

theorem cutFlux_dx (hφ : Test univ φ) (hf : Smooth univ f) (hF : ∀ j, Smooth univ (F j))
    (j : Fin 3) (z : SpaceTime) : dx j (cutFlux φ f F j) z =
      φ z * dx j (F j) z + dx j φ z * F j z -
        2 * (dx j φ z * dx j f z + dx j (dx j φ) z * f z) := by
  have hd := univ_interval.spatial hφ.smooth j
  have ha : Smooth univ (φ * F j) := hφ.smooth.mul (hF j)
  have hb : Smooth univ (dx j φ * f) := hd.mul hf
  have hc : Smooth univ ((2 : ℝ) • (dx j φ * f)) := hb.const_smul (2 : ℝ)
  rw [cutFlux, dx_sub j ha hc (whole z), dx_mul j hφ.smooth (hF j) (whole z),
    space_const 2 hb (whole z) j, dx_mul j hd hf (whole z), smul_eq_mul]

theorem cut_divergence (hφ : Test univ φ) (hf : Smooth univ f) (hF : ∀ j, Smooth univ (F j))
    (z : SpaceTime) : forward (φ * f) z =
      (∑ j, dx j (cutFlux φ f F j) z) + cutSource φ f F z +
        φ z * (forward f z - ∑ j, dx j (F j) z) := by
  rw [forward, Pi.sub_apply, show φ * f = φ • f by rfl,
    time_smul univ_interval hφ.smooth hf (whole z),
    lap_smul isOpen_univ univ_interval.unique hφ.smooth hf (whole z)]
  simp only [cutFlux_dx hφ hf hF, cutSource, forward, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold lap
  ring

def omegaFlux (φ : ScalarField) (u : Velocity) (i : Fin 3) :=
  cutFlux φ (component (curl u) i) (omegaTensor u i)

def omegaSource (φ : ScalarField) (u : Velocity) (i : Fin 3) :=
  cutSource φ (component (curl u) i) (omegaTensor u i)

theorem omegaFlux_test (hφ : Test univ φ) (hu : Smooth univ u) (i j : Fin 3) :
    Test univ (omegaFlux φ u i j) :=
  cutFlux_test hφ (smooth_component i (omega_smooth hu)) (omegaTensor_smooth hu i) j

theorem omegaSource_test (hφ : Test univ φ) (hu : Smooth univ u) (i : Fin 3) :
    Test univ (omegaSource φ u i) :=
  cutSource_test hφ (smooth_component i (omega_smooth hu)) (omegaTensor_smooth hu i)

theorem omega_cut_equation (h : Core u p) (hφ : NestedCut ρ R φ) (hR : 0 < R) (hl : R ≤ 1)
    (i : Fin 3) (z : SpaceTime) (ht : z.2 ∈ times 1) :
    forward (φ * component (curl u) i) z =
      (∑ j, dx j (omegaFlux φ u i j) z) + omegaSource φ u i z := by
  rw [cut_divergence hφ.toTest (smooth_component i (omega_smooth h.vel))
    (omegaTensor_smooth h.vel i) z]
  unfold omegaFlux omegaSource
  by_cases hz : z ∈ Q R
  · rw [omega_divergence h (Q_sub hR hl hz), sub_self, mul_zero, add_zero]
  · rw [(hφ.outer z ht hz).1, zero_mul, add_zero]

def omegaPotential (φ : ScalarField) (u : Velocity) (i : Fin 3) : ScalarField :=
  (∑ j, conv (lag (dKernel j)) (timeWindow (omegaFlux φ u i j))) +
    conv (lag kernel) (timeWindow (omegaSource φ u i))

theorem omega_representation (h : Core u p) (hφ : NestedCut ρ R φ) (hρ : 0 < ρ) (hr : ρ < R)
    (hl : R ≤ 1) (i : Fin 3) (z : SpaceTime) (hz : z ∈ Q ρ) :
    curl u z i = omegaPotential φ u i z := by
  have ht : z.2 ∈ Ioo (-1 : ℝ) 0 := by
    rw [← unit_times]
    exact time_subset hρ (hr.le.trans hl) hz.2
  have hv := test_mul hφ.toTest (smooth_component i (omega_smooth h.vel))
  have hF := omegaFlux_test hφ.toTest h.vel i
  have hG := omegaSource_test hφ.toTest h.vel i
  have he := flux_representation hv hF hG ht.1 z.1 (fun y ↦ by simp [hφ.lower])
    (fun s hs y ↦ omega_cut_equation h hφ (hρ.trans hr) hl i (y, s) (by
      rw [unit_times]; exact ⟨hs.1, hs.2.trans ht.2⟩))
  rw [Pi.mul_apply, hφ.inner z hz, one_mul] at he
  simp_rw [← flux_convolution (hF _) _ ht.1.le ht.2.le z.1,
    ← source_convolution hG ht.1.le ht.2.le z.1] at he
  simp only [omegaPotential, Pi.add_apply, Finset.sum_apply]
  exact he

end DoubleExp.Pool.HeatKernel
