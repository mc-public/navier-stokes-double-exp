module

public import PoolProbe.VelocityPrincipal
public import PoolProbe.VelocitySeparation
import Mathlib.Tactic.Ring

/-! # Separate the quadratic term from the cutoff errors and regular pressure -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Conj Conj.Cut Smallness MeasureTheory Energy

def rimFlux (u : Velocity) (i j : Fin 3) : ScalarField :=
  -((2 : ℝ) • (dx j velocityCut * component u i))
def rimSource (u : Velocity) (p : Pressure) (i : Fin 3) : ScalarField :=
  (fun z ↦ ∑ j, (dx j velocityCut * stress u p i j) z) +
    (dt univ velocityCut + lap velocityCut) * component u i
def regularSource (p : Pressure) (i : Fin 3) : ScalarField := -(velocityCut * dx i (regularPart p))

variable {u : Velocity} {p : Pressure}

theorem rimFlux_test (h : Core u p) (i j : Fin 3) : Test univ (rimFlux u i j) :=
  ((test_mul (velocityCut_test.toTest.dx univ_interval j)
    (smooth_component i h.vel)).const_smul 2).neg

theorem rimSource_test (h : Core u p) (i : Fin 3) : Test univ (rimSource u p i) := by
  let hφ := velocityCut_test.toTest
  exact (Test.sum _ fun j ↦ test_mul (hφ.dx univ_interval j) (stress_smooth h i j)).add
    (test_mul ((hφ.dt univ_interval).add (hφ.lap univ_interval)) (smooth_component i h.vel))

theorem regularSource_test (h : Core u p) (i : Fin 3) : Test univ (regularSource p i) :=
  (test_mul velocityCut_test.toTest
    (univ_interval.spatial (regular_smooth h.pressure).contDiffOn i)).neg

theorem flux_eq (u : Velocity) (p : Pressure) (i j : Fin 3) :
    fluxSource velocityCut u p i j = principalFlux u p i j + rimFlux u i j := by
  rw [fluxSource, principalFlux, rimFlux, neg_add]

theorem error_eq (u : Velocity) (p : Pressure) (i : Fin 3) :
    errorSource velocityCut u p i = rimSource u p i + regularSource p i := by
  rw [errorSource, rimSource, regularSource, sub_eq_add_neg]

theorem lag_window_add {F G : ScalarField} (hF : Test univ F) (hG : Test univ G)
    {k : ℝ → Space → ℝ} (hk : Integrable (lag k) volume) (z : SpaceTime) :
    conv (lag k) (timeWindow (F + G)) z =
      conv (lag k) (timeWindow F) z + conv (lag k) (timeWindow G) z := by
  unfold conv
  rw [← integral_add (lag_window_integrand hF hk z) (lag_window_integrand hG hk z)]
  apply integral_congr_ae
  refine ae_of_all _ fun w ↦ ?_
  by_cases hw : z - w ∈ univ ×ˢ times 1 <;> simp [timeWindow, hw, mul_add]

theorem first_pieces (h : Core u p) (i : Fin 3) {x : Space} {t : ℝ}
    (hx : x ∈ closedBall 0 (5 / 8)) (ht : t ∈ Icc (-(25 / 64) : ℝ) 0) :
    u (x, t) i = principal u p i (x, t) +
      (∑ j, conv (lag (dKernel j)) (timeWindow (rimFlux u i j)) (x, t)) +
      conv (lag kernel) (timeWindow (rimSource u p i)) (x, t) +
      conv (lag kernel) (timeWindow (regularSource p i)) (x, t) := by
  have ha : -1 ≤ t := le_trans (by norm_num) ht.1
  have he := first_representation h i hx ht
  simp_rw [← flux_convolution (flux_test h velocityCut_test.toTest i _) _ ha ht.2 x,
    ← source_convolution (error_test h velocityCut_test.toTest i) ha ht.2 x, flux_eq, error_eq,
    lag_window_add (principal_test h i _) (rimFlux_test h i _) (causal_derivative_integrable _) _,
    lag_window_add (rimSource_test h i) (regularSource_test h i) causal_integrable _,
    Finset.sum_add_distrib] at he
  simpa only [principal, Finset.sum_apply, add_assoc] using he

end DoubleExp.Pool.HeatKernel
