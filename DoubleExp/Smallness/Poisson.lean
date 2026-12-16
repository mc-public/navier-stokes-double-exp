module

public import DoubleExp.Smallness.Interpolation
public import DoubleExp.Pressure.Tensor
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The local pressure equation and the weakly harmonic difference

The auxiliary functions are smooth everywhere, but the divergence and momentum
equations are used only on Q₁. No integrability of the pressure at infinity is
assumed. Spatial tests are supported strictly inside the ball.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Filter Metric MeasureTheory Conj Conj.Cut Energy Elliptic
open scoped Topology ENNReal

def PoissonOn (D : Set Space) (v : Space → Space) (f : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x, f x * laplace φ x) = -∑ i, ∑ j, ∫ x, v x i * v x j * mixed φ i j x

variable {u : Velocity} {p : Pressure} {z : SpaceTime} {s : ℝ}

theorem Core.row_eq (h : Core u p) (i : Fin 3) :
    EqOn (lap (component u i) - dt univ (component u i)) (row u i + dx i p) (Q 1) := by
  intro w hw
  have he := h.momentum hw i
  have hd := (h.solves.2.2 w hw).1
  rw [← flux_eq_advect i h.vel (whole w) hd] at he
  rw [Pi.sub_apply, Pi.add_apply]
  change lap (component u i) w - dt univ (component u i) w =
    (∑ j, dx j (component u i * component u j) w) + dx i p w
  linarith only [he]

theorem Core.differentiate_row (h : Core u p) (hz : z ∈ Q 1) (i : Fin 3) :
    lap (dx i (component u i)) z - dt univ (dx i (component u i)) z =
      (∑ j, dx i (dx j (tensor u i j)) z) + dx i (dx i p) z := by
  have H := univ_interval
  have hc := smooth_component i h.vel
  have hd := dx_congr isOpen_ball (h.row_eq i) i hz
  have hw := whole z
  rw [dx_sub i (H.laplacian hc) (H.temporal hc) hw, H.dx_lap hc hw i, ← H.dt_swap hc hw i,
    dx_add i isOpen_univ (row_smooth H h.vel i) (H.spatial h.pres i) hw] at hd
  unfold row at hd
  rw [dx_sum i (fun j ↦ dx j (tensor u i j))
    (fun j ↦ H.spatial (tensor_smooth h.vel i j) j) hw] at hd
  exact hd

theorem Core.pressure_equation (h : Core u p) (hz : z ∈ Q 1) : lap p z = -source u z := by
  have hd : EqOn (Spatial.div u) 0 (Q 1) := fun _ hy ↦ (h.solves.2.2 _ hy).1
  have hl : lap (Spatial.div u) z = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [dx_congr isOpen_ball (dx_congr isOpen_ball hd i) i hz]
    simp [dx]
  have ht : dt univ (Spatial.div u) z = 0 := by
    have he : (fun t ↦ Spatial.div u (z.1, t)) =ᶠ[𝓝 z.2] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz.2] with t htime using hd ⟨hz.1, htime⟩
    rw [dt, he.derivWithin_eq_of_nhds]
    simp
  have hc (i : Fin 3) := univ_interval.spatial (smooth_component i h.vel) i
  unfold Spatial.div at hl ht
  rw [lap_sum univ_interval _ hc (whole z)] at hl
  rw [time_sum univ_interval _ hc (whole z)] at ht
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ h.differentiate_row hz i
  rw [Finset.sum_sub_distrib, hl, ht, Finset.sum_add_distrib] at hh
  rw [source, lap]
  linarith only [hh]

theorem Core.poisson (h : Core u p) (hs : s ∈ times 1) :
    PoissonOn (B 1) (fun x ↦ u (x, s)) (fun x ↦ p (x, s)) := by
  intro φ hφ hk hi
  have ht : Test univ (static φ) := ⟨(hφ.comp contDiff_fst).contDiffOn, tsupport φ, hk,
    fun _ _ y hx ↦ show φ y = 0 from image_eq_zero_of_notMem_tsupport hx⟩
  have he : total (static φ * lap p) s = -total (static φ * source u) s := by
    rw [total, total, ← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    change φ x * lap p (x, s) = -(φ x * source u (x, s))
    by_cases hx : x ∈ tsupport φ
    · rw [h.pressure_equation (z := (x, s)) ⟨hi hx, hs⟩, mul_neg]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, neg_zero]
  rw [lap_parts univ_interval ht h.pres (mem_univ s), mul_comm (lap (static φ)) p,
    test_source univ_interval ht h.vel (mem_univ s)] at he
  exact he

theorem harmonic_difference {f g : Space → ℝ} {v w : Space → Space} {D : Set Space}
    (hf : Continuous f) (hg : MemLp g 2 volume) (hp : PoissonOn D v f) (hq : Poisson w g)
    (he : EqOn v w D) : Harmonic D (f - g) := by
  intro φ hφ hk hs
  have hi : Integrable (fun x ↦ f x * laplace φ x) volume :=
    (hf.mul (laplace_smooth hφ).continuous).integrable_of_hasCompactSupport
      (laplace_compact hk).mul_left
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub hi (pairing_integrable hg hφ hk), hp φ hφ hk hs, hq φ hφ hk, sub_eq_zero]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ same_source he hs i j)

end DoubleExp.Smallness
