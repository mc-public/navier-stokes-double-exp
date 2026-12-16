module

public import PoolProbe.HeatTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interior gradient by a short time window

For a spatially compact field `f` use `s f(s)` in the zero-initial-data
formula. Its source is `f(s) + s Df(s)`. On `0 < s < η²` this gives an
adjustable coefficient `η` in front of the bound for the source of `f`.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set MeasureTheory Real Conj Conj.Cut Smallness Elliptic Energy

def timed (f : ScalarField) : ScalarField := Prod.snd * f

variable {f : ScalarField}

theorem timed_test (hf : Test univ f) : Test univ (timed f) := by
  rw [timed, mul_comm]
  exact test_mul hf contDiff_snd.contDiffOn

theorem timed_dx (hf : Test univ f) (i : Fin 3) (z : SpaceTime) :
    dx i (timed f) z = z.2 * dx i f z := by
  have hs : Smooth univ (Prod.snd : ScalarField) := contDiff_snd.contDiffOn
  rw [timed, dx_mul i hs hf.smooth (whole z)]
  simp [dx]

theorem timed_forward (hf : Test univ f) (z : SpaceTime) :
    forward (timed f) z = f z + z.2 * forward f z := by
  have hs : Smooth univ (Prod.snd : ScalarField) := contDiff_snd.contDiffOn
  have ht : dt univ (Prod.snd : ScalarField) z = 1 := by simp [dt]
  have hx (i : Fin 3) (w : SpaceTime) : dx i (Prod.snd : ScalarField) w = 0 := by simp [dx]
  have hl : lap (Prod.snd : ScalarField) z = 0 := by
    unfold lap
    simp only [show ∀ i, dx i (Prod.snd : ScalarField) = 0 from fun i ↦ funext (hx i)]
    simp [dx]
  rw [forward, Pi.sub_apply, show timed f = (Prod.snd : ScalarField) • f from rfl,
    time_smul univ_interval hs hf.smooth (whole z),
    lap_smul isOpen_univ univ_interval.unique hs hf.smooth (whole z), ht, hl, forward, Pi.sub_apply]
  simp only [hx, smul_eq_mul, zero_mul, one_mul, Finset.sum_const_zero]
  ring

theorem zero_gradient : ∃ H : ℝ, 0 < H ∧ ∀ {f : ScalarField} {M T : ℝ},
    Test univ f → (∀ y, f (y, 0) = 0) → 0 ≤ M → 0 < T →
    (∀ s ∈ Ioo 0 T, ∀ y, ‖forward f (y, s)‖ ≤ M) → ∀ (x : Space) (i : Fin 3),
      ‖dx i f (x, T)‖ ≤ H * M * √T := by
  obtain ⟨H, hH, h⟩ := duhamel_gradient
  refine ⟨H, hH, ?_⟩
  intro f M T hf hzero hm ht hb x i
  let g := slice (forward f)
  have hc := (forward_test hf).smooth
  rw [Smooth, strip, univ_prod_univ] at hc
  have hg : Continuous g.uncurry := (contDiffOn_univ.mp hc).continuous.comp
    (continuous_snd.prodMk continuous_fst)
  have ha : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖g s y‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ae_of_all _ (hb s hs)
  have hgrad := h hg.stronglyMeasurable ha hm ht x
  have he : (fun y ↦ f (y, T)) = (fun y ↦ ∫ s in (0 : ℝ)..T, orbit (g s) (T - s) y) :=
    funext fun y ↦ representation hf ht y hzero
  change ‖fderiv ℝ (fun y ↦ f (y, T)) x (EuclideanSpace.single i 1)‖ ≤ _
  rw [he]
  refine ((fderiv ℝ _ x).le_opNorm _).trans ?_
  rw [show ‖(EuclideanSpace.single i 1 : Space)‖ = 1 by simp [EuclideanSpace.single], mul_one]
  exact hgrad

theorem short_gradient : ∃ H : ℝ, 0 < H ∧ ∀ {f : ScalarField} {V F η : ℝ},
    Test univ f → 0 ≤ V → 0 ≤ F → 0 < η →
    (∀ s ∈ Ioo 0 (η ^ 2), ∀ y, ‖f (y, s)‖ ≤ V ∧ ‖forward f (y, s)‖ ≤ F) →
      ∀ (x : Space) (i : Fin 3), ‖dx i f (x, η ^ 2)‖ ≤ H * (V / η + η * F) := by
  obtain ⟨H, hH, h⟩ := zero_gradient
  refine ⟨H, hH, ?_⟩
  intro f V F η hf hv hF hη hb x i
  have he (s : ℝ) (hs : s ∈ Ioo 0 (η ^ 2)) (y : Space) :
      ‖forward (timed f) (y, s)‖ ≤ V + η ^ 2 * F := by
    rw [timed_forward hf]
    refine (norm_add_le _ _).trans (add_le_add (hb s hs y).1 ?_)
    rw [norm_mul, Real.norm_of_nonneg hs.1.le]
    exact mul_le_mul hs.2.le (hb s hs y).2 (norm_nonneg _) (sq_nonneg _)
  have hd := h (timed_test hf) (fun y ↦ by simp [timed]) (by positivity) (by positivity) he x i
  rw [timed_dx hf, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.sqrt_sq hη.le] at hd
  apply le_of_mul_le_mul_left _ (pow_pos hη 2)
  exact hd.trans_eq (by field_simp)

end DoubleExp.Pool.HeatKernel
