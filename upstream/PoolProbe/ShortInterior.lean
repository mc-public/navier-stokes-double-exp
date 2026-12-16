module

public import PoolProbe.ShortHeat
public import PoolProbe.VelocitySeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A spatially localized derivative estimate with a free time parameter

There is no second derivative of the kernel here. The mixed term with a
derivative of the solution is kept, with coefficient `O(η)`; the same small
`η` will be used for all components and all scales in the absorption step.
-/

public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open Set Metric Real Conj Conj.Cut Smallness Energy

variable {f : ScalarField} {V G F K η : ℝ} {z : SpaceTime}

theorem interior_coefficients : ∃ K : ℝ, 0 < K ∧ ∀ z : SpaceTime,
    (∀ j, ‖dx j (static χ) z‖ ≤ K) ∧ ‖lap (static χ) z‖ ≤ K := by
  obtain ⟨M, hm, hd⟩ := χ_bound
  have hh := χ_test.lap univ_interval
  obtain ⟨L, hl⟩ := (hh.supp.slice (mem_univ 0)).exists_bound_of_continuous
    (slice_continuous hh.smooth (mem_univ 0))
  refine ⟨max M L, hm.trans_le (le_max_left _ _), fun z ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · have h := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖dx i (static χ) z‖) (Finset.mem_univ j)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt h).trans ((hd z).trans (le_max_left _ _)))
  · exact (hl z.1).trans (le_max_right _ _)

theorem interior_product (hf : Smooth univ f) (z : SpaceTime) :
    forward (localize χ f) z = χ z.1 * forward f z - lap (static χ) z * f z -
      2 * ∑ j, dx j (static χ) z * dx j f z := by
  have ht : dt univ (static χ) z = 0 := by simp [dt, static]
  rw [forward, Pi.sub_apply, localize, time_smul univ_interval χ_test.smooth hf (whole z),
    lap_smul isOpen_univ univ_interval.unique χ_test.smooth hf (whole z), ht, forward, Pi.sub_apply]
  simp only [smul_eq_mul, zero_mul, add_zero]
  change χ z.1 * _ - (χ z.1 * _ + _ + _) = _
  ring

theorem interior_source (hf : Smooth univ f) (hk : 0 < K)
    (hc : (∀ j, ‖dx j (static χ) z‖ ≤ K) ∧ ‖lap (static χ) z‖ ≤ K)
    (hv : 0 ≤ V) (hg : 0 ≤ G) (hF : 0 ≤ F)
    (hb : z.1 ∈ B 1 → ‖f z‖ ≤ V ∧ (∀ j, ‖dx j f z‖ ≤ G) ∧ ‖forward f z‖ ≤ F) :
    ‖localize χ f z‖ ≤ V ∧ ‖forward (localize χ f) z‖ ≤ F + K * V + 6 * K * G := by
  by_cases hx : z.1 ∈ B 1
  · obtain ⟨h₁, h₂, h₃⟩ := hb hx
    have hχ : ‖χ z.1‖ ≤ 1 := by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
    constructor
    · change ‖χ z.1 * f z‖ ≤ V
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans h₁
    · have hs : ‖∑ j, dx j (static χ) z * dx j f z‖ ≤ 3 * (K * G) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ K * G)
          (fun j _ ↦ ?_)).trans_eq ?_)
        · rw [norm_mul]
          exact mul_le_mul (hc.1 j) (h₂ j) (norm_nonneg _) hk.le
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [interior_product hf]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans h₃
      · rw [norm_mul]
        exact mul_le_mul hc.2 h₁ (norm_nonneg _) hk.le
      · rw [norm_mul, Real.norm_ofNat]
        linarith only [hs]
  · have he := χ_outer (x := z.1) (fun h ↦ hx (ball_subset_ball radius_lt.le h))
    have hz := local_zero (z := z) f he
    have ht : dt univ (localize χ f) z = 0 := by
      simp [dt, localize, static, show χ z.1 = 0 from he.eq_of_nhds]
    have hl := hz.2.2 univ
    rw [backwardHeat, ht, zero_add] at hl
    rw [hz.1, norm_zero, forward, Pi.sub_apply, ht, hl, sub_zero, norm_zero]
    exact ⟨hv, by positivity⟩

theorem short_algebra (hk : 0 < K) (hv : 0 ≤ V) (hg : 0 ≤ G) (hF : 0 ≤ F)
    (hη : 0 < η) (hl : η ≤ 1) :
    V / η + η * (F + K * V + 6 * K * G) ≤ (1 + 6 * K) * (V / η + η * (G + F)) := by
  have he : η * V ≤ V / η := by
    rw [le_div_iff₀ hη, mul_right_comm, ← pow_two]
    exact mul_le_of_le_one_left hv (pow_le_one₀ hη.le hl)
  linarith only [mul_le_mul_of_nonneg_left he hk.le,
    show 0 ≤ K * (V / η) by positivity, show 0 ≤ η * G by positivity,
    show 0 ≤ K * η * F by positivity]

theorem short_interior : ∃ H : ℝ, 0 < H ∧ ∀ {f : ScalarField} {V G F η : ℝ}, Smooth univ f →
    0 ≤ V → 0 ≤ G → 0 ≤ F → 0 < η → η ≤ 1 →
    (∀ s ∈ Ioo 0 (η ^ 2), ∀ y ∈ B 1, ‖f (y, s)‖ ≤ V ∧
      (∀ j, ‖dx j f (y, s)‖ ≤ G) ∧ ‖forward f (y, s)‖ ≤ F) →
    ∀ i, ‖dx i f (0, η ^ 2)‖ ≤ H * (V / η + η * (G + F)) := by
  obtain ⟨K, hk, hc⟩ := interior_coefficients
  obtain ⟨H, hh, hd⟩ := short_gradient
  refine ⟨H * (1 + 6 * K), by positivity, ?_⟩
  intro f V G F η hf hv hg hF hη hl hb i
  have ht : Test univ (localize χ f) := test_mul χ_test hf
  have h := hd ht hv (by positivity : 0 ≤ F + K * V + 6 * K * G) hη
    (fun s hs y ↦ interior_source hf hk (hc (y, s)) hv hg hF (hb s hs y)) 0 i
  rw [(localize_same (z := (0, η ^ 2)) f χ.eventuallyEq_one).2.1 i] at h
  rw [mul_assoc H]
  exact h.trans (mul_le_mul_of_nonneg_left (short_algebra hk hv hg hF hη hl) hh.le)

end DoubleExp.Pool.HeatKernel
