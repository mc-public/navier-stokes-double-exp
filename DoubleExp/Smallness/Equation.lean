module

public import DoubleExp.Smallness.Measure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covariance of the local equations without a global extension assumption

Only neighborhoods in the original open cylinder are used to differentiate the
pullback. Equality of first derivatives is used on an open spatial set before
differentiating again. The momentum equation stays in tensor divergence form.
-/

public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
  {y : Space} {b r : ℝ} {z : SpaceTime} {u : Velocity} {p : Pressure}

theorem time_maps (b : ℝ) (hr : 0 < r) : MapsTo (clock b r) (times 1) (Ioo (b - r ^ 2) b) := by
  apply mapsTo_iff_subset_preimage.mpr
  simpa only [one_mul] using (time_preimage b 1 hr).ge

theorem image_smooth (y : Space) (b r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Scale.image y b r) := by
  unfold Scale.image Parabolic.point clock
  fun_prop

theorem local_smooth (hr : 0 < r) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (cylinder y b r)) (k : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scaled y b r k f) (Q 1) :=
  (hf.comp (image_smooth y b r).contDiffOn (maps_one y b hr)).const_smul k

theorem local_dx (hr : 0 < r) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (cylinder y b r))
    (hz : z ∈ Q 1) (k : ℝ) (i : Fin 3) :
    dx i (scaled y b r k f) z = (k * r) • dx i f (Scale.image y b r z) := by
  have hx : HasFDerivAt (place y r) (r • ContinuousLinearMap.id ℝ Space) z.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) z.1).const_smul r).const_add y
  have hy := maps_one y b hr hz
  have hd := (slice_differentiable isOpen_ball hf hy).hasFDerivAt
  have hh := (hd.comp z.1 hx).const_smul k
  refine (congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hh.fderiv).trans ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, mul_smul]
  rfl

theorem local_dt (hr : 0 < r) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (cylinder y b r))
    (hz : z ∈ Q 1) (k : ℝ) :
    dt (times 1) (scaled y b r k f) z =
      (k * r ^ 2) • dt (Ioo (b - r ^ 2) b) f (Scale.image y b r z) := by
  have he := has_dt isOpen_Ioo.uniqueDiffOn hf (maps_one y b hr hz)
  have ht := (he.scomp z.2 (clock_deriv b r z.2).hasDerivWithinAt (time_maps b hr)).const_smul k
  rw [mul_smul]
  exact ht.derivWithin (isOpen_Ioo.uniqueDiffOn z.2 hz.2)

theorem local_twice (hr : 0 < r) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (cylinder y b r))
    (hz : z ∈ Q 1) (k : ℝ) (i j : Fin 3) :
    dx i (dx j (scaled y b r k f)) z =
      (k * r * r) • dx i (dx j f) (Scale.image y b r z) := by
  have he : EqOn (dx j (scaled y b r k f)) (scaled y b r (k * r) (dx j f)) (Q 1) :=
    fun _ hw ↦ local_dx hr hf hw k j
  rw [dx_congr isOpen_ball he i hz]
  exact local_dx hr (smooth_dx j isOpen_ball isOpen_Ioo.uniqueDiffOn hf) hz _ i

theorem local_lap (hr : 0 < r) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (cylinder y b r))
    (hz : z ∈ Q 1) : lap (scaled y b r r f) z = r ^ 3 • lap f (Scale.image y b r z) := by
  rw [lap, lap, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [local_twice hr hf hz, show r * r * r = r ^ 3 by ring]

theorem local_component (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (cylinder y b r)) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (component u i) (cylinder y b r) := (contDiffOn_piLp 2).mp hu i

theorem local_transport (hr : 0 < r) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (cylinder y b r))
    (hz : z ∈ Q 1) (i : Fin 3) :
    let v := velocity y b r u
    (∑ j, dx j (component v i * component v j) z) =
      r ^ 3 * ∑ j, dx j (component u i * component u j) (Scale.image y b r z) := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) (component u i * component u j) (cylinder y b r) :=
    (local_component hu i).mul (local_component hu j)
  rw [flux, local_dx hr hh hz, ← pow_succ, smul_eq_mul]

theorem unit_solution (hr : 0 < r) (h : LocalSolution u p y b r) :
    LocalSolution (velocity y b r u) (pressure y b r p) 0 0 1 := by
  obtain ⟨hu, hp, he⟩ := h
  refine ⟨local_smooth hr hu _, local_smooth hr hp _, ?_⟩
  intro z hz
  obtain ⟨hd, hm⟩ := he _ (maps_one y b hr hz)
  let v := velocity y b r u
  constructor
  · change (∑ i, dx i (component v i) z) = 0
    refine Eq.trans (b := (r * r) * ∑ i, dx i (component u i) (Scale.image y b r z)) ?_
      (mul_eq_zero_of_right _ hd)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ local_dx hr (local_component hu i) hz r i
  intro i
  change dt (times 1) (component v i) z - lap (component v i) z +
    (∑ j, dx j (component v i * component v j) z) + dx i (scaled y b r (r ^ 2) p) z = 0
  have hi := local_component hu i
  unfold v
  rw [local_transport hr hu hz, velocity_component, local_dt hr hi hz, local_lap hr hi hz,
    local_dx hr hp hz, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← pow_succ,
    show r * r ^ 2 = r ^ 3 by ring, ← mul_sub, ← mul_add, ← mul_add]
  exact mul_eq_zero_of_right _ (hm i)

theorem local_curl (hr : 0 < r) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (cylinder y b r))
    (hz : z ∈ Q 1) : curl (velocity y b r u) z = scaled y b r (r ^ 2) (curl u) z := by
  change curl (scaled y b r r u) z = r ^ 2 • curl u (Scale.image y b r z)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [curl, local_dx hr hu hz] <;> ring

theorem local_size_mul (hr : 0 < r) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (cylinder y b r))
    (hz : z ∈ Q 1) (ρ : ℝ) :
    scaledSize (velocity y b r u) ρ z = scaledSize u (ρ * r) (Scale.image y b r z) := by
  let v := velocity y b r u
  let w := Scale.image y b r z
  have he : EqOn (curl v) (scaled y b r (r ^ 2) (curl u)) (Q 1) :=
    fun _ hw ↦ local_curl hr hu hw
  have hd : gradientColumns v z = r ^ 2 • gradientColumns u w := by
    apply PiLp.ext
    intro i
    rw [pow_two]
    exact local_dx hr hu hz r i
  have hh : gradientColumns (curl v) z = r ^ 3 • gradientColumns (curl u) w := by
    apply PiLp.ext
    intro i
    change dx i (curl v) z = r ^ 3 • dx i (curl u) w
    have hs := curl_smooth isOpen_ball isOpen_Ioo.uniqueDiffOn hu
    rw [dx_congr isOpen_ball he i hz, local_dx hr hs hz, ← pow_succ]
  have hv : ‖v z‖ = r * ‖u w‖ := norm_smul_of_nonneg hr.le _
  have hw : ‖curl v z‖ = r ^ 2 * ‖curl u w‖ := by
    rw [he hz]
    exact norm_smul_of_nonneg (sq_nonneg _) _
  change scaledSize v ρ z = scaledSize u (ρ * r) w
  simp only [scaledSize, ← gradientColumns_norm, hv, hw, hd, hh,
    norm_smul_of_nonneg (sq_nonneg r), norm_smul_of_nonneg (pow_pos hr 3).le]
  ring

end DoubleExp.Smallness
