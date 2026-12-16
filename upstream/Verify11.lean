import PoolProbe.Regularity
import DoubleExp.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent statement check for Theorem 1.1, manuscript §1.

After building both libraries, run `python scripts/verify11.py` from the project root.
The specification below uses no project predicates. It uses coordinate arrays, a single
closed interval, ordinary line derivatives, a time supremum of spatial cubic integrals,
and two pointwise inequalities of real numbers at the terminal time.
-/

noncomputable section
namespace Verify11

open Set MeasureTheory
open scoped ENNReal NNReal

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Y := X × ℝ
abbrev Vector := Y → X
abbrev Scalar := Y → ℝ
abbrev Axis := Option (Fin 3)

def e (j : Fin 3) : X := EuclideanSpace.single j 1

def axis : Axis → Y
  | none => (0, 1)
  | some j => (e j, 0)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partialX (j : Fin 3) (f : Y → E) (z : Y) : E :=
  deriv (fun h : ℝ ↦ f (z.1 + h • e j, z.2)) 0

def equation (u : Vector) (p : Scalar) (T : ℝ) : Prop :=
  ∀ x : X, ∀ t ∈ Icc 0 T,
    (∑ j, partialX j (fun z ↦ u z j) (x, t)) = 0 ∧
    ∀ i : Fin 3, HasDerivWithinAt (fun s ↦ u (x, s) i)
      ((∑ j, partialX j (partialX j (fun z ↦ u z i)) (x, t)) -
        (∑ j, partialX j (fun z ↦ u z i * u z j) (x, t)) - partialX i p (x, t)) (Icc 0 T) t

def step (T : ℝ) (j : Axis) (f : Y → E) (z : Y) : E :=
  match j with
  | none => derivWithin (fun s ↦ f (z.1, s)) (Icc 0 T) z.2
  | some i => partialX i f z

-- All ordered words of length n in the three space directions and the time direction.
-- At n = 0 there is one word, the empty one.
def mixed (T : ℝ) : (n : ℕ) → (Fin n → Axis) → (Y → E) → Y → E
  | 0, _, f => f
  | n + 1, w, f => mixed T n (fun i ↦ w i.castSucc) (step T (w (Fin.last n)) f)

def squaredArray (f : Y → E) (T : ℝ) (n : ℕ) (z : Y) : ℝ :=
  ∑ w : Fin n → Axis, ‖mixed T n w f z‖ ^ 2

def smoothEnergy (f : Y → E) (T : ℝ) : Prop :=
  let S := (univ : Set X) ×ˢ Icc (0 : ℝ) T
  (∀ k : ℕ, ContDiffOn ℝ k f S) ∧
  ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
    (∫⁻ x : X, ENNReal.ofReal (squaredArray f T n (x, t))) ≤ ENNReal.ofReal K

def classical (u : Vector) (p : Scalar) (T : ℝ) : Prop :=
  smoothEnergy u T ∧ smoothEnergy p T ∧ equation u p T

def cubic (u : Vector) (T A : ℝ) : Prop :=
  (⨆ t ∈ Icc 0 T, ∫⁻ x : X, ENNReal.ofReal (‖u (x, t)‖ ^ 3)) ≤ ENNReal.ofReal (A ^ 3)

def statement : Prop :=
  ∃ A₀ C : ℝ, 2 ≤ A₀ ∧ 2 ≤ C ∧ ∀ T A : ℝ, ∀ u : Vector, ∀ p : Scalar,
    0 < T → 2 ≤ A → classical u p T → cubic u T A →
    (∀ x : X, Real.sqrt T * ‖u (x, T)‖ ≤ Real.exp (Real.exp (C * A ^ (18014398509482341 : ℕ)))) ∧
    (A₀ ≤ A → ∀ x : X, Real.sqrt T * ‖u (x, T)‖ ≤
      2 * Real.sqrt 2 * Real.exp (9007199254741172 * A ^ 3 * Real.log A *
        Real.exp (A ^ (18014398509482341 : ℕ))))

/-! The bridges start here. -/

open DoubleExp

abbrev Jet (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Y) E

def arraySq {n : ℕ} (L : Jet n E) : ℝ :=
  ∑ w : Fin n → Axis, ‖L (fun i ↦ axis (w i))‖ ^ 2

theorem euclidean (x : X) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := EuclideanSpace.real_norm_sq_eq x

theorem lebesgue : MeasurePreserving (fun x : X ↦ x.ofLp) volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

theorem powers : D₀ = 4503599627370496 ∧ F₀ = 9007199254741167 ∧
    P₀ = 9007199254741172 ∧ Q₀ = 18014398509482341 := by decide

def coeff (z : Y) : Axis → ℝ
  | none => z.2
  | some j => z.1 j

theorem expand (z : Y) : ∑ j, coeff z j • axis j = z := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, coeff, axis, smul_zero, zero_add]
    exact (Spatial.expand z.1).symm
  · simp [coeff, axis, Prod.snd_sum]

theorem coeff_bound (z : Y) (j : Axis) : ‖coeff z j‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  cases j with
  | none => exact le_max_right _ _
  | some j => exact (PiLp.norm_apply_le z.1 j).trans (le_max_left _ _)

theorem axis_unit (j : Axis) : ‖axis j‖ = 1 := by
  cases j <;> simp [axis, e, Prod.norm_def, EuclideanSpace.single]

variable {n : ℕ}

theorem array_upper (L : Jet n E) :
    arraySq L ≤ Fintype.card (Fin n → Axis) * ‖L‖ ^ 2 := by
  unfold arraySq
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖L‖ ^ 2) (fun w _ ↦ ?_)).trans_eq ?_
  · apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [axis_unit, Finset.prod_const_one, mul_one] using
      L.le_opNorm (fun i ↦ axis (w i))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem entry_bound (L : Jet n E) (w : Fin n → Axis) :
    ‖L (fun i ↦ axis (w i))‖ ≤ Real.sqrt (arraySq L) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun v : Fin n → Axis ↦ ‖L (fun i ↦ axis (v i))‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w))

theorem array_lower (L : Jet n E) :
    ‖L‖ ^ 2 ≤ (Fintype.card (Fin n → Axis) : ℝ) ^ 2 * arraySq L := by
  have hn : 0 ≤ arraySq L := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : ‖L‖ ≤ (Fintype.card (Fin n → Axis) : ℝ) * Real.sqrt (arraySq L) := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    have hv : L v = ∑ w : Fin n → Axis, L (fun i ↦ coeff (v i) (w i) • axis (w i)) := by
      simpa only [expand] using L.map_sum (α := fun _ ↦ Axis) (fun i j ↦ coeff (v i) j • axis j)
    rw [hv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ Real.sqrt (arraySq L) * ∏ i, ‖v i‖) (fun w _ ↦ ?_)).trans_eq ?_)
    · rw [L.map_smul_univ (fun i ↦ coeff (v i) (w i)) (fun i ↦ axis (w i)),
        norm_smul, norm_prod, mul_comm]
      exact mul_le_mul (entry_bound L w) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ coeff_bound (v i) (w i))) (by positivity) (Real.sqrt_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hn])

theorem order_zero (f : Y → E) (S : Set Y) (z : Y) :
    arraySq (iteratedFDerivWithin ℝ 0 f S z) = ‖f z‖ ^ 2 := by
  simp [arraySq, iteratedFDerivWithin_zero_apply]

theorem compare_integrals {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} {a : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : Continuous g)
    (ha : ∀ x, a x ≤ c * ‖g x‖ ^ 2) :
    (∫⁻ x, ENNReal.ofReal (a x)) ≤ ENNReal.ofReal c * eLpNorm g 2 volume ^ 2 := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0)
    (hg.aestronglyMeasurable (μ := volume))
  norm_num [ENNReal.rpow_ofNat] at he
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (ha x)).trans_eq ?_
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem compare_back {g : X → Jet n E} (hg : Continuous g) :
    eLpNorm g 2 volume ^ 2 ≤ ENNReal.ofReal ((Fintype.card (Fin n → Axis) : ℝ) ^ 2) *
      ∫⁻ x, ENNReal.ofReal (arraySq (g x)) := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0)
    (hg.aestronglyMeasurable (μ := volume))
  norm_num [ENNReal.rpow_ofNat] at he
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (array_lower (g x))

variable {a b T A : ℝ} {u : Vector} {p : Scalar}

theorem line_eq {f : Y → E} (hf : Conj.Smooth (Icc 0 T) f) (j : Fin 3) {z : Y}
    (hz : z ∈ strip (Icc 0 T)) : partialX j f z = dx j f z := by
  have hd := (slice_differentiable isOpen_univ hf hz).hasFDerivAt
  have hv := ((hasDerivAt_id' (0 : ℝ)).smul_const (e j)).const_add z.1
  rw [one_smul] at hv
  exact (hd.comp_hasDerivAt_of_eq 0 hv (by simp)).deriv

theorem step_eq (ht : 0 < T) {f : Y → E} (hf : Conj.Smooth (Icc 0 T) f) (j : Axis) :
    EqOn (step T j f) (fun z ↦ fderivWithin ℝ f (strip (Icc 0 T)) z (axis j))
      (strip (Icc 0 T)) := by
  intro z hz
  cases j with
  | none => exact dt_within (uniqueDiffOn_Icc ht) hf hz
  | some i => exact (line_eq hf i hz).trans (dx_within i isOpen_univ hf hz)

theorem mixed_eq (ht : 0 < T) {f : Y → E} (hf : Conj.Smooth (Icc 0 T) f)
    {z : Y} (hz : z ∈ strip (Icc 0 T)) (w : Fin n → Axis) :
    mixed T n w f z = iteratedFDerivWithin ℝ n f (strip (Icc 0 T)) z (fun i ↦ axis (w i)) := by
  induction n generalizing f with
  | zero => simp [mixed, iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    have hu := (Conj.interval_closed ht).strip_unique
    have hd : Conj.Smooth (Icc 0 T) (fderivWithin ℝ f (strip (Icc 0 T))) :=
      hf.fderivWithin hu (by simp)
    have he := step_eq ht hf (w (Fin.last n))
    have hs : Conj.Smooth (Icc 0 T) (step T (w (Fin.last n)) f) :=
      (hd.clm_apply contDiffOn_const).congr he
    rw [mixed, ih hs, iteratedFDerivWithin_congr he hz n,
      iteratedFDerivWithin_clm_apply_const_apply hu hd (by simp) hz,
      iteratedFDerivWithin_succ_apply_right hu hz]
    rfl

theorem array_eq (ht : 0 < T) {f : Y → E} (hf : Conj.Smooth (Icc 0 T) f)
    (k : ℕ) {t : ℝ} (ht' : t ∈ Icc 0 T) (x : X) :
    squaredArray f T k (x, t) = arraySq (iteratedFDerivWithin ℝ k f (strip (Icc 0 T)) (x, t)) := by
  have hz : (x, t) ∈ strip (Icc 0 T) := ⟨mem_univ _, ht'⟩
  simp only [squaredArray, arraySq, mixed_eq ht hf hz]

theorem energy_iff (ht : 0 < T) (f : Y → E) :
    SmoothL2 f (Icc 0 T) ↔ smoothEnergy f T := by
  constructor
  · intro h
    refine ⟨contDiffOn_infty.mp h.1, fun k ↦ ?_⟩
    obtain ⟨K, hk, hb⟩ := Spatial.jet_uniform ht h k
    let C : ℝ := Fintype.card (Fin k → Axis)
    have hc : 0 ≤ C := by unfold C; positivity
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (ENNReal.pow_ne_top hk.ne
      (n := 2))
    refine ⟨(ENNReal.ofReal C * K ^ 2).toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t htime
    simp_rw [array_eq ht h.1 k htime]
    have hm := Scale.jet_continuous (Conj.interval_closed ht) h.1 htime k
    exact (compare_integrals hc hm (fun x ↦ array_upper _)).trans
      ((mul_le_mul_right (ENNReal.pow_le_pow_left (hb t htime)) _).trans_eq
        (ENNReal.ofReal_toReal hfin).symm)
  · rintro ⟨hs, hb⟩
    have hf : Conj.Smooth (Icc 0 T) f := contDiffOn_infty.mpr hs
    refine ⟨hf, fun k ↦ ?_⟩
    obtain ⟨K, hk, h⟩ := hb k
    let D : ℝ := (Fintype.card (Fin k → Axis) : ℝ) ^ 2
    have hd : 0 ≤ D := sq_nonneg _
    refine ⟨ENNReal.ofReal (Real.sqrt (D * K)), ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, h] with t ht' hbound
    simp_rw [array_eq ht hf k ht'] at hbound
    have hm := Scale.jet_continuous (Conj.interval_closed ht) hf ht' k
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg hd hk), ENNReal.ofReal_mul hd]
    exact (compare_back hm).trans (mul_le_mul_right hbound _)

theorem restrict_energy (ht : 0 < T) (hab : a < b) (hi : Icc a b ⊆ Icc 0 T)
    {f : Y → E} (hf : SmoothL2 f (Icc 0 T)) : SmoothL2 f (Icc a b) := by
  refine ⟨hf.1.mono (fun _ hz ↦ ⟨mem_univ _, hi hz.2⟩), fun k ↦ ?_⟩
  obtain ⟨K, hK, hb⟩ := Spatial.jet_uniform ht hf k
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t htime
  simp_rw [Growth.jet_restrict (Conj.interval_closed hab) (Conj.interval_closed ht) hi hf.1 htime]
  exact hb t (hi htime)

theorem second_eq {f : Scalar} (ht : 0 < T) (hf : Conj.Smooth (Icc 0 T) f) (j : Fin 3)
    {z : Y} (hz : z ∈ strip (Icc 0 T)) :
    partialX j (partialX j f) z = dx j (dx j f) z := by
  have he : (fun h : ℝ ↦ partialX j f (z.1 + h • e j, z.2)) =
      (fun h : ℝ ↦ dx j f (z.1 + h • e j, z.2)) :=
    funext fun _ ↦ line_eq hf j ⟨mem_univ _, hz.2⟩
  exact (congrArg (fun g : ℝ → ℝ ↦ deriv g 0) he).trans
    (line_eq ((Conj.interval_closed ht).spatial hf j) j hz)

theorem equation_iff (ht : 0 < T) (hu : Conj.Smooth (Icc 0 T) u)
    (hp : Conj.Smooth (Icc 0 T) p) : SolvesOn u p (Icc 0 T) ↔ equation u p T := by
  have hv (j : Fin 3) : Conj.Smooth (Icc 0 T) (fun z ↦ u z j) := smooth_component j hu
  have hf (i j : Fin 3) : Conj.Smooth (Icc 0 T) (fun z ↦ u z i * u z j) := (hv i).mul (hv j)
  have hdiv {z : Y} (hz : z ∈ strip (Icc 0 T)) :
      (∑ j, partialX j (fun w ↦ u w j) z) = ∑ j, dx j (fun w ↦ u w j) z :=
    Finset.sum_congr rfl fun j _ ↦ line_eq (hv j) j hz
  have hm {z : Y} (hz : z ∈ strip (Icc 0 T)) (i : Fin 3) :
      HasDerivWithinAt (fun s ↦ u (z.1, s) i)
        ((∑ j, partialX j (partialX j (fun w ↦ u w i)) z) -
          (∑ j, partialX j (fun w ↦ u w i * u w j) z) - partialX i p z) (Icc 0 T) z.2 ↔
      dt (Icc 0 T) (fun w ↦ u w i) z - lap (fun w ↦ u w i) z +
        (∑ j, dx j (fun w ↦ u w i * u w j) z) + dx i p z = 0 := by
    have hd := has_dt (uniqueDiffOn_Icc ht) (hv i) hz
    simp only [second_eq ht (hv i) _ hz, line_eq (hf i _) _ hz, line_eq hp i hz, lap]
    constructor
    · intro h
      have htime := (hd.derivWithin (uniqueDiffOn_Icc ht _ hz.2)).symm.trans
        (h.derivWithin (uniqueDiffOn_Icc ht _ hz.2))
      linarith only [htime]
    · intro h
      convert hd using 1
      linarith only [h]
  constructor
  · intro h x t hx
    have hz : (x, t) ∈ strip (Icc 0 T) := ⟨mem_univ _, hx⟩
    exact ⟨(hdiv hz).trans (h _ hz).1, fun i ↦ (hm hz i).mpr ((h _ hz).2 i)⟩
  · intro h z hz
    have he := h z.1 z.2 hz.2
    exact ⟨(hdiv hz).symm.trans he.1, fun i ↦ (hm hz i).mp (he.2 i)⟩

theorem classical_iff (ht : 0 < T) (u : Vector) (p : Scalar) :
    ClassicalOn u p (Icc 0 T) ↔ classical u p T := by
  constructor
  · intro h
    obtain ⟨hu, hp, he⟩ := h 0 T ht Subset.rfl
    exact ⟨(energy_iff ht u).mp hu, (energy_iff ht p).mp hp,
      (equation_iff ht hu.1 hp.1).mp he⟩
  · rintro ⟨hu, hp, he⟩ a b hab hi
    have hv := (energy_iff ht u).mpr hu
    have hq := (energy_iff ht p).mpr hp
    have h := (equation_iff ht hv.1 hq.1).mpr he
    refine ⟨restrict_energy ht hab hi hv, restrict_energy ht hab hi hq, ?_⟩
    intro z hz
    have hw : z ∈ strip (Icc 0 T) := ⟨mem_univ _, hi hz.2⟩
    refine ⟨(h z hw).1, fun i ↦ ?_⟩
    have hd := has_dt (uniqueDiffOn_Icc ht) (smooth_component i hv.1) hw
    have heq : dt (Icc a b) (fun w ↦ u w i) z = dt (Icc 0 T) (fun w ↦ u w i) z :=
      (hd.mono hi).derivWithin (uniqueDiffOn_Icc hab z.2 hz.2)
    rw [heq]
    exact (h z hw).2 i

theorem cubic_iff (ht : 0 < T) (ha : 2 ≤ A) (h : ClassicalOn u p (Icc 0 T)) :
    CriticalBound u (Icc 0 T) A ↔ cubic u T A := by
  have hv := (h 0 T ht Subset.rfl).1.1
  have hc (t : ℝ) (hmem : t ∈ Icc 0 T) : Continuous (fun x : X ↦ u (x, t)) :=
    Conj.slice_continuous hv hmem
  have hA : 0 ≤ A := by linarith
  unfold cubic CriticalBound
  simp only [iSup_le_iff]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro hmem
  have hx := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (3 : ℝ≥0) ≠ 0)
    ((hc t hmem).aestronglyMeasurable (μ := volume))
  norm_num [ENNReal.rpow_ofNat] at hx
  rw [sliceNorm, ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 3),
    ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, hx, ENNReal.ofReal_pow hA]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem terminal_iff (ht : 0 < T) (h : ClassicalOn u p (Icc 0 T)) {B : ℝ} (hb : 0 ≤ B) :
    ENNReal.ofReal (Real.sqrt T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal B ↔
      ∀ x : X, Real.sqrt T * ‖u (x, T)‖ ≤ B := by
  have hc : Continuous (fun x : X ↦ u (x, T)) :=
    Conj.slice_continuous (h 0 T ht Subset.rfl).1.1 (right_mem_Icc.mpr ht.le)
  have hp := Real.sqrt_pos.mpr ht
  rw [sliceNorm, eLpNorm_exponent_top hc.aestronglyMeasurable]
  constructor
  · intro he
    let f := fun x : X ↦ Real.sqrt T * ‖u (x, T)‖
    have hf : Continuous f := continuous_const.mul hc.norm
    have ha : (fun x ↦ min (f x) B) =ᵐ[volume] f := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun x : X ↦ u (x, T))] with x hx
      apply min_eq_left
      apply (ENNReal.ofReal_le_ofReal_iff hb).mp
      rw [show f x = Real.sqrt T * ‖u (x, T)‖ from rfl, ENNReal.ofReal_mul hp.le, ofReal_norm]
      exact (mul_le_mul_right hx _).trans he
    have hpoint := Measure.eq_of_ae_eq ha (hf.min continuous_const) hf
    exact fun x ↦ min_eq_left_iff.mp (congrFun hpoint x)
  · intro he
    have ha : ∀ᵐ x : X ∂volume, ‖u (x, T)‖ ≤ B / Real.sqrt T :=
      ae_of_all _ fun x ↦ (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le (he x))
    refine (mul_le_mul_right (eLpNormEssSup_le_of_ae_bound ha) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

theorem conclusion_iff (ht : 0 < T) (h : ClassicalOn u p (Icc 0 T)) (A₀ C A : ℝ) :
    (let value := ENNReal.ofReal (Real.sqrt T) * sliceNorm u ⊤ T
     value ≤ ENNReal.ofReal (Real.exp (Real.exp (C * A ^ Q₀))) ∧
       (A₀ ≤ A → value ≤ ENNReal.ofReal (preciseBound A))) ↔
    (∀ x : X, Real.sqrt T * ‖u (x, T)‖ ≤ Real.exp (Real.exp (C * A ^ (18014398509482341 : ℕ)))) ∧
    (A₀ ≤ A → ∀ x : X, Real.sqrt T * ‖u (x, T)‖ ≤
      2 * Real.sqrt 2 * Real.exp (9007199254741172 * A ^ 3 * Real.log A *
        Real.exp (A ^ (18014398509482341 : ℕ)))) := by
  dsimp only
  rw [terminal_iff ht h (Real.exp_pos _).le, preciseBound, terminal_iff ht h (by positivity),
    powers.2.2.1, powers.2.2.2, Nat.cast_ofNat]

-- The statement comparison is a two-way proof, not an implication obtained by
-- assuming the target theorem. No use of Proved.regularity occurs above or in it.
theorem exact_statement : Regularity ↔ statement := by
  constructor
  · rintro ⟨A₀, C, h₀, hc, reg⟩
    refine ⟨A₀, C, h₀, hc, ?_⟩
    intro T A u p ht ha h hA
    have hs := (classical_iff ht u p).mpr h
    exact (conclusion_iff ht hs A₀ C A).mp
      (reg T A u p ht ha hs ((cubic_iff ht ha hs).mpr hA))
  · rintro ⟨A₀, C, h₀, hc, reg⟩
    refine ⟨A₀, C, h₀, hc, ?_⟩
    intro T A u p ht ha h hA
    exact (conclusion_iff ht h A₀ C A).mpr (reg T A u p ht ha
      ((classical_iff ht u p).mp h) ((cubic_iff ht ha h).mp hA))

theorem verified : statement := exact_statement.mp DoubleExp.Proved.regularity

/-! Additional independent checks of the conventions at the boundary and pressure gauge. -/

open scoped Topology

theorem endpoint_derivatives (ht : 0 < T) (g : ℝ → E) (v : E) :
    (HasDerivWithinAt g v (Icc 0 T) 0 ↔ HasDerivWithinAt g v (Ici 0) 0) ∧
    (HasDerivWithinAt g v (Icc 0 T) T ↔ HasDerivWithinAt g v (Iic T) T) ∧
    (∀ s ∈ Ioo 0 T, HasDerivWithinAt g v (Icc 0 T) s ↔ HasDerivAt g v s) := by
  have hl : Icc 0 T =ᶠ[𝓝 (0 : ℝ)] Ici 0 := by
    filter_upwards [Iio_mem_nhds ht] with t ht'
    change t < T at ht'
    exact and_iff_left ht'.le
  have hr : Icc 0 T =ᶠ[𝓝 T] Iic T := by
    filter_upwards [Ioi_mem_nhds ht] with t ht'
    change 0 < t at ht'
    exact and_iff_right ht'.le
  exact ⟨hasDerivWithinAt_congr_set hl, hasDerivWithinAt_congr_set hr, fun _ hs ↦
    ⟨fun h ↦ h.hasDerivAt (Icc_mem_nhds hs.1 hs.2), fun h ↦ h.hasDerivWithinAt⟩⟩

theorem smooth_meaning (ht : 0 < T) (f : Y → E) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (strip (Icc 0 T)) ↔
      (∀ m : ℕ, ContinuousOn (iteratedFDerivWithin ℝ m f (strip (Icc 0 T))) (strip (Icc 0 T))) ∧
      ∀ m : ℕ, DifferentiableOn ℝ (iteratedFDerivWithin ℝ m f (strip (Icc 0 T)))
        (strip (Icc 0 T)) := by
  rw [contDiffOn_iff_continuousOn_differentiableOn (Conj.interval_closed ht).strip_unique]
  simp

theorem no_exterior_data {v : Vector} {q : Scalar} (hu : EqOn v u (strip (Icc 0 T)))
    (hp : EqOn q p (strip (Icc 0 T))) :
    ClassicalOn v q (Icc 0 T) ↔ ClassicalOn u p (Icc 0 T) :=
  ⟨fun h ↦ Growth.classical_congr h hu.symm hp.symm, fun h ↦ Growth.classical_congr h hu hp⟩

theorem pressure_unique (ht : 0 < T) {q : Scalar}
    (hp : ClassicalOn u p (Icc 0 T)) (hq : ClassicalOn u q (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, p (x, t) = q (x, t) := by
  obtain ⟨hu, hp', he⟩ := hp 0 T ht Subset.rfl
  obtain ⟨_, hq', he'⟩ := hq 0 T ht Subset.rfl
  intro t htime x
  have ha := Elliptic.poisson_unique Pool.interior (Spatial.value_mem ht hp' htime)
    (Spatial.value_mem ht hq' htime)
    (Elliptic.poisson (Conj.interval_closed ht) hu.1 hp'.1 he htime)
    (Elliptic.poisson (Conj.interval_closed ht) hu.1 hq'.1 he' htime)
  exact congrFun (Measure.eq_of_ae_eq ha (Conj.slice_continuous hp'.1 htime)
    (Conj.slice_continuous hq'.1 htime)) x

theorem transport (ht : 0 < T) (h : ClassicalOn u p (Icc 0 T)) (x : X) {t : ℝ}
    (hmem : t ∈ Icc 0 T) (i : Fin 3) :
    (∑ j, partialX j (fun w ↦ u w i * u w j) (x, t)) =
      ∑ j, u (x, t) j * partialX j (fun w ↦ u w i) (x, t) := by
  obtain ⟨hu, _, hs⟩ := h 0 T ht Subset.rfl
  have hz : (x, t) ∈ strip (Icc 0 T) := ⟨mem_univ _, hmem⟩
  have hv (j : Fin 3) : Conj.Smooth (Icc 0 T) (fun w ↦ u w j) := smooth_component j hu.1
  have hf (j : Fin 3) : Conj.Smooth (Icc 0 T) (fun w ↦ u w i * u w j) := (hv i).mul (hv j)
  simp only [line_eq (hf _) _ hz, line_eq (hv i) _ hz]
  exact flux_eq_advect i hu.1 hz (hs _ hz).1

theorem admissible (ht : 0 < T) (ha : 2 ≤ A) : ∃ u p, classical u p T ∧ cubic u T A :=
  ⟨0, 0, (classical_iff ht _ _).mp (classicalOn_zero _),
    (cubic_iff ht ha (classicalOn_zero _)).mp (criticalBound_zero _ _)⟩

#check DoubleExp.Proved.regularity
#check Verify11.exact_statement
#check Verify11.verified
#print axioms DoubleExp.Proved.regularity
#print axioms Verify11.euclidean
#print axioms Verify11.lebesgue
#print axioms Verify11.powers
#print axioms Verify11.order_zero
#print axioms Verify11.array_upper
#print axioms Verify11.array_lower
#print axioms Verify11.mixed_eq
#print axioms Verify11.energy_iff
#print axioms Verify11.equation_iff
#print axioms Verify11.classical_iff
#print axioms Verify11.cubic_iff
#print axioms Verify11.terminal_iff
#print axioms Verify11.conclusion_iff
#print axioms Verify11.endpoint_derivatives
#print axioms Verify11.smooth_meaning
#print axioms Verify11.no_exterior_data
#print axioms Verify11.pressure_unique
#print axioms Verify11.transport
#print axioms Verify11.admissible
#print axioms Verify11.exact_statement
#print axioms Verify11.verified

end Verify11
