module

public import DoubleExp.Slab.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the longitudinal average in the center variable

Only the energy on the original open slab times [0,1] is known to be measurable.
We extend this scalar density by zero for Tonelli; this is not a smooth extension
of the vector field. The spatial and temporal integrations are both over volume.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Slab

open Set MeasureTheory Real Function
open scoped ENNReal

variable {a B t z s : ℝ} {y : Space}

def core (a B : ℝ) := slab a (right B)

theorem Params.core_sub (h : Params a B) : core a B ⊆ domain a B := by
  intro y hy
  exact ⟨by linarith [h.left, hy.1], by linarith [h.b_le, h.B_pos, hy.2]⟩

theorem joint_tube (t : ℝ) : MeasurableSet {p : ℝ × Space | p.2 ∈ tube p.1 t} := by
  have hc : Continuous (fun p : ℝ × Space ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_snd
  exact ((isOpen_lt (continuous_fst.sub continuous_const) hc).inter
    (isOpen_lt hc (continuous_fst.add continuous_const))).measurableSet

def centerWeight (z t : ℝ) := ENNReal.ofReal (exp (4 * κ * z ^ 2)) * ENNReal.ofReal (√t)⁻¹

def kernel (f : SpaceTime → ℝ≥0∞) (t s z : ℝ) (y : Space) : ℝ≥0∞ :=
  (tube z t).indicator (fun u ↦ centerWeight z t * f (u, s)) y

theorem kernel_measurable {f : SpaceTime → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Space ↦ kernel f t p.1.1 p.1.2 p.2) := by
  have hj : MeasurableSet {p : (ℝ × ℝ) × Space | p.2 ∈ tube p.1.2 t} :=
    (joint_tube t).preimage (measurable_fst.snd.prodMk measurable_snd)
  have hc : Measurable (fun p : (ℝ × ℝ) × Space ↦ centerWeight p.1.2 t * f (p.2, p.1.1)) := by
    unfold centerWeight
    fun_prop
  convert hc.indicator hj using 1
  funext p
  by_cases hy : p.2 ∈ tube p.1.2 t
  · rw [kernel, indicator_of_mem hy, indicator_of_mem
      (show p ∈ {p : (ℝ × ℝ) × Space | p.2 ∈ tube p.1.2 t} from hy)]
  · rw [kernel, indicator_of_notMem hy, indicator_of_notMem
      (show p ∉ {p : (ℝ × ℝ) × Space | p.2 ∈ tube p.1.2 t} from hy)]

theorem kernel_swap {f : SpaceTime → ℝ≥0∞} (hf : Measurable f) (a B t : ℝ) :
    (∫⁻ s in window t, ∫⁻ y in core a B, ∫⁻ z in centers a B, kernel f t s z y) =
      ∫⁻ z in centers a B, ∫⁻ s in window t, ∫⁻ y in core a B, kernel f t s z y := by
  have hk := kernel_measurable hf t
  have hi : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ y in core a B, kernel f t p.1 p.2 y) :=
    hk.lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_lintegral_swap
    (f := fun s z ↦ ∫⁻ y in core a B, kernel f t s z y) hi.aemeasurable)
  apply lintegral_congr
  intro s
  have hm : Measurable (fun p : Space × ℝ ↦ ((s, p.2), p.1)) := by fun_prop
  exact lintegral_lintegral_swap (f := fun y z ↦ kernel f t s z y) (hk.comp hm).aemeasurable

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : SpaceTime → E}

def restricted (v : SpaceTime → E) (a B : ℝ) (p : SpaceTime) : ℝ≥0∞ :=
  ENNReal.ofReal ((domain a B ×ˢ unitTime).indicator (energy v) p)

theorem restricted_measurable (hv : SlabInput a B v) : Measurable (restricted v a B) := by
  classical
  have hc : ContinuousOn (energy v) (domain a B ×ˢ unitTime) :=
    (Conj.Cut.energy_smooth time_ok (isOpen_slab _ _) hv.1).continuousOn
  have hm : MeasurableSet (domain a B ×ˢ unitTime) :=
    (Restart.slab_measurable _ _).prod measurableSet_Icc
  have hi : Measurable ((domain a B ×ˢ unitTime).indicator (energy v)) := by
    convert hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hm using 1
    funext p
    by_cases hp : p ∈ domain a B ×ˢ unitTime <;> simp [hp, Set.piecewise]
  exact ENNReal.measurable_ofReal.comp hi

theorem restricted_eq (v : SpaceTime → E) (hy : y ∈ domain a B) (hs : s ∈ unitTime) :
    restricted v a B (y, s) = ENNReal.ofReal (energy v (y, s)) := by
  rw [restricted, indicator_of_mem (show (y, s) ∈ domain a B ×ˢ unitTime from ⟨hy, hs⟩)]

def density (v : SpaceTime → E) (s : ℝ) (y : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (2 * κ * y 0 ^ 2) * energy v (y, s))

def slice (v : SpaceTime → E) (a B s : ℝ) : ℝ≥0∞ := ∫⁻ y in core a B, density v s y

theorem kernel_lower (h : Params a B) (v : SpaceTime → E) (ht : t ∈ short)
    (hs : s ∈ window t) (hy : y ∈ core a B) :
    density v s y ≤ ∫⁻ z in centers a B, kernel (restricted v a B) t s z y := by
  let Z := Ioo (y 0 - √t) (y 0 + √t)
  have hp := sqrt_pos.mpr ht.1
  have hz : Z ⊆ centers a B := fun _ hx ↦ (h.cover hy ht hx).1
  refine le_trans ?_ (lintegral_mono_set hz)
  calc
    _ ≤ ∫⁻ _z in Z, ENNReal.ofReal (√t)⁻¹ * density v s y := by
      rw [setLIntegral_const, show volume Z = ENNReal.ofReal (2 * √t) by
        unfold Z; rw [Real.volume_Ioo]; congr 1; ring]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,
        show (√t)⁻¹ * (2 * √t) = 2 by field_simp, ENNReal.ofReal_ofNat, two_mul]
      exact le_add_self
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro z hzy
      obtain ⟨_, hx, hsq⟩ := h.cover hy ht hzy
      have he : 2 * κ * y 0 ^ 2 ≤ 4 * κ * z ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hsq κ_pos.le]
      rw [kernel, indicator_of_mem (show y ∈ tube z t from hx),
        restricted_eq v (h.core_sub hy) (window_sub ht hs), density,
        ENNReal.ofReal_mul (exp_pos _).le, centerWeight,
        mul_comm (ENNReal.ofReal (exp (4 * κ * z ^ 2))) (ENNReal.ofReal (√t)⁻¹),
        mul_assoc (ENNReal.ofReal (√t)⁻¹)]
      exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr he)) _) _

theorem kernel_upper (h : Params a B) (v : SpaceTime → E) (ht : t ∈ short)
    (hz : z ∈ centers a B) :
    (∫⁻ s in window t, ∫⁻ y in core a B, kernel (restricted v a B) t s z y) ≤
      ENNReal.ofReal (exp (4 * κ * z ^ 2)) * average v z t := by
  have hn : centerWeight z t ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [average, ← mul_assoc, ← centerWeight, ← lintegral_const_mul' _ _ hn]
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  refine (setLIntegral_le_lintegral _ _).trans ?_
  unfold kernel
  rw [lintegral_indicator (show MeasurableSet (tube z t) from Restart.slab_measurable _ _),
    ← lintegral_const_mul' _ _ hn]
  apply setLIntegral_mono' (Restart.slab_measurable _ _)
  intro y hy
  rw [restricted_eq v (h.tube_sub hz ht hy) (window_sub ht hs)]

theorem window_bound (h : Params a B) (ht : t ∈ short) (hv : SlabInput a B v) :
    (∫⁻ s in window t, slice v a B s) ≤ centerMass v a B t := by
  refine le_trans ?_ ((kernel_swap (restricted_measurable hv) a B t).le.trans ?_)
  · unfold slice
    apply setLIntegral_mono' measurableSet_Icc
    intro s hs
    exact setLIntegral_mono' (Restart.slab_measurable _ _) fun _ hy ↦ kernel_lower h v ht hs hy
  · exact setLIntegral_mono' measurableSet_Ioo fun _ hz ↦ kernel_upper h v ht hz

end DoubleExp.Slab
