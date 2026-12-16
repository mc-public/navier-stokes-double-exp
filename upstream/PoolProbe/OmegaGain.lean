module

public import PoolProbe.OmegaSource
public import PoolProbe.HeatGain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The vorticity gain between nested cylinders, including the endpoint -/

@[expose] public section
noncomputable section
namespace DoubleExp.Pool.HeatKernel

open MeasureTheory Metric Set Smallness Conj
open scoped ENNReal

def kernelCost : ℝ≥0∞ :=
  (∑ j, eLpNorm (lag (dKernel j)) (6 / 5) volume) + eLpNorm (lag kernel) (6 / 5) volume

theorem kernelCost_finite : kernelCost ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun j _ ↦ (gradient_six j).eLpNorm_lt_top).ne,
    kernel_six.eLpNorm_ne_top⟩

variable {φ : ScalarField} {ρ R A : ℝ} {a b : ℝ≥0∞} {u : Velocity} {p : Pressure}

theorem omega_potential_norm (hu : Smooth univ u) (hφ : Test univ φ) (i : Fin 3)
    (hb : 1 ≤ b) (hg : Gain a b) {B₀ : ℝ≥0∞}
    (hF : ∀ j, eLpNorm (timeWindow (omegaFlux φ u i j)) a volume ≤ B₀)
    (hG : eLpNorm (timeWindow (omegaSource φ u i)) a volume ≤ B₀) :
    eLpNorm (omegaPotential φ u i) b volume ≤ kernelCost * B₀ := by
  rw [kernelCost, add_mul, Finset.sum_mul]
  refine (eLpNorm_add_le hb).trans (add_le_add ((eLpNorm_sum_le hb).trans ?_) ?_)
  · apply Finset.sum_le_sum
    intro j _
    exact (hg (gradient_six j).aestronglyMeasurable
      (window_measurable (omegaFlux_test hφ hu i j)).aestronglyMeasurable).trans
        (mul_le_mul_right (hF j) _)
  · exact (hg kernel_six.aestronglyMeasurable
      (window_measurable (omegaSource_test hφ hu i)).aestronglyMeasurable).trans
        (mul_le_mul_right hG _)

theorem component_sum_norm {μ : Measure SpaceTime} (hu : Smooth univ u) (hb : 1 ≤ b)
    {D : ℝ≥0∞} (h : ∀ i, eLpNorm (component u i) b μ ≤ D) :
    eLpNorm u b μ ≤ 3 * D := by
  let v := fun i : Fin 3 ↦ fun z ↦ component u i z • (EuclideanSpace.single i 1 : Space)
  have he : u = ∑ i, v i := by
    funext z
    rw [Finset.sum_apply]
    exact Spatial.expand (u z)
  conv_lhs => rw [he]
  refine (eLpNorm_sum_le hb).trans ((Finset.sum_le_sum (g := fun _ ↦ D) fun i _ ↦ ?_).trans_eq ?_)
  · have hc := smooth_component i hu
    rw [strip, univ_prod_univ] at hc
    have hm : Continuous (v i) := (contDiffOn_univ.mp hc).continuous.smul continuous_const
    refine (eLpNorm_mono hm.aestronglyMeasurable fun z ↦ ?_).trans (h i)
    dsimp only [v]
    rw [norm_smul, show ‖(EuclideanSpace.single i 1 : Space)‖ = 1 by simp [EuclideanSpace.single],
      mul_one]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

def omegaNorm (u : Velocity) (a : ℝ≥0∞) (r : ℝ) :=
  eLpNorm (curl u) a (volume.restrict (Q r))

theorem omega_gain (hρ : 0 < ρ) (hr : ρ < R) (hl : R ≤ 1) (ha : 0 ≤ A)
    (hb : 1 ≤ b) (hg : Gain a b) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {u : Velocity} {p : Pressure}, Core u p →
      (∀ z ∈ Q R, ‖u z‖ ≤ A) → omegaNorm u b ρ ≤ D * omegaNorm u a R := by
  obtain ⟨φ, hφ⟩ := nested_cut hρ hr hl
  obtain ⟨K, _, hk⟩ := omega_source_norm hφ (hρ.trans hr) hl ha
  refine ⟨3 * (kernelCost * ENNReal.ofReal K), ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top kernelCost_finite ENNReal.ofReal_ne_top), ?_⟩
  intro u p h hv
  rw [mul_assoc, mul_assoc]
  apply component_sum_norm (omega_smooth h.vel) hb
  intro i
  have hm : MeasurableSet (Q ρ) := measurableSet_ball.prod measurableSet_Ioo
  have he : component (curl u) i =ᵐ[volume.restrict (Q ρ)] omegaPotential φ u i :=
    (ae_restrict_mem hm).mono fun z hz ↦ omega_representation h hφ hρ hr hl i z hz
  obtain ⟨hF, hG⟩ := hk h.vel hv i a
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (omega_potential_norm h.vel hφ.toTest i hb hg hF hG)

end DoubleExp.Pool.HeatKernel
