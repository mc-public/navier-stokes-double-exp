module

public import DoubleExp.Pressure.Localize
public import DoubleExp.Pressure.Products
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembling a tensor pressure from scalar second-order operators

The analytic input is stated for a single real scalar g in L² ∩ Lᑫ. The output
must have the correct signed pairing and be in L². Neither the input nor the
construction identifies the output with any particular Navier-Stokes pressure.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Elliptic

open MeasureTheory Set
open scoped ENNReal

def Signed (i j : Fin 3) (g f : Space → ℝ) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∫ x, f x * laplace ψ x) = -∫ x, g x * mixed ψ i j x

def ScalarEstimate (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin 3) (g : Space → ℝ), MemLp g 2 volume → MemLp g q volume →
    ∃ f : Space → ℝ, MemLp f 2 volume ∧
      eLpNorm f q volume ≤ ENNReal.ofReal C * eLpNorm g q volume ∧ Signed i j g f

def Solver (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ v : Space → Space, MemLp v (2 * 2) volume → MemLp v (2 * q) volume →
    ∃ f : Space → ℝ, MemLp f 2 volume ∧
      eLpNorm f q volume ≤ ENNReal.ofReal C * eLpNorm v (2 * q) volume ^ 2 ∧ Poisson v f

def assemble (F : Fin 3 → Fin 3 → Space → ℝ) := ∑ i, ∑ j, F i j

variable {v : Space → Space} {q : ℝ≥0∞} {F : Fin 3 → Fin 3 → Space → ℝ}

theorem assemble_mem (h : ∀ i j, MemLp (F i j) 2 volume) : MemLp (assemble F) 2 volume :=
  memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun j _ ↦ h i j

theorem assemble_bound (hq : 1 ≤ q) {B : ℝ≥0∞} (h : ∀ i j, eLpNorm (F i j) q volume ≤ B) :
    eLpNorm (assemble F) q volume ≤ 9 * B := by
  refine (eLpNorm_sum_le hq).trans ?_
  refine le_trans (b := ∑ _i : Fin 3, ∑ _j : Fin 3, B) ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦ (eLpNorm_sum_le hq).trans
      (Finset.sum_le_sum fun j _ ↦ h i j)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    rw [← mul_assoc]
    norm_num

theorem assemble_poisson (h : ∀ i j, MemLp (F i j) 2 volume)
    (he : ∀ i j, Signed i j (entry v i j) (F i j)) : Poisson v (assemble F) := by
  intro ψ hψ hk
  have hi (i j) := pairing_integrable (h i j) hψ hk
  have hr (i : Fin 3) : Integrable (fun x ↦ ∑ j, F i j x * laplace ψ x) volume :=
    integrable_finsetSum _ fun j _ ↦ hi i j
  simp only [assemble, Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hr i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hi i j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ he i j ψ hψ hk

theorem solver (hq : 1 ≤ q) (input : ScalarEstimate q) : Solver q := by
  obtain ⟨C, hc, h⟩ := input
  refine ⟨9 * C, by positivity, fun v hv hu ↦ ?_⟩
  choose F hm hb he using fun i j ↦ h i j (entry v i j) (entry_mem hv i j) (entry_mem hu i j)
  refine ⟨assemble F, assemble_mem hm, ?_, assemble_poisson hm he⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat, mul_assoc]
  exact assemble_bound hq fun i j ↦ (hb i j).trans
    (mul_le_mul_right (entry_bound hu.aestronglyMeasurable q i j) _)

end DoubleExp.Elliptic
