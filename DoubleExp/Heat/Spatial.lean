module

public import DoubleExp.Heat.Differentiate
public import DoubleExp.Heat.Orbit
import Mathlib.Tactic.NormNum

/-! # Closed-time smooth comparison fields with exact incompressibility -/

@[expose] public section
noncomputable section
namespace DoubleExp.Heat

open Set MeasureTheory Conj
open scoped ENNReal

def approx (n : ℕ) (f : Space → Space) := blend (weight n) f
def solenoidal (f : Space → Space) : Prop := ∀ x, (∑ i, diff i f x i) = 0

variable {f : Space → Space} {w : Space → ℝ} {J : Set ℝ}

theorem approx_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (approx n f) := smooth (weight_smooth n) (weight_compact n) hf

theorem approx_initial (n : ℕ) (f : Space → Space) (x : Space) : approx n f (x, 0) = f x :=
  initial (weight_prob n) f x

theorem approx_dx (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (i : Fin 3) :
    dx i (approx n f) = approx n (diff i f) :=
  space_derivative (weight_smooth n) (weight_compact n) hf i

theorem approx_lap (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (z : SpaceTime) :
    lap (approx n f) z = ∑ i, approx n (diff i (diff i f)) z := by
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [approx_dx hf n i, approx_dx (diff_smooth hf i) n i]

theorem approx_div (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hd : solenoidal f) (n : ℕ) (z : SpaceTime) :
    Spatial.div (approx n f) z = 0 := by
  have hw := (weight_smooth n).continuous
  have hi (i : Fin 3) := integrable_translate hw (weight_compact n) (diff_smooth hf i).continuous z
  let F := fun (i : Fin 3) (y : Space) ↦ weight n y * diff i f (atScale z y) i
  have he (i : Fin 3) : dx i (component (approx n f) i) z = ∫ y, F i y := by
    have hs : Smooth univ (approx n f) := (approx_smooth hf n).contDiffOn
    rw [dx_component _ _ hs (show z ∈ strip univ from ⟨mem_univ _, mem_univ _⟩), approx_dx hf]
    have hl := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hi i)
    exact hl.symm
  have hu (i : Fin 3) : Integrable (F i) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hi i)
  rw [Spatial.div]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ ↦ hu i)]
  simp only [F, ← Finset.mul_sum, hd _, mul_zero, integral_zero]

theorem slice_solenoidal {u : Velocity} {p : Pressure} (hu : Smooth J u) (he : SolvesOn u p J)
    {s : ℝ} (hs : s ∈ J) : solenoidal (fun x ↦ u (x, s)) := by
  intro y
  have hy : (y, s) ∈ strip J := ⟨mem_univ _, hs⟩
  have hd : (∑ i, dx i (component u i) (y, s)) = 0 := (he _ hy).1
  simp only [dx_component _ _ hu hy] at hd
  exact hd

theorem approx_two (hf : Continuous f) (n : ℕ) (r : ℝ) :
    sliceNorm (approx n f) 2 r ≤ eLpNorm f 2 volume := two (weight_prob n) hf r

theorem approx_three (hf : Continuous f) (n : ℕ) (r : ℝ) :
    sliceNorm (approx n f) 3 r ≤ eLpNorm f 3 volume := three (weight_prob n) hf r

theorem approx_six (hf : Continuous f) (n : ℕ) {A r : ℝ} (ha : 0 ≤ A)
    (h₃ : eLpNorm f 3 volume ≤ ENNReal.ofReal A) (hr : 0 ≤ r) :
    ENNReal.ofReal (2 * r) * sliceNorm (approx n f) 6 r ^ 2 ≤
      ENNReal.ofReal (2 * ceiling * A ^ 2) :=
  weighted_six (weight_prob n) (weight_le n) hf ha h₃ hr

end DoubleExp.Heat
