module

public import DoubleExp.Gaussian
public import DoubleExp.Weights.Sections
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized decaying Gaussian of Lemma 4.2

We subtract the spatially and temporally constant α log(Z/3) at the outset. This is
the division in the last paragraph of the manuscript, not a change of the inequality.
The dimension enters as the trace of the coordinate projection.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Gauss

open Set Real Conj

def times := Icc (0 : ℝ) 100
def z (σ s : ℝ) := s + σ
def Z (σ : ℝ) := 100 + σ
def α (r : ℝ) := r ^ 2 / 400

def dim : Geometry → ℝ
  | .axial => 1
  | .radial => 3

def flag : Geometry → Fin 3 → ℝ
  | .axial => fun i ↦ if i = 0 then 1 else 0
  | .radial => fun _ ↦ 1

def scalar (m : Geometry) (r σ s : ℝ) : ℝ :=
  -(dim m / 2) * log (z σ s) + α r * (log 3 - log (z σ s)) + α r * z σ s / Z σ

def coeff (σ s : ℝ) : ℝ := -1 / (4 * z σ s)

def phase (m : Geometry) (r σ : ℝ) (p : SpaceTime) : ℝ :=
  scalar m r σ p.2 + coeff σ p.2 * m.radius p.1 ^ 2

def multiplier (σ s : ℝ) : ℝ := z σ s + z σ s ^ 2 / Z σ
def rate (σ s : ℝ) : ℝ := 1 + 2 * z σ s / Z σ
def potential (r σ s : ℝ) : ℝ := α r / Z σ - α r / z σ s

variable {σ s r : ℝ}

theorem time_ok : IntervalOK times := interval_closed (by norm_num)
theorem z_pos (hσ : 0 < σ) (hs : s ∈ times) : 0 < z σ s := add_pos_of_nonneg_of_pos hs.1 hσ
theorem Z_pos (hσ : 0 < σ) : 0 < Z σ := by unfold Z; positivity
theorem z_le (σ : ℝ) (hs : s ∈ times) : z σ s ≤ Z σ := add_le_add_left hs.2 σ
theorem Z_le (hσ : σ ≤ 1) : Z σ ≤ 101 := by unfold Z; linarith
theorem alpha_ge (hr : 100 ≤ r) : 25 ≤ α r := by unfold α; nlinarith
theorem alpha_nonneg (r : ℝ) : 0 ≤ α r := by unfold α; positivity

theorem dim_range (m : Geometry) : 1 ≤ dim m ∧ dim m ≤ 3 := by cases m <;> norm_num [dim]

theorem flag_range (m : Geometry) (i : Fin 3) : 0 ≤ flag m i ∧ flag m i ≤ 1 := by
  cases m <;> simp [flag]
  split <;> norm_num

theorem flag_sq (m : Geometry) (i : Fin 3) : flag m i ^ 2 = flag m i := by
  cases m <;> simp [flag]

theorem flag_sum (m : Geometry) : ∑ i, flag m i = dim m := by
  cases m <;> simp [flag, dim]

theorem radius_sq (m : Geometry) (y : Space) :
    m.radius y ^ 2 = ∑ i, flag m i * (y i * y i) := by
  cases m <;> simp [Geometry.radius, flag, EuclideanSpace.real_norm_sq_eq, ← pow_two]

theorem radius_nonneg (m : Geometry) (y : Space) : 0 ≤ m.radius y := by
  cases m <;> simp [Geometry.radius]

theorem region_open (m : Geometry) (r : ℝ) : IsOpen (m.region r) := by
  have h : Continuous m.radius := by
    cases m with
    | axial => exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.abs
    | radial => exact continuous_norm
  exact isOpen_lt h continuous_const

theorem axial_region (r : ℝ) : Geometry.axial.region r = slab (-r) r := by
  ext y
  change |y 0| < r ↔ -r < y 0 ∧ y 0 < r
  exact abs_lt

theorem axial_phase (r σ : ℝ) : Cut.Axial times (phase .axial r σ) := by
  intro s _ x y he
  simp only [phase, Geometry.radius, he]

theorem normalization (m : Geometry) (r : ℝ) (hσ : 0 < σ) {p : SpaceTime}
    (hp : p ∈ strip times) :
    phase m r σ p = -(m.radius p.1 ^ 2) / (4 * z σ p.2) - dim m / 2 * log (z σ p.2) -
      α r * log (z σ p.2 / Z σ) + α r * z σ p.2 / Z σ - α r * log (Z σ / 3) := by
  rw [log_div (z_pos hσ hp.2).ne' (Z_pos hσ).ne', log_div (Z_pos hσ).ne' (by norm_num)]
  unfold phase scalar coeff
  ring

theorem phase_quadratic (m : Geometry) (r : ℝ) (hσ : 0 < σ) :
    Quadratic times (phase m r σ) := by
  have hz : ContDiff ℝ (⊤ : ℕ∞) (z σ) := contDiff_id.add contDiff_const
  have hl := hz.contDiffOn.log (s := times) (fun _ hs ↦ (z_pos hσ hs).ne')
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (coeff σ) times := by
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ 4 * z σ s) times :=
      contDiffOn_const.mul hz.contDiffOn
    exact contDiffOn_const.div hd fun t ht ↦ (mul_pos (by norm_num) (z_pos hσ ht)).ne'
  let c := fun i j t ↦ if i = j then coeff σ t * flag m i else 0
  refine ⟨scalar m r σ, fun _ _ ↦ 0, c, ?_, fun _ ↦ contDiffOn_const, ?_, ?_⟩
  · have h₁ := (contDiffOn_const (c := -(dim m / 2))).mul hl
    have h₂ := (contDiffOn_const (c := α r)).mul ((contDiffOn_const (c := log 3)).sub hl)
    have h₃ := ((contDiffOn_const (c := α r)).mul (hz.contDiffOn (s := times))).div_const (Z σ)
    exact (h₁.add h₂).add h₃
  · intro i j
    by_cases hij : i = j
    · simp only [c, ite_eq_left hij]
      exact hc.mul contDiffOn_const
    · simp only [c, ite_eq_right hij]
      exact contDiffOn_const
  · intro t _ y
    simp [phase, radius_sq, c, Finset.mul_sum, mul_assoc, ite_mul]

end DoubleExp.Gauss
