module

public import DoubleExp.Restart.PropagationProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time and space geometry of the target-ball estimate

Throughout this argument the stop P and epoch I are the input witnesses. The radial
Gaussian is applied on all of space; the larger ball need not be in the regular slab.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Lower

open Real Metric Set

def τ (A : ℝ) := 1 / A ^ 17
def ρ (A : ℝ) := √(τ A)
def q (A : ℝ) := A ^ 17 * distanceScale A ^ 2
def K : ℝ := 2 ^ 9
def σ : ℝ := 1 / 2 ^ 32
def radius (A : ℝ) := K * √(q A)
def clock (A t : ℝ) (s : ℝ) := t - τ A * s
def offset (P : Stop) (A t s : ℝ) := -P.s - clock A t s
def seed (P : Stop) (A h : ℝ) := ball P.x (A ^ 140 * √h)

structure Large (A c C : ℝ) : Prop where
  two : 2 ≤ A
  low : 0 < c
  high : 0 < C
  room : 200 ≤ c * A
  small : 1000 * C ≤ A

structure Frame (A c C : ℝ) (u : Velocity) (p : Pressure) (P : Stop) (I : Epoch) : Prop where
  large : Large A c C
  data : OneScale A u p
  stop : P.Valid A u
  epoch : I.Valid P A c C u

variable {A c C h t s : ℝ} {u : Velocity} {p : Pressure} {P : Stop} {I : Epoch}

theorem σ_pos : 0 < σ := by norm_num [σ]
theorem σ_le : σ ≤ 1 := by norm_num [σ]
theorem K_pos : 0 < K := by norm_num [K]

theorem Large.pos (ha : Large A c C) : 0 < A := by linarith [ha.two]

theorem τ_pos (hA : 2 ≤ A) : 0 < τ A := by
  have : 0 < A := by linarith
  unfold τ
  positivity

theorem ρ_pos (hA : 2 ≤ A) : 0 < ρ A := sqrt_pos.mpr (τ_pos hA)

theorem ρ_sq (hA : 2 ≤ A) : ρ A ^ 2 = τ A := sq_sqrt (τ_pos hA).le

theorem ρ_le (hA : 2 ≤ A) : ρ A ≤ 1 := by
  have ht : τ A ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith : 1 ≤ A))
  exact sqrt_le_iff.mpr ⟨zero_le_one, by simpa using ht⟩

theorem d_pos (hA : 2 ≤ A) : 0 < distanceScale A := by linarith [Restart.distance_large hA]

theorem pow_le_distance (hA : 2 ≤ A) {n : ℕ} (hn : n ≤ 150) : A ^ n ≤ distanceScale A :=
  pow_le_pow_right₀ (by linarith : 1 ≤ A) (hn.trans (Nat.le_add_left 150 D₀))

theorem d_le_q (hA : 2 ≤ A) : distanceScale A ≤ q A := by
  have hd : 1 ≤ distanceScale A := by linarith [Restart.distance_large hA]
  exact (le_self_pow₀ hd (by decide : (2 : ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ A)))

theorem q_ge (hA : 2 ≤ A) : A ≤ q A := by
  exact (show A ≤ distanceScale A by simpa using pow_le_distance hA (by decide : 1 ≤ 150)).trans
    (d_le_q hA)

theorem q_pos (hA : 2 ≤ A) : 0 < q A := by linarith [q_ge hA]

theorem ρ_q (hA : 2 ≤ A) : ρ A * √(q A) = distanceScale A := by
  have h : 0 < A := by linarith
  rw [ρ, ← sqrt_mul (τ_pos hA).le, τ, q, one_div, inv_mul_cancel_left₀ (by positivity),
    sqrt_sq (d_pos hA).le]

theorem radius_ge (hA : 2 ≤ A) : 100 ≤ radius A := by
  have hq : 1 ≤ √(q A) := by
    rw [le_sqrt zero_le_one (q_pos hA).le]
    linarith [q_ge hA]
  unfold radius K
  linarith

theorem radius_sq (hA : 2 ≤ A) : radius A ^ 2 = K ^ 2 * q A := by
  rw [radius, mul_pow, sq_sqrt (q_pos hA).le]

theorem Large.window_length (ha : Large A c C) : 100 * τ A ≤ c / A ^ 15 / 2 := by
  have hp := ha.pos
  have hc : 200 ≤ c * A ^ 2 := ha.room.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith [ha.two]) (by decide)) ha.low.le)
  rw [τ]
  field_simp
  linarith only [hc]

theorem Frame.window (hf : Frame A c C u p P I) (ht : t ∈ I.latter) :
    MapsTo (clock A t) Gauss.times I.times := by
  intro s hs
  have hd := hf.large.window_length.trans (div_le_div_of_nonneg_right hf.epoch.2.1 zero_le_two)
  have hτ := τ_pos hf.large.two
  have hl := mul_le_mul_of_nonneg_left hs.2 hτ.le
  have hu := mul_nonneg hτ.le hs.1
  obtain ⟨ht₁, ht₂⟩ := ht
  unfold Epoch.length at hd ht₁
  unfold clock
  constructor <;> linarith only [hd, hl, hu, ht₁, ht₂]

theorem Frame.inside (hf : Frame A c C u p P I) : I.times ⊆ Icc (-2) 0 := by
  intro t ht
  obtain ⟨hl, hu⟩ := hf.epoch.1 ht
  have hh : 0 < h₀ A := by have := hf.large.pos; unfold h₀; positivity
  constructor <;> linarith [hf.stop.1, hf.stop.2.1, hf.stop.2.2.1]

theorem Frame.offset_mem (hf : Frame A c C u p P I) (ht : t ∈ I.latter) (hs : s ∈ Gauss.times) :
    offset P A t s ∈ Icc (h₀ A / 4) (h₀ A / 2) := by
  obtain ⟨hl, hu⟩ := hf.epoch.1 (hf.window ht hs)
  unfold offset
  constructor <;> linarith

theorem root_mem (hA : 2 ≤ A) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2)) : 0 < √h ∧ √h ≤ 1 := by
  have h₁ : 1 ≤ A := by linarith
  have hp : 0 < h₀ A := by unfold h₀; positivity
  have hu : h₀ A ≤ 1 := div_le_self zero_le_one (one_le_pow₀ h₁)
  exact ⟨sqrt_pos.mpr (by linarith [hh.1]), sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hh.2]⟩⟩

theorem seed_inside (hA : 2 ≤ A) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2)) (P : Stop) :
    seed P A h ⊆ ball (P.target A) (2 * distanceScale A) := by
  intro x hx
  have ha : 0 < A := by linarith
  have hr := (mul_le_of_le_one_right (pow_pos ha 140).le (root_mem hA hh).2).trans
    (pow_le_distance hA (by decide))
  have he : dist P.x (P.target A) = distanceScale A := by
    rw [Stop.target, dist_comm, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (d_pos hA)]
  apply mem_ball.mpr
  linarith only [dist_triangle x P.x (P.target A), he, (mem_ball.mp hx).trans_le hr]

end DoubleExp.Lower
