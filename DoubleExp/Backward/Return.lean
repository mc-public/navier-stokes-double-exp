module

public import DoubleExp.Backward.Initial
public import DoubleExp.Scale.Vorticity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Returning the normalized backward test to the original bad point

The normalized test is an explicit remaining proposition. The proof here quantifies
over all admissible offsets h of the same stop, including both endpoints. Squaring
the final comparison avoids fractional powers without changing the scale exponents.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Backward

open MeasureTheory Set Metric Real Conj
open scoped ENNReal

/-- The implication `eq:backtest` on the normalized interval, with the small vorticity
hypothesis in squared form and an absolute coefficient at the terminal time. -/
def UnitTest : Prop :=
  ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧ ∀ {B : ℝ} {v : Velocity} {p : Pressure},
    B₀ ≤ B → Trial B v p → scaledSize v 1 (0, 0) ≤ C / B

variable {A h r C : ℝ} {P : Stop} {u : Velocity} {p : Pressure}

theorem parameter_ge (ha : 2 ≤ A) : A ≤ A ^ 10 :=
  le_self_pow₀ (by linarith) (by decide)

theorem times_map (ha : 2 ≤ A) (hp : P.Valid A u) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2)) :
    MapsTo (Scale.clock (-P.s) (√h)) times (Icc (-2) 0) := by
  have hpos : 0 < A := by linarith
  have hgap : 0 < h₀ A := by unfold h₀; positivity
  have he : 0 < h := by linarith [hh.1]
  intro s hs
  rw [Scale.clock, sq_sqrt he.le]
  constructor <;> linarith only [hp.1, hp.2.1, hp.2.2.1, hh.2, hgap,
    mul_le_mul_of_nonneg_left hs.1 he.le, mul_le_mul_of_nonneg_left hs.2 he.le]

theorem failed_seed (ha : 2 ≤ A) (hp : P.Valid A u) (data : OneScale A u p)
    (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2))
    (hn : enstrophy u (ball P.x (A ^ 140 * √h)) (-P.s - h) ≤
      ENNReal.ofReal (1 / (A ^ 120 * √h))) :
    Trial (A ^ 10) (Scale.velocity P.x (-P.s) (√h) u) (Scale.pressure P.x (-P.s) (√h) p) := by
  have hA : 0 < A := by linarith
  have h₀' : 0 < h₀ A := by unfold h₀; positivity
  have hpos : 0 < h := by linarith [hh.1]
  have hr := sqrt_pos.mpr hpos
  have hu := (data.1 (-2) 0 (by norm_num) Subset.rfl).1.1
  have hm := times_map ha hp hh
  have ht := parameter_ge ha
  refine ⟨ha.trans ht, Scale.classical _ hr hm data.1, ?_, ?_⟩
  · intro s hs
    have hv := Scale.critical_norm P.x hr (slice_continuous hu (hm hs))
    exact hv.trans_le ((data.2.1 _ (hm hs)).trans (ENNReal.ofReal_le_ofReal ht))
  · have he : Scale.clock (-P.s) (√h) (-1) = -P.s - h := by
      rw [Scale.clock, sq_sqrt hpos.le]; ring
    rw [Scale.enstrophy_eq P.x _ hr hu (hm initial_mem), he, R, ← pow_mul,
      show 10 * 14 = 140 by rfl, ← pow_mul, show 10 * 12 = 120 by rfl]
    refine (mul_le_mul_right hn _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hr.le, mul_one_div, mul_comm (A ^ 120),
      ← div_div, div_self hr.ne']

theorem size_lower (hr : 0 < r) (hu : r ≤ 1) (v : Velocity) (z : SpaceTime) :
    r ^ 3 * scaledSize v 1 z ≤ scaledSize v r z := by
  have h₁ : r ^ 2 ≤ r := by nlinarith
  have h₂ : r ^ 3 ≤ r ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hu
  simp only [scaledSize, one_pow, one_mul, mul_add]
  linarith only [mul_le_mul_of_nonneg_right (h₂.trans h₁) (norm_nonneg (v z)),
    mul_le_mul_of_nonneg_right h₂ (gradNorm_nonneg v z),
    mul_le_mul_of_nonneg_right h₂ (norm_nonneg (curl v z))]

theorem ratio_small (ha : 2 ≤ A) (hc : 0 < C) (hbig : 8 * C ≤ A)
    (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2)) : C / A ^ 10 ≤ √h ^ 3 := by
  have hp : 0 < A := by linarith
  have hl : 0 < h₀ A := by unfold h₀; positivity
  have hpos : 0 < h := by linarith [hh.1]
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * C) hbig 2
  have hu : A ^ 2 ≤ A ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, mul_comm 3 2, pow_mul, sq_sqrt hpos.le]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh.1 3)
  rw [h₀]
  field_simp
  linarith only [hw, hu]

theorem test_contradiction (ha : 2 ≤ A) (hc : 0 < C) (hbig : 8 * C ≤ A)
    (hp : P.Valid A u) (data : OneScale A u p) (hh : h ∈ Icc (h₀ A / 4) (h₀ A / 2))
    (he : scaledSize (Scale.velocity P.x (-P.s) (√h) u) 1 (0, 0) ≤ C / A ^ 10) : False := by
  have hA : 0 < A := by linarith
  have h₀' : 0 < h₀ A := by unfold h₀; positivity
  have hu : h₀ A ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith : 1 ≤ A))
  have hr := sqrt_pos.mpr (by linarith [hh.1] : 0 < h)
  have hr' : √h ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hh.2]⟩
  have hv := (data.1 (-2) 0 (by norm_num) Subset.rfl).1.1
  have ht := times_map ha hp hh (show (0 : ℝ) ∈ times from right_mem_Icc.mpr (by norm_num))
  have hi : Scale.image P.x (-P.s) (√h) (0, 0) = (P.x, -P.s) := by
    simp [Scale.image, Parabolic.point, Scale.clock]
  rw [Scale.size_eq (z := (0, 0)) P.x hr (interval_closed (by norm_num)) hv ht, hi] at he
  have hl := (size_lower hr hr' u (P.x, -P.s)).trans (he.trans (ratio_small ha hc hbig hh))
  have hbad : 1 < scaledSize u 1 (P.x, -P.s) := hp.2.2.2.1
  exact not_le_of_gt (lt_mul_of_one_lt_right (pow_pos hr 3) hbad) hl

end DoubleExp.Backward

namespace DoubleExp

/-- Lemma 3.2 from its unit-time test, with the exact strict threshold for every h. -/
theorem concentration_of_test (test : Backward.UnitTest) : BackwardConcentration := by
  obtain ⟨C, B₀, hc, hb, htest⟩ := test
  refine ⟨max B₀ (8 * C), hb.trans (le_max_left _ _), ?_⟩
  intro A u p P hA data hp h hh
  obtain ⟨ha, hbig⟩ := max_le_iff.mp hA
  have h₂ := hb.trans ha
  by_contra! hn
  have htrial := Backward.failed_seed h₂ hp data hh hn
  exact Backward.test_contradiction h₂ hc hbig hp data hh
    (htest (ha.trans (Backward.parameter_ge h₂)) htrial)

end DoubleExp
