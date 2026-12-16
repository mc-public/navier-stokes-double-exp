module

public import DoubleExp.Epoch.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Lemma 3.3 reduced to a quantitative free-flow perturbation estimate

The normalized interval is pulled back as one interval for every spatial point.
The independent analytic inputs are the L⁶ time integral, smallness on cylinders,
and the pressure estimate with exponent 9/4.
-/

public section
noncomputable section
namespace DoubleExp.GoodTime

open Set Real Conj

variable {A c b : ℝ} {P : Stop} {u : Velocity} {p : Pressure}

theorem inverse_point (ha : 2 ≤ A) {z : SpaceTime} (hz : z ∈ strip (recover P A c b).times) :
    ∃ w ∈ strip (Icc (b - radius c A ^ 2 / 16) b),
      Scale.image P.x (-P.s) (zoom A) w = z := by
  have hr := zoom_pos ha
  let t := (z.2 - -P.s) / zoom A ^ 2
  have ht : Scale.clock (-P.s) (zoom A) t = z.2 := by
    rw [Scale.clock, show t = _ from rfl, mul_div_cancel₀ _ (pow_pos hr 2).ne', add_sub_cancel]
  have hm := Scale.clock_strict (-P.s) hr
  have hlo : b - radius c A ^ 2 / 16 ≤ t := hm.le_iff_le.mp (hz.2.1.trans_eq ht.symm)
  have hhi : t ≤ b := hm.le_iff_le.mp (ht.le.trans hz.2.2)
  refine ⟨((zoom A)⁻¹ • (z.1 - P.x), t), ⟨mem_univ _, hlo, hhi⟩, ?_⟩
  change (P.x + zoom A • ((zoom A)⁻¹ • (z.1 - P.x)), Scale.clock (-P.s) (zoom A) t) = z
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel, ht]

theorem scaled_critical (ha : 2 ≤ A) (data : OneScale A u p) (hp : P.Valid A u) :
    CriticalBound (Scale.velocity P.x (-P.s) (zoom A) u) interval A := by
  intro s hs
  have hv := (data.1 (-2) 0 (by norm_num) Subset.rfl).1.1
  have ht := clock_fits ha hp hs
  exact (Scale.critical_norm P.x (zoom_pos ha) (slice_continuous hv ht)).trans_le
    (data.2.1 _ ht)

theorem recover_valid (ha : 2 ≤ A) (hc : 0 < c) (data : OneScale A u p)
    (hp : P.Valid A u) (hl : -1 / 4 ≤ b - radius c A ^ 2) (hu : b ≤ -1 / 8)
    (hs : ∀ w ∈ strip (Icc (b - radius c A ^ 2 / 16) b),
      scaledSize (Scale.velocity P.x (-P.s) (zoom A) u) (radius c A) w ≤ 1) :
    (recover P A c b).Valid P A (lengthCost c) (cost c) u := by
  have hA : 0 < A := by linarith
  have hlen := length_eq ha P c b
  refine ⟨placement ha P hl hu, hlen.ge, hlen.le.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  intro z hz
  obtain ⟨w, hw, he⟩ := inverse_point ha hz
  have ht : w.2 ∈ interval := ⟨by linarith [hw.2.1, sq_nonneg (radius c A)],
    by linarith [hw.2.2]⟩
  have hv := (data.1 (-2) 0 (by norm_num) Subset.rfl).1.1
  have hh := hs w hw
  rw [Scale.size_mul (z := w) P.x _ (zoom_pos ha) interval_ok hv (clock_fits ha hp ht), he] at hh
  exact physical_bounds ha hc hh

theorem of_normalized (h : Normalized) : RegularEpoch := by
  obtain ⟨c, hc, _, h⟩ := h
  have hl : 0 < lengthCost c := by unfold lengthCost; positivity
  refine ⟨lengthCost c, cost c, 2, hl, hl.trans_le (le_max_left _ _), le_rfl, ?_⟩
  intro A u p P ha data hp
  have he := Scale.classical P.x (zoom_pos ha) (clock_fits ha hp) data.1
  obtain ⟨b, h₁, h₂, h₃⟩ := h ha he (scaled_critical ha data hp)
  exact ⟨recover P A c b, recover_valid ha hc data hp h₁ h₂ h₃⟩

end DoubleExp.GoodTime

namespace DoubleExp

theorem epoch_of_six (small : LocalSmallness) (pressure : PressureBound (9 / 4))
    (heat : GoodTime.SixBudget) : RegularEpoch :=
  GoodTime.of_normalized (GoodTime.normalized small (GoodTime.budget pressure heat))

end DoubleExp
