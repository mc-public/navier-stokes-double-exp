module

public import DoubleExp.Smallness.Restriction
public import DoubleExp.Weights.Exhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Auxiliary smooth fields for top-center estimates

Take any point of Q₁/₂. We construct a spacetime cutoff which is one on the
entire closed quarter cylinder ending at the point, and supported strictly
inside Q₁. The cutoff fields are globally smooth but satisfy the original
equations only on the smaller cylinder. No global equations are imposed.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Smallness

open Set Metric Real MeasureTheory Scale Filter
open scoped ENNReal Topology

structure Core (u : Velocity) (p : Pressure) : Prop where
  velocity : ContDiff ℝ (⊤ : ℕ∞) u
  pressure : ContDiff ℝ (⊤ : ℕ∞) p
  solves : LocalSolution u p 0 0 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
  {u : Velocity} {p : Pressure} {z : SpaceTime} {t : ℝ}

def shell : ContDiffBump (0 : Space) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩

def temporal (ht : t < 0) : ContDiffBump (t - 1 / 32) :=
  ⟨1 / 32 - t / 4, 1 / 32 - t / 2, by linarith, by linarith⟩

def cover (ht : t < 0) (w : SpaceTime) := shell w.1 * temporal ht w.2

theorem cover_smooth (ht : t < 0) : ContDiff ℝ (⊤ : ℕ∞) (cover ht) :=
  (shell.contDiff.comp contDiff_fst).mul ((temporal ht).contDiff.comp contDiff_snd)

theorem cover_one (hz : z ∈ Q (1 / 2)) : EqOn (cover hz.2.2) (fun _ ↦ 1) (box z.1 z.2 (1 / 4)) := by
  intro w hw
  have hx : w.1 ∈ closedBall (0 : Space) shell.rIn := by
    change dist w.1 0 ≤ 3 / 4
    exact (dist_triangle _ z.1 _).trans (by linarith [mem_closedBall.mp hw.1, mem_ball.mp hz.1])
  have ht : w.2 ∈ closedBall (z.2 - 1 / 32) (temporal hz.2.2).rIn := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 32 - z.2 / 4) ≤ _ ∧ _ ≤ 1 / 32 - z.2 / 4
    constructor <;> linarith [hw.2.1, hw.2.2, hz.2.2]
  rw [cover, shell.one_of_mem_closedBall hx, (temporal hz.2.2).one_of_mem_closedBall ht, one_mul]

theorem cover_support (hz : z ∈ Q (1 / 2)) : tsupport (cover hz.2.2) ⊆ Q 1 := by
  let D := closedBall (0 : Space) shell.rOut ×ˢ
    closedBall (z.2 - 1 / 32) (temporal hz.2.2).rOut
  have hc : IsClosed D := isClosed_closedBall.prod isClosed_closedBall
  have he : Function.support (cover hz.2.2) ⊆ D := by
    intro w hw
    change shell w.1 * temporal hz.2.2 w.2 ≠ 0 at hw
    refine ⟨?_, ?_⟩
    · exact mem_closedBall.mpr (le_of_not_gt fun h ↦ hw (by rw [shell.zero_of_le_dist h.le,
        zero_mul]))
    · exact mem_closedBall.mpr (le_of_not_gt fun h ↦ hw (by rw [(temporal hz.2.2).zero_of_le_dist
        h.le, mul_zero]))
  refine (closure_minimal he hc).trans ?_
  intro w hw
  have ht := mem_closedBall.mp hw.2
  rw [Real.dist_eq, abs_le] at ht
  change -(1 / 32 - z.2 / 2) ≤ _ ∧ _ ≤ 1 / 32 - z.2 / 2 at ht
  refine ⟨mem_ball.mpr ((mem_closedBall.mp hw.1).trans_lt ?_), ?_, ?_⟩
  · change (7 / 8 : ℝ) < 1
    norm_num
  · linarith [ht.1, hz.2.1]
  · linarith [ht.2, hz.2.2]

theorem smooth_cut {D : Set SpaceTime} (hD : IsOpen D) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D)
    {φ : ScalarField} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ D) :
    ContDiff ℝ (⊤ : ℕ∞) (φ • f) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ tsupport φ
  · exact hφ.contDiffAt.smul (hf.contDiffAt (hD.mem_nhds (hs hw)))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hw] with v hv
    change φ v • f v = 0
    rw [image_eq_zero_of_notMem_tsupport hv, zero_smul]

theorem extension (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Q 1)) (hz : z ∈ Q (1 / 2)) :
    ∃ g : SpaceTime → E, ContDiff ℝ (⊤ : ℕ∞) g ∧ EqOn g f (box z.1 z.2 (1 / 4)) := by
  refine ⟨cover hz.2.2 • f, smooth_cut (isOpen_ball.prod isOpen_Ioo) hf
    (cover_smooth _) (cover_support hz), ?_⟩
  intro w hw
  change cover hz.2.2 w • f w = f w
  rw [cover_one hz hw, one_smul]

theorem scaled_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Space) (b r k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaled x b r k f) :=
  (hf.comp (image_smooth x b r)).const_smul k

theorem scaled_center (hu : ContDiff ℝ (⊤ : ℕ∞) u) (z : SpaceTime) {r : ℝ} (hr : 0 < r) :
    scaledSize (velocity z.1 z.2 r u) 1 0 = scaledSize u r z := by
  have he : Scale.image z.1 z.2 r 0 = z := by simp [Scale.image, Parabolic.point, clock]
  rw [Scale.size_eq (z := 0) z.1 hr Conj.Cut.univ_interval hu.contDiffOn (mem_univ _), he]

theorem model (hs : LocalSolution u p 0 0 1) (hz : z ∈ Q (1 / 2)) :
    ∃ v q, Core v q ∧ localSize v q 0 0 1 = localSize u p z.1 z.2 (1 / 4) ∧
      scaledSize v 1 0 = scaledSize u (1 / 4) z := by
  obtain ⟨v, hv, hv'⟩ := extension hs.1 hz
  obtain ⟨q, hq, hq'⟩ := extension hs.2.1 hz
  have hi := open_in_box z.1 z.2 (1 / 4)
  have hsol := restrict_solution hs (hi.trans (quarter_inside hz)) (hv'.mono hi) (hq'.mono hi)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨velocity z.1 z.2 (1 / 4) v, pressure z.1 z.2 (1 / 4) q,
    ⟨scaled_smooth hv _ _ _ _, scaled_smooth hq _ _ _ _, unit_solution hr hsol⟩, ?_, ?_⟩
  · rw [unit_size _ _ _ _ hr, same_size (hv'.mono hi) (hq'.mono hi)]
  · rw [scaled_center hv z hr]
    have ht : z ∈ topCylinder z.1 z.2 (1 / 4) :=
      ⟨mem_ball_self hr, sub_lt_self _ (by positivity), le_rfl⟩
    exact size_agree isOpen_ball (hv'.mono (top_in_box _ _ _)) ht _

end DoubleExp.Smallness
