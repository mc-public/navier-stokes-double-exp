module

public import DoubleExp.Growth.Tail
import Mathlib.Tactic.Linarith

/-! # Locality on closed time strips

The full space-time jets are computed within the stipulated closed strip. After
proving smoothness on a union with a genuine overlap, their restrictions to each
piece agree even at its endpoints. This transfers the essential bounds order by order.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Growth

open Set MeasureTheory Conj
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : SpaceTime → E}
  {I J : Set ℝ} {a b d e : ℝ} {u v : Velocity} {p q : Pressure}

theorem smoothL2_congr (hm : MeasurableSet I) (hf : SmoothL2 f I) (he : EqOn g f (strip I)) :
    SmoothL2 g I := by
  refine ⟨hf.1.congr he, fun n ↦ ?_⟩
  obtain ⟨K, hk, h⟩ := hf.2 n
  refine ⟨K, hk, ?_⟩
  filter_upwards [ae_restrict_mem hm, h] with s hs hu
  have hd (x : Space) := iteratedFDerivWithin_congr (𝕜 := ℝ) he
    (show (x, s) ∈ strip I from ⟨mem_univ _, hs⟩) n
  simp_rw [hd]
  exact hu

theorem solves_congr (hs : SolvesOn u p I) (hu : EqOn v u (strip I)) (hp : EqOn q p (strip I)) :
    SolvesOn v q I := by
  have hc (i : Fin 3) : EqOn (fun z ↦ v z i) (fun z ↦ u z i) (strip I) := by
    intro z hz
    simp only [hu hz]
  have hflux (i j : Fin 3) : EqOn (fun z ↦ v z i * v z j) (fun z ↦ u z i * u z j) (strip I) := by
    intro z hz
    simp only [hu hz]
  intro z hz
  obtain ⟨hd, he⟩ := hs z hz
  constructor
  · exact (Finset.sum_congr rfl fun i _ ↦ dx_congr isOpen_univ (hc i) i hz).trans hd
  intro i
  rw [dt_congr (hc i) hz, lap_congr (hc i) hz, dx_congr isOpen_univ hp i hz,
    Finset.sum_congr rfl (fun j _ ↦ dx_congr isOpen_univ (hflux i j) j hz)]
  exact he i

theorem classical_congr (hs : ClassicalOn u p I) (hu : EqOn v u (strip I))
    (hp : EqOn q p (strip I)) : ClassicalOn v q I := by
  intro a b hab hi
  obtain ⟨h₁, h₂, he⟩ := hs a b hab hi
  have hsub : strip (Icc a b) ⊆ strip I := fun _ hz ↦ ⟨mem_univ _, hi hz.2⟩
  exact ⟨smoothL2_congr measurableSet_Icc h₁ (hu.mono hsub),
    smoothL2_congr measurableSet_Icc h₂ (hp.mono hsub),
    solves_congr he (hu.mono hsub) (hp.mono hsub)⟩

theorem smooth_overlap (hbd : b < d) (h₁ : Smooth (Icc a d) f) (h₂ : Smooth (Icc b e) f) :
    Smooth (Icc a e) f := by
  apply contDiffOn_of_locally_contDiffOn
  intro z _
  rcases lt_or_ge z.2 d with h | h
  · refine ⟨univ ×ˢ Iio d, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, h⟩, h₁.mono ?_⟩
    exact fun _ hy ↦ ⟨mem_univ _, hy.1.2.1, le_of_lt hy.2.2⟩
  · refine ⟨univ ×ˢ Ioi b, isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, hbd.trans_le h⟩, h₂.mono ?_⟩
    exact fun _ hy ↦ ⟨mem_univ _, le_of_lt hy.2.2, hy.1.2.2⟩

theorem jet_restrict {n : ℕ} (hi : IntervalOK I) (hj : IntervalOK J) (hsub : I ⊆ J)
    (hf : Smooth J f) {t : ℝ} (ht : t ∈ I) (x : Space) :
    iteratedFDerivWithin ℝ n f (strip I) (x, t) = iteratedFDerivWithin ℝ n f (strip J) (x, t) :=
  iteratedFDerivWithin_subset (fun _ hz ↦ ⟨mem_univ _, hsub hz.2⟩) hi.strip_unique hj.strip_unique
    (hf.of_le (by simp)) ⟨mem_univ _, ht⟩

theorem jet_piece {n : ℕ} (hi : IntervalOK I) (hj : IntervalOK J) (hsub : I ⊆ J)
    (hm : MeasurableSet I) (hf : Smooth J f) {K B : ℝ≥0∞} (hk : K ≤ B)
    (h : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x ↦ iteratedFDerivWithin ℝ n f (strip I) (x, t)) 2 volume ≤ K) :
    ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x ↦ iteratedFDerivWithin ℝ n f (strip J) (x, t)) 2 volume ≤ B := by
  filter_upwards [ae_restrict_mem hm, h] with t ht he
  simp_rw [jet_restrict hi hj hsub hf ht] at he
  exact he.trans hk

theorem overlap_eq (hab : a < b) (hbd : b < d) (hde : d < e) :
    Icc a e = Icc a d ∪ Icc b e := by
  ext t
  simp only [mem_Icc, mem_union]
  constructor
  · intro h
    rcases le_total t d with h' | h'
    · exact .inl ⟨h.1, h'⟩
    · exact .inr ⟨hbd.le.trans h', h.2⟩
  · rintro (h | h)
    · exact ⟨h.1, h.2.trans hde.le⟩
    · exact ⟨hab.le.trans h.1, h.2⟩

theorem smoothL2_overlap (hab : a < b) (hbd : b < d) (hde : d < e)
    (h₁ : SmoothL2 f (Icc a d)) (h₂ : SmoothL2 f (Icc b e)) : SmoothL2 f (Icc a e) := by
  have hs := smooth_overlap hbd h₁.1 h₂.1
  have hj := interval_closed ((hab.trans hbd).trans hde)
  refine ⟨hs, fun n ↦ ?_⟩
  obtain ⟨K, hk, ha⟩ := h₁.2 n
  obtain ⟨L, hl, hb⟩ := h₂.2 n
  refine ⟨max K L, max_lt hk hl, ?_⟩
  have hu : volume.restrict (Icc a e) = volume.restrict (Icc a d ∪ Icc b e) := by
    rw [overlap_eq hab hbd hde]
  rw [hu, ae_restrict_union_iff]
  exact ⟨jet_piece (interval_closed (hab.trans hbd)) hj (Icc_subset_Icc le_rfl hde.le)
    measurableSet_Icc hs (le_max_left _ _) ha,
    jet_piece (interval_closed (hbd.trans hde)) hj (Icc_subset_Icc hab.le le_rfl)
      measurableSet_Icc hs (le_max_right _ _) hb⟩

theorem solves_piece (hi : IntervalOK I) (hj : IntervalOK J) (hsub : I ⊆ J)
    (hu : Smooth J u) (he : SolvesOn u p I) (z : SpaceTime) (hz : z ∈ strip I) :
    (∑ j : Fin 3, dx j (fun w ↦ u w j) z) = 0 ∧
    ∀ i : Fin 3, dt J (fun w ↦ u w i) z - lap (fun w ↦ u w i) z +
      (∑ j : Fin 3, dx j (fun w ↦ u w i * u w j) z) + dx i p z = 0 := by
  refine ⟨(he z hz).1, fun i ↦ ?_⟩
  have h₁ := has_dt hj.unique (smooth_component i hu)
    (show z ∈ strip J from ⟨mem_univ _, hsub hz.2⟩)
  have hd : dt I (fun w ↦ u w i) z = dt J (fun w ↦ u w i) z :=
    (h₁.mono hsub).derivWithin (hi.unique _ hz.2)
  rw [← hd]
  exact (he z hz).2 i

theorem solves_overlap (hab : a < b) (hbd : b < d) (hde : d < e) (hu : Smooth (Icc a e) u)
    (h₁ : SolvesOn u p (Icc a d)) (h₂ : SolvesOn u p (Icc b e)) : SolvesOn u p (Icc a e) := by
  have hj := interval_closed ((hab.trans hbd).trans hde)
  intro z hz
  have he := hz.2
  rw [overlap_eq hab hbd hde] at he
  rcases he with h | h
  · exact solves_piece (interval_closed (hab.trans hbd)) hj (Icc_subset_Icc le_rfl hde.le)
      hu h₁ z ⟨mem_univ _, h⟩
  · exact solves_piece (interval_closed (hbd.trans hde)) hj (Icc_subset_Icc hab.le le_rfl)
      hu h₂ z ⟨mem_univ _, h⟩

end DoubleExp.Growth
