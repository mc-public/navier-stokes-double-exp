module

public import DoubleExp.Weights.Quadratic
public import DoubleExp.Weights.Operators
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! # The pointwise commutator as a second-order operator

We first commute D with scalar multiplication, then with the spatial Laplacian.
In the latter step the constant spatial Hessian kills the third-order terms in the phase.
-/

@[expose] public section
noncomputable section
namespace DoubleExp.Conj

open Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {z : SpaceTime} {g a : Scalar} {f v : SpaceTime → E}

def remainder (J : Set ℝ) (g : Scalar) : Scalar := dt J (q J g) - drift g (q J g)

def twiceH (g : Scalar) (s : ℝ) (k : Fin 3 × Fin 3) : ℝ :=
  2 * dx k.1 (dx k.2 g) (0, s)

theorem smooth_remainder (h : IntervalOK J) (hg : Smooth J g) : Smooth J (remainder J g) :=
  (h.temporal (h.smooth_q hg)).sub (h.smooth_drift hg (h.smooth_q hg))

theorem twiceH_at (hg : Quadratic J g) (hz : z ∈ strip J) (i j : Fin 3) :
    twiceH g z.2 (i, j) = 2 * dx i (dx j g) z := by
  obtain ⟨C, hc⟩ := hg.hessian_constant hz.2 i j
  unfold twiceH
  exact congrArg (fun r : ℝ ↦ 2 * r) ((hc 0).trans (hc z.1).symm)

theorem drift_sub (g : Scalar) (hf : Smooth J f) (hv : Smooth J v) (hz : z ∈ strip J) :
    drift g (f - v) z = drift g f z - drift g v z := by
  simp only [drift, space_sub hf hv hz, smul_sub, Finset.sum_sub_distrib]

theorem D_sub (h : IntervalOK J) (g : Scalar) (hf : Smooth J f) (hv : Smooth J v)
    (hz : z ∈ strip J) : D J g (f - v) z = D J g f z - D J g v z := by
  simp only [D, time_sub h hf hv hz, drift_sub g hf hv hz, Pi.sub_apply, smul_sub]
  abel

theorem drift_smul (g : Scalar) (ha : Smooth J a) (hf : Smooth J f) (hz : z ∈ strip J) :
    drift g (a • f) z = a z • drift g f z + drift g a z • f z := by
  rw [drift, drift, drift, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dx_smul i isOpen_univ ha hf hz, smul_eq_mul]
  module

theorem D_smul (h : IntervalOK J) (g : Scalar) (ha : Smooth J a) (hf : Smooth J f)
    (hz : z ∈ strip J) : D J g (a • f) z =
      a z • D J g f z + (dt J a z - drift g a z) • f z := by
  rw [D, time_smul h ha hf hz, drift_smul g ha hf hz, D]
  change _ - _ • (a z • f z) = _
  module

theorem lap_drift_component (h : IntervalOK J) (hg : Quadratic J g) (hf : Smooth J f)
    (hz : z ∈ strip J) (j : Fin 3) :
    lap (dx j g • dx j f) z = dx j g z • dx j (lap f) z +
      ∑ i : Fin 3, (2 * dx i (dx j g) z) • dx i (dx j f) z := by
  rw [lap_smul isOpen_univ h.unique (h.spatial hg.smooth j) (h.spatial hf j) hz,
    hg.lap_dx hz j, zero_smul, add_zero, h.dx_lap hf hz j, Finset.smul_sum]
  simp only [mul_smul]

theorem lap_drift (h : IntervalOK J) (hg : Quadratic J g) (hf : Smooth J f)
    (hz : z ∈ strip J) : lap (drift g f) z = drift g (lap f) z +
      ∑ k : Fin 3 × Fin 3, twiceH g z.2 k • dx k.1 (dx k.2 f) z := by
  refine (lap_sum h (fun i ↦ dx i g • dx i f)
    (fun i ↦ (h.spatial hg.smooth i).smul (h.spatial hf i)) hz).trans ?_
  simp only [lap_drift_component h hg hf hz, Finset.sum_add_distrib, Fintype.sum_prod_type,
    twiceH_at hg hz, drift]
  rw [Finset.sum_comm (f := fun j i ↦ (2 * dx i (dx j g) z) • dx i (dx j f) z)]

theorem lap_constant_slice (h : IntervalOK J) (hg : Quadratic J g) (hf : Smooth J f)
    (hz : z ∈ strip J) :
    lap ((fun y ↦ lap g y / 2) • f) z = (lap g z / 2) • lap f z := by
  obtain ⟨C, hc⟩ := hg.lap_constant hz.2
  have he : EqOn ((fun y ↦ lap g y / 2) • f) ((lap g z / 2) • f) (strip {z.2}) := by
    rintro ⟨x, s⟩ ⟨_, hs⟩
    change s = z.2 at hs
    subst s
    change (lap g (x, z.2) / 2) • f (x, z.2) = _
    rw [(hc x).trans (hc z.1).symm]
    rfl
  exact (lap_congr_on he (show z ∈ strip {z.2} from ⟨mem_univ _, rfl⟩)).trans
    (lap_const _ h hf hz)

theorem lap_D (h : IntervalOK J) (hg : Quadratic J g) (hf : Smooth J f)
    (hz : z ∈ strip J) : lap (D J g f) z = D J g (lap f) z -
      ∑ k : Fin 3 × Fin 3, twiceH g z.2 k • dx k.1 (dx k.2 f) z := by
  have hu : Smooth J (dt J f - drift g f) := (h.temporal hf).sub (h.smooth_drift hg.smooth hf)
  have hv := ((h.laplacian hg.smooth).div_const 2).smul hf
  change lap (dt J f - drift g f - (fun y ↦ lap g y / 2) • f) z = _
  rw [lap_difference h hu hv hz, lap_difference h (h.temporal hf) (h.smooth_drift hg.smooth hf) hz,
    lap_drift h hg hf hz, lap_constant_slice h hg hf hz, D, h.dt_lap hf hz]
  abel

/-- Pointwise evaluation of D(Af) − A(Df). -/
theorem commutator_eq (h : IntervalOK J) (hg : Quadratic J g) (hf : Smooth J f)
    (hz : z ∈ strip J) : commutator J g f z = remainder J g z • f z -
      ∑ k : Fin 3 × Fin 3, twiceH g z.2 k • dx k.1 (dx k.2 f) z := by
  have he : A J g f = q J g • f - lap f := by
    funext y
    change -lap f y + q J g y • f y = q J g y • f y - lap f y
    abel
  have hq := h.smooth_q hg.smooth
  rw [commutator, Pi.sub_apply, he, D_sub h g (hq.smul hf) (h.laplacian hf) hz,
    D_smul h g hq hf hz, A, lap_D h hg hf hz, remainder, Pi.sub_apply]
  abel

end DoubleExp.Conj
