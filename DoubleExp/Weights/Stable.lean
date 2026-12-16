module

public import DoubleExp.Weights.Error

/-! # Locality of the two densities under exhaustion

For every fixed spatial point and every time, including either endpoint, the cutoff
eventually leaves the integrands exactly unchanged. This step needs no global bounds.
-/

public section
noncomputable section
namespace DoubleExp.Conj.Cut

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V U : SpaceTime → E} {z : SpaceTime} {n : ℕ}

theorem local_dx (i : Fin 3)
    (he : (fun y ↦ U (y, z.2)) =ᶠ[𝓝 z.1] (fun y ↦ V (y, z.2))) :
    (fun y ↦ dx i U (y, z.2)) =ᶠ[𝓝 z.1] (fun y ↦ dx i V (y, z.2)) := by
  filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
  exact congrArg (fun L : Space →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) hx

theorem local_trunc (V : SpaceTime → E) (z : SpaceTime) (hn : cutoff n =ᶠ[𝓝 z.1] 1) :
    (fun y ↦ trunc n V (y, z.2)) =ᶠ[𝓝 z.1] (fun y ↦ V (y, z.2)) := by
  filter_upwards [hn] with x hx
  change cutoff n x • V (x, z.2) = V (x, z.2)
  rw [show cutoff n x = 1 from hx, one_smul]

theorem same_heat (V : SpaceTime → E) (J : Set ℝ) (hn : cutoff n =ᶠ[𝓝 z.1] 1) :
    backwardHeat J (trunc n V) z = backwardHeat J V z := by
  have ht : (fun t ↦ trunc n V (z.1, t)) = fun t ↦ V (z.1, t) := by
    funext t
    change cutoff n z.1 • V (z.1, t) = V (z.1, t)
    rw [show cutoff n z.1 = 1 from hn.eq_of_nhds, one_smul]
  rw [backwardHeat, backwardHeat, dt, ht]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    (local_dx (z := z) i (local_dx (z := z) i (local_trunc V z hn))).eq_of_nhds

theorem same_forms (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E)
    (hn : cutoff n =ᶠ[𝓝 z.1] 1) :
    m.density J g (trunc n V) z = m.density J g V z ∧
    m.exchange J g (trunc n V) z = m.exchange J g V z := by
  have hV := local_trunc V z hn
  have hf : (fun y ↦ conjugate g (trunc n V) (y, z.2)) =ᶠ[𝓝 z.1]
      (fun y ↦ conjugate g V (y, z.2)) := by
    filter_upwards [hV] with x hx
    exact congrArg (fun v ↦ Real.exp (g (x, z.2) / 2) • v) hx
  have he : trunc n V z = V z := hV.eq_of_nhds
  have hc : conjugate g (trunc n V) z = conjugate g V z := hf.eq_of_nhds
  have hd (i : Fin 3) : dx i (trunc n V) z = dx i V z := (local_dx (z := z) i hV).eq_of_nhds
  have hp (i : Fin 3) : dx i (conjugate g (trunc n V)) z = dx i (conjugate g V) z :=
    (local_dx (z := z) i hf).eq_of_nhds
  cases m with
  | first => simp only [Mode.density, Mode.exchange, gradSq, hessianTerm, hc, hp, and_self]
  | second => simp only [Mode.density, Mode.exchange, gradSq, hessianTerm, he, hd, and_self]

theorem density_stable (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E) (z : SpaceTime) :
    ∀ᶠ n in atTop, m.density J g (trunc n V) z = m.density J g V z := by
  filter_upwards [eventually_one z.1] with n hn using (same_forms (z := z) m J g V hn).1

theorem bulk_stable (m : Mode) (J : Set ℝ) (g : Scalar) (V : SpaceTime → E)
    (k k' : ℝ → ℝ) (z : SpaceTime) :
    ∀ᶠ n in atTop, m.bulk J g (trunc n V) k k' z = m.bulk J g V k k' z := by
  filter_upwards [eventually_one z.1] with n hn
  obtain ⟨he, hd⟩ := same_forms (z := z) m J g V hn
  rw [Mode.bulk, Mode.bulk, he, hd, heatCost, heatCost, same_heat (z := z) V J hn]

end DoubleExp.Conj.Cut
