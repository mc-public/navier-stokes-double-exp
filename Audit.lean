import DoubleExp

/- These are target type and definition checks, not certificates for the paper. -/
#check (DoubleExp.Regularity : Prop)
#check (DoubleExp.Blowup : Prop)
#check (DoubleExp.SlabMass : Prop)
#check (DoubleExp.LocalSmallness : Prop)
#check (DoubleExp.StoppingPoint : Prop)
#check (DoubleExp.BackwardConcentration : Prop)
#check (DoubleExp.RegularEpoch : Prop)
#check (DoubleExp.ConjugationIdentity : Prop)
#check (DoubleExp.DecayingGaussian : Prop)
#check (DoubleExp.FiniteSlab : Prop)
#check (DoubleExp.TargetBallLower : Prop)
#check (DoubleExp.TerminalEnstrophy : Prop)

#print axioms DoubleExp.Regularity
#print axioms DoubleExp.Blowup
#print axioms DoubleExp.SlabMass
#print axioms DoubleExp.LocalSmallness
#print axioms DoubleExp.StoppingPoint
#print axioms DoubleExp.BackwardConcentration
#print axioms DoubleExp.RegularEpoch
#print axioms DoubleExp.ConjugationIdentity
#print axioms DoubleExp.DecayingGaussian
#print axioms DoubleExp.FiniteSlab
#print axioms DoubleExp.TargetBallLower
#print axioms DoubleExp.TerminalEnstrophy

/- The following checks concern proved auxiliary lemmas. -/
#print axioms DoubleExp.reserve_exponents
#print axioms DoubleExp.restart_weight
#print axioms DoubleExp.scale_slabs_disjoint
#print axioms DoubleExp.classicalOn_zero
#print axioms DoubleExp.criticalBound_zero
#print axioms DoubleExp.extendsPast_zero
#print axioms DoubleExp.ClassicalOn.mono
#print axioms DoubleExp.one_lt_logScale
#print axioms DoubleExp.logScale_rpow_ofReal_pos
#print axioms DoubleExp.logScale_rpow_ofReal_lt_top
#print axioms DoubleExp.Q₀_pos
#print axioms DoubleExp.SignCheck.time
#print axioms DoubleExp.SignCheck.first
#print axioms DoubleExp.SignCheck.second
#print axioms DoubleExp.SignCheck.laplacian
#print axioms DoubleExp.SignCheck.backward

/- The conditional covering proof audits the corresponding slice, cost and time lemmas. -/
#print axioms DoubleExp.Restart.choose_next
#print axioms DoubleExp.Restart.lower_reserve
#print axioms DoubleExp.Restart.upper_reserve
#print axioms DoubleExp.Restart.slab_room
#print axioms DoubleExp.Restart.cost_small
#print axioms DoubleExp.Restart.contraction_budget
#print axioms DoubleExp.Restart.cover
#print axioms DoubleExp.Restart.chart_preserving
#print axioms DoubleExp.Restart.upper_on_ball
#print axioms DoubleExp.Restart.incompatible
#print axioms DoubleExp.Restart.terminal_of_steps

example : DoubleExp.RegularEpoch → DoubleExp.TargetBallLower → DoubleExp.Restart.Propagation →
    DoubleExp.TerminalEnstrophy := DoubleExp.Restart.terminal_of_steps

#print axioms DoubleExp.Restart.normalized_sq
#print axioms DoubleExp.Restart.radius_spec
#print axioms DoubleExp.Restart.parameters
#print axioms DoubleExp.Restart.input_domain
#print axioms DoubleExp.Restart.output_domain
#print axioms DoubleExp.Restart.time_domain
#print axioms DoubleExp.Restart.time_output
#print axioms DoubleExp.Restart.input_rate
#print axioms DoubleExp.Restart.output_rate
#print axioms DoubleExp.Restart.decay_rate
#print axioms DoubleExp.Restart.dilate_integral
#print axioms DoubleExp.Restart.slab_split
#print axioms DoubleExp.Restart.kinetic_scaled
#print axioms DoubleExp.Restart.input_trace
#print axioms DoubleExp.Restart.transfer_output
#print axioms DoubleExp.Restart.transverse_mass
#print axioms DoubleExp.Restart.section_bound
#print axioms DoubleExp.Restart.normalized_input
#print axioms DoubleExp.Restart.propagation_of_controls
#print axioms DoubleExp.Restart.terminal_of_controls

example : DoubleExp.FiniteSlab → DoubleExp.Restart.NormalizedControls →
    DoubleExp.Restart.Propagation := DoubleExp.Restart.propagation_of_controls

example : DoubleExp.RegularEpoch → DoubleExp.TargetBallLower → DoubleExp.FiniteSlab →
    DoubleExp.Restart.NormalizedControls → DoubleExp.TerminalEnstrophy :=
  DoubleExp.Restart.terminal_of_controls

#print axioms DoubleExp.dx_comm
#print axioms DoubleExp.dt_dx_comm
#print axioms DoubleExp.heat_smul_static
#print axioms DoubleExp.Parabolic.reverse_heat
#print axioms DoubleExp.Restart.multiplier_grad
#print axioms DoubleExp.Restart.multiplier_lap
#print axioms DoubleExp.Restart.weighted_product
#print axioms DoubleExp.Restart.controls_of_profile
#print axioms DoubleExp.Restart.profile_bounds
#print axioms DoubleExp.Restart.normalized_of_law
#print axioms DoubleExp.Restart.propagation_of_law

example : DoubleExp.FiniteSlab → DoubleExp.VorticityLaw → DoubleExp.Restart.Propagation :=
  DoubleExp.Restart.propagation_of_law

#print axioms DoubleExp.momentum_derivative
#print axioms DoubleExp.Rotation.matrix_identity
#print axioms DoubleExp.vorticity_equation
#print axioms DoubleExp.vorticity_law
#print axioms DoubleExp.Restart.normalized_controls
#print axioms DoubleExp.Restart.propagation_of_slab
#print axioms DoubleExp.Restart.terminal_of_slab

example : DoubleExp.VorticityLaw := DoubleExp.vorticity_law
example : DoubleExp.Restart.NormalizedControls := DoubleExp.Restart.normalized_controls
example : DoubleExp.FiniteSlab → DoubleExp.Restart.Propagation :=
  DoubleExp.Restart.propagation_of_slab
example : DoubleExp.RegularEpoch → DoubleExp.TargetBallLower → DoubleExp.FiniteSlab →
    DoubleExp.TerminalEnstrophy := DoubleExp.Restart.terminal_of_slab

/- Lemma 4.1: audit the proof itself and check its unmodified target type. -/
#print axioms DoubleExp.Conj.pointwise
#print axioms DoubleExp.Conj.Quadratic.hessian_constant
#print axioms DoubleExp.Conj.integral_time_derivative
#print axioms DoubleExp.Conj.pairing_dx
#print axioms DoubleExp.Conj.D_skew
#print axioms DoubleExp.Conj.A_symmetric
#print axioms DoubleExp.Conj.evolution
#print axioms DoubleExp.Conj.energy_eq
#print axioms DoubleExp.Conj.commutator_eq
#print axioms DoubleExp.Conj.corrected_potential
#print axioms DoubleExp.Conj.first_representation
#print axioms DoubleExp.Conj.second_representation
#print axioms DoubleExp.conjugation_identity

example : DoubleExp.ConjugationIdentity := DoubleExp.conjugation_identity

#print axioms DoubleExp.Conj.total_density
#print axioms DoubleExp.Conj.total_exchange
#print axioms DoubleExp.Conj.integrate_bulk
#print axioms DoubleExp.Conj.bulk_derivative
#print axioms DoubleExp.Conj.integrated_compact
#print axioms DoubleExp.Conj.Cut.eventually_one
#print axioms DoubleExp.Conj.Cut.derivative_bounds
#print axioms DoubleExp.Conj.Cut.trunc_test
#print axioms DoubleExp.Conj.Cut.heat_product
#print axioms DoubleExp.Conj.Cut.error_sq_bound
#print axioms DoubleExp.Conj.Cut.error_tendsto

#print axioms DoubleExp.Conj.Cut.density_stable
#print axioms DoubleExp.Conj.Cut.bulk_stable
#print axioms DoubleExp.Conj.Cut.density_bound
#print axioms DoubleExp.Conj.Cut.bulk_bound
#print axioms DoubleExp.Conj.Cut.density_limit
#print axioms DoubleExp.Conj.Cut.bulk_limit
#print axioms DoubleExp.Conj.Cut.integrated
#print axioms DoubleExp.Conj.Cut.phase_bounds_of_axial
#print axioms DoubleExp.Conj.Cut.local_envelope
#print axioms DoubleExp.Conj.Cut.axial_admissible
#print axioms DoubleExp.Conj.Cut.integrated_axial

section
open DoubleExp DoubleExp.Conj DoubleExp.Conj.Cut Set MeasureTheory
open scoped ENNReal

/- The unbounded-section estimate has no hidden global integrability premise. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b l r K L : ℝ} {M : ℝ≥0∞} {V : SpaceTime → E} {g : Scalar}
    {ψ : Space → ℝ} {k k' : ℝ → ℝ} (m : Mode) :
    a < b → Quadratic (Icc a b) g → Axial (Icc a b) g → TimeWeight (Icc a b) k k' →
    Localization (slab l r) ψ K → ContDiffOn ℝ (⊤ : ℕ∞) V (slab l r ×ˢ Icc a b) →
    (∀ z ∈ slab l r ×ˢ Icc a b, ‖backwardHeat (Icc a b) V z‖ ≤
      L * (‖V z‖ + Real.sqrt (gradSq V z))) → M ≠ ⊤ →
    (∀ s ∈ Icc a b, ∀ x ∈ Ioo l r, (∫⁻ ξ : Transverse,
      ENNReal.ofReal (energy V (DoubleExp.join x ξ, s))) ≤ M) →
    Integrated m a b g (localize ψ V) k k' := integrated_axial m
end

#print axioms DoubleExp.Gauss.normalization
#print axioms DoubleExp.Gauss.phase_quadratic
#print axioms DoubleExp.Gauss.phase_hessian
#print axioms DoubleExp.Gauss.phase_F
#print axioms DoubleExp.Gauss.heat_F
#print axioms DoubleExp.Gauss.time_weight
#print axioms DoubleExp.Gauss.bulk_eq
#print axioms DoubleExp.Gauss.absorb_local
#print axioms DoubleExp.Gauss.outer_cost
#print axioms DoubleExp.Gauss.uniform_cutoff
#print axioms DoubleExp.Gauss.phase_outer
#print axioms DoubleExp.Gauss.phase_final
#print axioms DoubleExp.Gauss.phase_window
#print axioms DoubleExp.Gauss.initial_trace_bound

#print axioms DoubleExp.Gauss.mass_bound
#print axioms DoubleExp.Gauss.admissible
#print axioms DoubleExp.Gauss.initial_trace
#print axioms DoubleExp.Gauss.initial_bound
#print axioms DoubleExp.Gauss.final_bound
#print axioms DoubleExp.Gauss.window_slice
#print axioms DoubleExp.Gauss.time_integral
#print axioms DoubleExp.Gauss.bulk_lintegral
#print axioms DoubleExp.Gauss.absorb_volume
#print axioms DoubleExp.decaying_gaussian

example : DoubleExp.DecayingGaussian := DoubleExp.decaying_gaussian

#print axioms DoubleExp.Parabolic.heat_local
#print axioms DoubleExp.Slab.gaussian_input
#print axioms DoubleExp.Slab.average_trivial
#print axioms DoubleExp.Slab.average_gaussian
#print axioms DoubleExp.Slab.trace_gaussian
#print axioms DoubleExp.Slab.average_estimate
#print axioms DoubleExp.Slab.interpolated
#print axioms DoubleExp.Slab.center_upper
#print axioms DoubleExp.Slab.kernel_swap
#print axioms DoubleExp.Slab.window_bound
#print axioms DoubleExp.Slab.cover_time
#print axioms DoubleExp.Slab.longitudinal_bound
#print axioms DoubleExp.Slab.select_slice

section
open DoubleExp DoubleExp.Slab Set MeasureTheory

example : ∃ C : ℝ, 0 < C ∧ ∀ {a B : ℝ} {n : ℕ} {v : SpaceTime → EuclideanSpace ℝ (Fin n)},
    10 ≤ a → 100 * a ≤ η * B → SlabInput a B v →
    (∫⁻ s in Icc 0 δ, ∫⁻ y in slab a (η * B),
      ENNReal.ofReal (Real.exp (2 * κ * y 0 ^ 2) * energy v (y, s))) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hc, h⟩ := longitudinal_bound
  exact ⟨C, hc, fun hl hr hv ↦ h ⟨hl, hr⟩ hv⟩
end

#print axioms DoubleExp.Slab.grow_remainder
#print axioms DoubleExp.Slab.bulk_eq
#print axioms DoubleExp.Slab.uniform_cutoff
#print axioms DoubleExp.Slab.Step.admissible
#print axioms DoubleExp.Slab.conjugate_gradients
#print axioms DoubleExp.Slab.Step.inner_bound
#print axioms DoubleExp.Slab.Step.outer_bound
#print axioms DoubleExp.Slab.Step.target_bound
#print axioms DoubleExp.Slab.Step.initial_bound
#print axioms DoubleExp.Slab.Step.final_bound
#print axioms DoubleExp.Slab.Step.integrate
#print axioms DoubleExp.finite_slab
#print axioms DoubleExp.Restart.propagation
#print axioms DoubleExp.Restart.terminal_of_lower

example : DoubleExp.FiniteSlab := DoubleExp.finite_slab
example : DoubleExp.Restart.Propagation := DoubleExp.Restart.propagation
example : DoubleExp.RegularEpoch → DoubleExp.TargetBallLower → DoubleExp.TerminalEnstrophy :=
  DoubleExp.Restart.terminal_of_lower

#print axioms DoubleExp.Lower.Frame.window
#print axioms DoubleExp.Lower.seed_inside
#print axioms DoubleExp.Lower.Frame.gaussian_input
#print axioms DoubleExp.Lower.Frame.seed_bulk
#print axioms DoubleExp.Lower.Frame.trace_upper
#print axioms DoubleExp.Lower.margins
#print axioms DoubleExp.Lower.absorb_errors
#print axioms DoubleExp.Lower.Frame.mass_lower
#print axioms DoubleExp.Lower.Frame.lower
#print axioms DoubleExp.target_ball_of_concentration
#print axioms DoubleExp.terminal_of_selection

example : DoubleExp.BackwardConcentration → DoubleExp.TargetBallLower :=
  DoubleExp.target_ball_of_concentration
example : DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch →
    DoubleExp.TerminalEnstrophy := DoubleExp.terminal_of_selection

#print axioms DoubleExp.Mass.shifted_clear
#print axioms DoubleExp.Mass.mu_derivative
#print axioms DoubleExp.Mass.mu_integral
#print axioms DoubleExp.Mass.remove_exponential
#print axioms DoubleExp.Mass.parts
#print axioms DoubleExp.Mass.curl_bound
#print axioms DoubleExp.Mass.raw_bound
#print axioms DoubleExp.Mass.cubic_bound
#print axioms DoubleExp.Mass.placement
#print axioms DoubleExp.Mass.translate_bound
#print axioms DoubleExp.slab_mass_of_terminal
#print axioms DoubleExp.slab_mass_of_selection

example : DoubleExp.StoppingPoint → DoubleExp.TerminalEnstrophy → DoubleExp.SlabMass :=
  DoubleExp.slab_mass_of_terminal
example : DoubleExp.StoppingPoint → DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch →
    DoubleExp.SlabMass := DoubleExp.slab_mass_of_selection

/- M2: independently spell out the conclusions at the three conditional interfaces. -/
section
open DoubleExp MeasureTheory Set Real

example (seed : BackwardConcentration) : ∀ c C : ℝ, 0 < c → 0 < C →
    ∃ B A₀ : ℝ, 0 < B ∧ 2 ≤ A₀ ∧ ∀ A u p (P : Stop) (I : Epoch),
      A₀ ≤ A → OneScale A u p → P.Valid A u → I.Valid P A c C u →
      ENNReal.ofReal (exp (-(B * A ^ 17 * (A ^ (D₀ + 150)) ^ 2))) ≤
        ∫⁻ t in Icc (I.hi - (I.hi - I.lo) / 2) I.hi,
          ∫⁻ x in Metric.ball (P.x + EuclideanSpace.single 0 (A ^ (D₀ + 150)))
            (A ^ (D₀ + 150) / 2), ENNReal.ofReal (‖curl u (x, t)‖ ^ 2) :=
  target_ball_of_concentration seed

example (seed : BackwardConcentration) (epoch : RegularEpoch) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A u p (P : Stop), A₀ ≤ A → OneScale A u p → P.Valid A u →
      1 < ∫⁻ z in Ioo 10 (A ^ F₀ / 2), ∫⁻ ξ : Transverse,
        ENNReal.ofReal (exp (A ^ F₀ / (2 * P.S) * z) * exp (-√(1 + ‖ξ‖ ^ 2)) *
          ‖curl u (P.x + join (4 + z) ξ, 0)‖ ^ 2) := by
  simpa only [TerminalEnstrophy, terminalMass, weightedSlice, slabWidth, transverseWeight,
    Stop.omega, neg_zero] using terminal_of_selection seed epoch

example (stop : StoppingPoint) (seed : BackwardConcentration) (epoch : RegularEpoch) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ (A : ℝ) (u : Velocity) (p : Pressure), A₀ ≤ A →
      ClassicalOn u p (Icc (-2) 0) → (∀ t ∈ Icc (-2 : ℝ) 0, sliceNorm u 3 t ≤ ENNReal.ofReal A) →
      2 ≤ ‖u (0, 0)‖ → ENNReal.ofReal (exp (-(A ^ (2 * F₀ + 7)))) ≤
        ∫⁻ x in {x : Space | 1 < x 0 ∧ x 0 < A ^ (F₀ + 5)}, ENNReal.ofReal (‖u (x, 0)‖ ^ 3) :=
  slab_mass_of_selection stop seed epoch
end

#print axioms DoubleExp.Count.cube_integral
#print axioms DoubleExp.Count.sum_lower
#print axioms DoubleExp.Count.scale_valid
#print axioms DoubleExp.Count.exact_count
#print axioms DoubleExp.Count.pointwise
#print axioms DoubleExp.Count.norm_bound
#print axioms DoubleExp.Count.uniform_coarse
#print axioms DoubleExp.Scale.clock_ae
#print axioms DoubleExp.Scale.cube_change
#print axioms DoubleExp.Scale.critical_norm
#print axioms DoubleExp.Scale.pull_jet
#print axioms DoubleExp.Scale.scaled_L2
#print axioms DoubleExp.Scale.solves
#print axioms DoubleExp.Scale.classical
#print axioms DoubleExp.Scale.critical
#print axioms DoubleExp.Scale.recover_layer
#print axioms DoubleExp.Scale.all_scales
#print axioms DoubleExp.regularity_of_mass
#print axioms DoubleExp.regularity_of_selection

example : DoubleExp.SlabMass → DoubleExp.Regularity := DoubleExp.regularity_of_mass
example : DoubleExp.StoppingPoint → DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch →
    DoubleExp.Regularity := DoubleExp.regularity_of_selection

section
open DoubleExp MeasureTheory Set Real

example (mass : SlabMass) : ∃ A₀ C : ℝ, 2 ≤ A₀ ∧ 2 ≤ C ∧
    ∀ (T A : ℝ) (u : Velocity) (p : Pressure), 0 < T → 2 ≤ A →
      ClassicalOn u p (Icc 0 T) → (∀ t ∈ Icc 0 T, sliceNorm u 3 t ≤ ENNReal.ofReal A) →
      ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤ ENNReal.ofReal (exp (exp (C * A ^ Q₀))) ∧
      (A₀ ≤ A → ENNReal.ofReal (√T) * sliceNorm u ⊤ T ≤
        ENNReal.ofReal (2 * √2 * exp ((P₀ : ℝ) * A ^ 3 * log A * exp (A ^ Q₀)))) :=
  regularity_of_mass mass
end

#print axioms DoubleExp.Growth.logScale_limit
#print axioms DoubleExp.Growth.failure
#print axioms DoubleExp.Growth.subcritical
#print axioms DoubleExp.Growth.level_power
#print axioms DoubleExp.Growth.precise_margin
#print axioms DoubleExp.Growth.shift_classical
#print axioms DoubleExp.Growth.tail_bound
#print axioms DoubleExp.Growth.integral_finite
#print axioms DoubleExp.Growth.extend_tail
#print axioms DoubleExp.Growth.smoothL2_overlap
#print axioms DoubleExp.Growth.solves_overlap
#print axioms DoubleExp.Growth.extend_from_shift
#print axioms DoubleExp.Growth.critical
#print axioms DoubleExp.blowup_of_regularity
#print axioms DoubleExp.blowup_of_selection

example : DoubleExp.Regularity → DoubleExp.Continuation → DoubleExp.Blowup :=
  DoubleExp.blowup_of_regularity
example : DoubleExp.StoppingPoint → DoubleExp.BackwardConcentration → DoubleExp.RegularEpoch →
    DoubleExp.Continuation → DoubleExp.Blowup := DoubleExp.blowup_of_selection

section
open DoubleExp MeasureTheory Set Real Filter
open scoped Topology ENNReal

example (reg : Regularity) (cont : Continuation) : ∀ T u p, 0 < T → ClassicalOn u p (Ico 0 T) →
    ¬ ExtendsPast u p T →
    let ratio := fun (γ t : ℝ) ↦ sliceNorm u 3 t /
      ENNReal.ofReal (log (log (exp (exp 1) + T / (T - t))) ^ γ)
    1 ≤ limsup (ratio (1 / (Q₀ : ℝ))) (𝓝[<] T) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 / (Q₀ : ℝ) → limsup (ratio γ) (𝓝[<] T) = ⊤ :=
  blowup_of_regularity reg cont
end

#print axioms DoubleExp.Stopping.choose_stop
#print axioms DoubleExp.Stopping.unit_disjoint
#print axioms DoubleExp.Stopping.packing
#print axioms DoubleExp.Stopping.stop_of_bounds
#print axioms DoubleExp.Stopping.unit_top
#print axioms DoubleExp.Stopping.unit_local
#print axioms DoubleExp.Stopping.unit_lower

section
open DoubleExp DoubleExp.Stopping

example {A ε D : ℝ} {u : Velocity} {p : Pressure} :
    4 ≤ A → 0 < D → 0 < ε → D / ε ≤ A → OneScale A u p → BadMass u p ε → TotalMass A D u p →
    ∃ P : Stop, P.Valid A u ∧ P.Placed A (D / ε) := stop_of_bounds
end

#print axioms DoubleExp.Stopping.mean_norm
#print axioms DoubleExp.Stopping.mean_contraction
#print axioms DoubleExp.Stopping.subtract_mean
#print axioms DoubleExp.Stopping.localSize_le
#print axioms DoubleExp.Stopping.cylinder_control
#print axioms DoubleExp.Stopping.small_top
#print axioms DoubleExp.Stopping.bad_mass
#print axioms DoubleExp.Stopping.density_slice
#print axioms DoubleExp.Stopping.total_mass
#print axioms DoubleExp.stopping_of_pressure

section
open DoubleExp MeasureTheory Set

example : LocalSmallness → PressureBound (3 / 2) → StoppingPoint := stopping_of_pressure

example (small : LocalSmallness) (press : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (u : Velocity)
    (p : Pressure), a < b → ClassicalOn u p (Icc a b) → ∀ᵐ t ∂volume.restrict (Icc a b),
    eLpNorm (fun x ↦ p (x, t)) (3 / 2) volume ≤ ENNReal.ofReal C * sliceNorm u 3 t ^ 2) :
    StoppingPoint := by
  apply stopping_of_pressure small
  simpa only [PressureBound, Stopping.twice_half] using press
end

#print axioms DoubleExp.Spatial.mixed_swap
#print axioms DoubleExp.Spatial.div_curl
#print axioms DoubleExp.Spatial.operator_le_array
#print axioms DoubleExp.Spatial.compact_sobolev
#print axioms DoubleExp.Spatial.sobolev
#print axioms DoubleExp.Spatial.jet_uniform
#print axioms DoubleExp.Spatial.value_uniform
#print axioms DoubleExp.Spatial.gradient_uniform
#print axioms DoubleExp.Spatial.six_mem
#print axioms DoubleExp.Spatial.local_sobolev
#print axioms DoubleExp.Spatial.div_product
#print axioms DoubleExp.Spatial.curl_product
#print axioms DoubleExp.Spatial.errors_sq
#print axioms DoubleExp.Spatial.ball_div_curl
#print axioms DoubleExp.Spatial.six_curl
#print axioms DoubleExp.Spatial.kinetic_three
#print axioms DoubleExp.Spatial.kinetic_six
#print axioms DoubleExp.Backward.Trial.six
#print axioms DoubleExp.Backward.initial_energy

section
open DoubleExp MeasureTheory Set Metric

example : ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {v : Velocity} {p : Pressure},
    2 ≤ B → ClassicalOn v p (Icc (-1) 0) → CriticalBound v (Icc (-1) 0) B →
    enstrophy v (ball 0 (B ^ 14)) (-1) ≤ ENNReal.ofReal (1 / B ^ 12) →
    (∫⁻ x in ball (0 : Space) (2 * B ^ 5), ENNReal.ofReal (‖v (x, -1)‖ ^ 2)) ≤
      ENNReal.ofReal (C / B ^ 2) := by
  obtain ⟨C, hc, h⟩ := Backward.initial_energy
  exact ⟨C, hc, fun hB hv hu hw ↦ h ⟨hB, hv, hu, hw⟩⟩
end

#print axioms DoubleExp.Scale.velocity_curl
#print axioms DoubleExp.Scale.velocity_curl_dx
#print axioms DoubleExp.Scale.size_eq
#print axioms DoubleExp.Scale.enstrophy_eq
#print axioms DoubleExp.Backward.failed_seed
#print axioms DoubleExp.Backward.ratio_small
#print axioms DoubleExp.Backward.test_contradiction
#print axioms DoubleExp.concentration_of_test

section
open DoubleExp MeasureTheory Set Metric

example : Backward.UnitTest → BackwardConcentration := concentration_of_test

example (test : ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧ ∀ {B : ℝ} {v : Velocity} {p : Pressure},
    B₀ ≤ B → ClassicalOn v p (Icc (-1) 0) → CriticalBound v (Icc (-1) 0) B →
    enstrophy v (ball 0 (B ^ 14)) (-1) ≤ ENNReal.ofReal (1 / B ^ 12) →
    scaledSize v 1 (0, 0) ≤ C / B) : BackwardConcentration := by
  obtain ⟨C, B₀, hc, hb, he⟩ := test
  exact concentration_of_test ⟨C, B₀, hc, hb, fun ha trial ↦
    he ha trial.solution trial.critical trial.small⟩
end

#print axioms DoubleExp.Energy.pointwise
#print axioms DoubleExp.Energy.lap_parts
#print axioms DoubleExp.Energy.advect_parts
#print axioms DoubleExp.Energy.derivative
#print axioms DoubleExp.Energy.integrated
#print axioms DoubleExp.Energy.static_balance
#print axioms DoubleExp.Energy.bounds
#print axioms DoubleExp.Energy.flux_integral
#print axioms DoubleExp.Energy.dissipation_lower
#print axioms DoubleExp.Stopping.density_bound
#print axioms DoubleExp.Backward.uniform_flux
#print axioms DoubleExp.Backward.energy_budget
#print axioms DoubleExp.Energy.interpolate
#print axioms DoubleExp.Backward.Trial.cubic_time
#print axioms DoubleExp.Backward.cubic_budget

section
open DoubleExp MeasureTheory Set Metric

example (press : PressureBound (3 / 2)) : ∃ M : ℝ, 0 < M ∧
    ∀ {B : ℝ} {u : Velocity} {p : Pressure}, Backward.Trial B u p →
      (∀ t ∈ Icc (-1 : ℝ) 0, (∫⁻ y in ball (0 : Space) (B ^ 5), ENNReal.ofReal (‖u (y, t)‖ ^ 2)) ≤
        ENNReal.ofReal (M / B ^ 2)) ∧
      (∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ y in ball (0 : Space) (B ^ 5), ENNReal.ofReal (gradSq u (y, t))) ≤
        ENNReal.ofReal (M / B ^ 2) := by
  obtain ⟨M, hm, h⟩ := Backward.energy_budget press
  exact ⟨M, hm, fun trial ↦ ⟨(h trial).stored, (h trial).dissipated⟩⟩

example (press : PressureBound (3 / 2)) : ∃ C : ℝ, 0 < C ∧
    ∀ {B : ℝ} {v : Velocity} {p : Pressure}, 2 ≤ B → ClassicalOn v p (Icc (-1) 0) →
      CriticalBound v (Icc (-1) 0) B →
      enstrophy v (ball 0 (B ^ 14)) (-1) ≤ ENNReal.ofReal (1 / B ^ 12) →
      (∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ x in ball (0 : Space) (B ^ 5 / 2),
        ENNReal.ofReal (‖v (x, t)‖ ^ 3)) ≤ ENNReal.ofReal (C / B ^ 3) := by
  obtain ⟨C, hc, h⟩ := Backward.cubic_budget press
  exact ⟨C, hc, fun hB hv hu hw ↦ h ⟨hB, hv, hu, hw⟩⟩
end

#print axioms DoubleExp.Elliptic.pointwise
#print axioms DoubleExp.Elliptic.poisson
#print axioms DoubleExp.Elliptic.harmonic_indicator
#print axioms DoubleExp.Elliptic.between
#print axioms DoubleExp.Elliptic.entry_bound
#print axioms DoubleExp.Elliptic.assemble_poisson
#print axioms DoubleExp.Elliptic.solver
#print axioms DoubleExp.Elliptic.linear_growth
#print axioms DoubleExp.Elliptic.harmonic_zero
#print axioms DoubleExp.Elliptic.poisson_unique
#print axioms DoubleExp.Elliptic.slice_bound
#print axioms DoubleExp.Elliptic.half_pressure
#print axioms DoubleExp.Elliptic.quarter_pressure
#print axioms DoubleExp.Elliptic.near_far
#print axioms DoubleExp.Elliptic.Coordinates.volume_round
#print axioms DoubleExp.Elliptic.Coordinates.direction
#print axioms DoubleExp.Elliptic.Coordinates.signed
#print axioms DoubleExp.Elliptic.Coordinates.harmonic
#print axioms DoubleExp.Backward.on_unit
#print axioms DoubleExp.Backward.unit_density
#print axioms DoubleExp.Backward.unit_mass
#print axioms DoubleExp.Backward.unit_test
#print axioms DoubleExp.stopping_of_elliptic
#print axioms DoubleExp.concentration_of_elliptic

section
open DoubleExp DoubleExp.Elliptic Set MeasureTheory

example {a b t : ℝ} {u : Velocity} {p : Pressure} (hab : a < b)
    (data : ClassicalOn u p (Icc a b)) (ht : t ∈ Icc a b)
    (ψ : Space → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hk : HasCompactSupport ψ) :
    (∫ x, p (x, t) * laplace ψ x) = -∑ i, ∑ j, ∫ x, u (x, t) i * u (x, t) j * mixed ψ i j x := by
  obtain ⟨hu, hp, he⟩ := data a b hab Subset.rfl
  exact poisson (Conj.interval_closed hab) hu.1 hp.1 he ht ψ hψ hk

example : Interior → ScalarEstimate (3 / 2) → PressureBound (3 / 2) := half_pressure
example : Interior → ScalarEstimate (9 / 4) → PressureBound (9 / 4) := quarter_pressure
example : LocalSmallness → PressureBound (3 / 2) → NearFar → Backward.UnitTest :=
  Backward.unit_test
end

#print axioms DoubleExp.GoodTime.velocity_estimate
#print axioms DoubleExp.GoodTime.pressure_estimate
#print axioms DoubleExp.GoodTime.density_estimate
#print axioms DoubleExp.GoodTime.budget
#print axioms DoubleExp.GoodTime.disjoint_windows
#print axioms DoubleExp.GoodTime.select_window

example : DoubleExp.PressureBound (9 / 4) → DoubleExp.GoodTime.SixBudget →
    DoubleExp.GoodTime.DensityBudget := DoubleExp.GoodTime.budget

#print axioms DoubleExp.Scale.size_mul
#print axioms DoubleExp.GoodTime.spatial_mass
#print axioms DoubleExp.GoodTime.cylinder_budget
#print axioms DoubleExp.GoodTime.simultaneous
#print axioms DoubleExp.GoodTime.closed_center
#print axioms DoubleExp.GoodTime.normalized
#print axioms DoubleExp.GoodTime.clock_fits
#print axioms DoubleExp.GoodTime.length_eq
#print axioms DoubleExp.GoodTime.placement
#print axioms DoubleExp.GoodTime.physical_bounds
#print axioms DoubleExp.GoodTime.inverse_point
#print axioms DoubleExp.GoodTime.recover_valid
#print axioms DoubleExp.GoodTime.of_normalized
#print axioms DoubleExp.epoch_of_six

section
open DoubleExp Set MeasureTheory

example (small : LocalSmallness) (pressure : PressureBound (9 / 4))
    (heat : ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {u : Velocity} {p : Pressure}, 2 ≤ A →
      ClassicalOn u p (Icc (-2) 0) → CriticalBound u (Icc (-2) 0) A →
      (∫⁻ t in Icc (-2 : ℝ) 0, sliceNorm u 6 t ^ 2) ≤ ENNReal.ofReal (C * A ^ 4)) :
    RegularEpoch := epoch_of_six small pressure heat
end

#print axioms DoubleExp.Heat.fullMass_eq
#print axioms DoubleExp.Heat.weight_prob
#print axioms DoubleExp.Heat.gaussian_prob
#print axioms DoubleExp.Heat.average_bound
#print axioms DoubleExp.Heat.contraction
#print axioms DoubleExp.Heat.scaled_sup
#print axioms DoubleExp.Heat.weighted_six
#print axioms DoubleExp.Heat.integrable_average
#print axioms DoubleExp.Heat.free_initial
#print axioms DoubleExp.Heat.free_three
#print axioms DoubleExp.Heat.free_six
#print axioms DoubleExp.Heat.derivative
#print axioms DoubleExp.Heat.approx_initial
#print axioms DoubleExp.Heat.approx_div
#print axioms DoubleExp.Heat.rim_bound
#print axioms DoubleExp.Heat.equation
#print axioms DoubleExp.Heat.defect_small
#print axioms DoubleExp.Heat.six_change
#print axioms DoubleExp.Heat.Data.comparison
#print axioms DoubleExp.Heat.Profile.rest_two
#print axioms DoubleExp.Heat.Profile.rest_three

section
open DoubleExp MeasureTheory Real Set

example {f : Space → Space} (hf : Continuous f) {A s : ℝ} (ha : 0 ≤ A)
    (h₃ : eLpNorm f 3 volume ≤ ENNReal.ofReal A) (hs : 0 < s) :
    eLpNorm (Heat.free f s) 3 volume ≤ ENNReal.ofReal A ∧
    eLpNorm (Heat.free f s) 6 volume ≤ ENNReal.ofReal (√Heat.ceiling * A * s ^ (-(1 / 4 : ℝ))) :=
  ⟨(Heat.free_three hf s).trans h₃, Heat.free_six hf ha h₃ hs⟩

example {A : ℝ} {u : Velocity} {p : Pressure} (ha : 2 ≤ A)
    (hu : ClassicalOn u p (Icc (-2) 0)) (hb : CriticalBound u (Icc (-2) 0) A) :
    ∃ M a e, Heat.Profile A M u p a e := Heat.Data.comparison ⟨ha, hu, hb⟩
end

#print axioms DoubleExp.Energy.transported_speed
#print axioms DoubleExp.Energy.transport_parts
#print axioms DoubleExp.Heat.Profile.rest_div
#print axioms DoubleExp.Heat.Profile.momentum
#print axioms DoubleExp.Heat.Profile.pointwise
#print axioms DoubleExp.Heat.Profile.energy_derivative
#print axioms DoubleExp.Heat.bulk_point
#print axioms DoubleExp.Heat.Profile.error_estimate
#print axioms DoubleExp.Heat.Profile.bulk_estimate
#print axioms DoubleExp.Heat.Profile.wall_bound
#print axioms DoubleExp.Heat.Profile.local_estimate
#print axioms DoubleExp.Heat.Profile.dissipation
#print axioms DoubleExp.Heat.Profile.time_integral
#print axioms DoubleExp.six_budget
#print axioms DoubleExp.epoch_of_pressure

section
open DoubleExp Set MeasureTheory

example : GoodTime.SixBudget := six_budget

example : ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {u : Velocity} {p : Pressure}, 2 ≤ A →
    ClassicalOn u p (Icc (-2) 0) → CriticalBound u (Icc (-2) 0) A →
      (∫⁻ t in Icc (-2 : ℝ) 0, sliceNorm u 6 t ^ 2) ≤ ENNReal.ofReal (C * A ^ 4) := six_budget

example : LocalSmallness → PressureBound (9 / 4) → RegularEpoch := epoch_of_pressure
end

#print axioms DoubleExp.Smallness.test_continuous
#print axioms DoubleExp.Smallness.top
#print axioms DoubleExp.Smallness.of_open
#print axioms DoubleExp.Smallness.open_iff

example : DoubleExp.Smallness.OpenEstimate ↔ DoubleExp.LocalSmallness :=
  DoubleExp.Smallness.open_iff

#print axioms DoubleExp.Smallness.volume_Q
#print axioms DoubleExp.Smallness.mean_eq
#print axioms DoubleExp.Smallness.velocity_eq
#print axioms DoubleExp.Smallness.oscillation_eq
#print axioms DoubleExp.Smallness.localSize_eq
#print axioms DoubleExp.Smallness.unit_solution
#print axioms DoubleExp.Smallness.local_size_mul
#print axioms DoubleExp.Smallness.gauge_cancel
#print axioms DoubleExp.Smallness.gauge_bound
#print axioms DoubleExp.Smallness.nested
#print axioms DoubleExp.Smallness.restrict_solution
#print axioms DoubleExp.Smallness.extension
#print axioms DoubleExp.Smallness.model
#print axioms DoubleExp.Smallness.shiftCost_eq
#print axioms DoubleExp.Smallness.half_estimate
#print axioms DoubleExp.Smallness.of_center
#print axioms DoubleExp.Smallness.center_iff

section
open DoubleExp Set MeasureTheory Scale

example (u : Velocity) (p : Pressure) (y : Space) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    localSize (velocity y b r u) (pressure y b r p) 0 0 1 = localSize u p y b r :=
  Smallness.unit_size u p y b hr

example : (∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {u : Velocity} {p : Pressure},
    (ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) p ∧ LocalSolution u p 0 0 1) →
    localSize u p 0 0 1 ≤ ENNReal.ofReal ε →
    ENNReal.ofReal (‖u 0‖ + (gradNorm u 0 + ‖curl u 0‖) + gradNorm (curl u) 0) ≤
      ENNReal.ofReal C * localSize u p 0 0 1) ↔ LocalSmallness := by
  rw [← Smallness.center_iff, Smallness.CenterEstimate]
  have hc (u : Velocity) (p : Pressure) : Smallness.Core u p ↔
      ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) p ∧ LocalSolution u p 0 0 1 :=
    ⟨fun h ↦ ⟨h.velocity, h.pressure, h.solves⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [hc, scaledSize, one_pow, one_mul]
end

#print axioms DoubleExp.Smallness.Core.normalize
#print axioms DoubleExp.Smallness.Core.oscillation
#print axioms DoubleExp.Smallness.Core.momentum
#print axioms DoubleExp.Smallness.Core.integrated
#print axioms DoubleExp.Smallness.test_bound
#print axioms DoubleExp.Smallness.Controlled.work_bound
#print axioms DoubleExp.Smallness.Controlled.energy
#print axioms DoubleExp.Smallness.energy_budget
#print axioms DoubleExp.Smallness.Core.six_time
#print axioms DoubleExp.Smallness.moment_le
#print axioms DoubleExp.Smallness.local_interpolation

section
open DoubleExp MeasureTheory

example : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) p → LocalSolution u p 0 0 1 →
    0 ≤ E → E ≤ 1 → localSize u p 0 0 1 ≤ ENNReal.ofReal E →
    eLpNorm u (10 / 3) (volume.restrict (cylinder 0 0 (7 / 8))) ≤ ENNReal.ofReal (C * E) := by
  obtain ⟨C, hc, h⟩ := Smallness.local_interpolation
  exact ⟨C, hc, fun hu hp hs ↦ h ⟨hu, hp, hs⟩⟩
end

#print axioms DoubleExp.Smallness.Core.pressure_equation
#print axioms DoubleExp.Smallness.Core.poisson
#print axioms DoubleExp.Smallness.harmonic_difference
#print axioms DoubleExp.Smallness.slice_split
#print axioms DoubleExp.Smallness.Radial.probability
#print axioms DoubleExp.Smallness.Radial.primitive
#print axioms DoubleExp.Smallness.Radial.change_eq
#print axioms DoubleExp.Smallness.Radial.density_deriv
#print axioms DoubleExp.Smallness.Radial.kernel_mass
#print axioms DoubleExp.Smallness.Radial.mean_value
#print axioms DoubleExp.Smallness.Radial.small_remainder
#print axioms DoubleExp.Smallness.regular_smooth
#print axioms DoubleExp.Smallness.quadratic_smooth
#print axioms DoubleExp.Smallness.quadratic_slices
#print axioms DoubleExp.Smallness.quadratic_pressure

section
open DoubleExp Smallness Elliptic

example : ScalarEstimate (3 / 2) → SliceSplit := slice_split
example : Young → SliceSplit → QuadraticPressure := quadratic_pressure
end

#print axioms DoubleExp.Smallness.kernel_bound
#print axioms DoubleExp.Smallness.KernelBound.gradient
#print axioms DoubleExp.Smallness.KernelBound.partial
#print axioms DoubleExp.Smallness.magnitude_time
#print axioms DoubleExp.Smallness.lift_norm
#print axioms DoubleExp.Smallness.KernelBound.variation_norm
#print axioms DoubleExp.Smallness.KernelBound.envelope
#print axioms DoubleExp.Smallness.Core.rescale
#print axioms DoubleExp.Smallness.pressure_shift
#print axioms DoubleExp.Smallness.unit_pressure_decay
#print axioms DoubleExp.Smallness.pressure_decay
#print axioms DoubleExp.Smallness.split_bound
#print axioms DoubleExp.Smallness.ratios
#print axioms DoubleExp.Smallness.Ratios.step
#print axioms DoubleExp.Smallness.Ratios.iterate
#print axioms DoubleExp.Smallness.Ratios.doubled
#print axioms DoubleExp.Smallness.scale_decay

section
open DoubleExp Smallness
example : QuadraticPressure → SplitBound := split_bound
example : QuadraticPressure → PressureDecay := pressure_decay
example : VelocityDecay → PressureDecay → ScaleDecay := scale_decay
end

#print axioms DoubleExp.Smallness.three_interpolation
#print axioms DoubleExp.Smallness.volume_concentric
#print axioms DoubleExp.Smallness.bounded_on_Q
#print axioms DoubleExp.Smallness.controlled_ten_thirds
#print axioms DoubleExp.Smallness.geometric_interpolation
#print axioms DoubleExp.Smallness.velocity_decay_from_pieces

example : DoubleExp.Smallness.VelocityPieces → DoubleExp.Smallness.VelocityDecay :=
  DoubleExp.Smallness.velocity_decay_from_pieces
