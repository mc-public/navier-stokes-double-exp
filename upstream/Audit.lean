import PoolProbe
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

#print axioms CKN.carlemanConj_exp_mul
#print axioms ESS.bu_short_fourth_power_le_exp_sq
#print axioms DoubleExp.Pool.norm_eq
#print axioms DoubleExp.Pool.volume_eq
#print axioms DoubleExp.Pool.upper_endpoint

#print axioms CKN.Foundation.Heat.weak_harmonic_interior_sup
#print axioms CKN.Foundation.Euclidean.riesz_second_all_exponents
#print axioms CKN.Leray.rieszPressureOperator_laplacian_pairing
#print axioms CKN.Leray.rieszPressureOperator_ae_eq_of_memLp_common
#print axioms CKN.Leray.rieszPressureOperator_norm_le
#print axioms DoubleExp.Pool.round_eq
#print axioms DoubleExp.Pool.interior
#print axioms DoubleExp.Pool.output_two
#print axioms DoubleExp.Pool.output_bound
#print axioms DoubleExp.Pool.scalar_estimate
#print axioms DoubleExp.Pool.actual_pressure
#print axioms DoubleExp.Pool.actual_half
#print axioms DoubleExp.Pool.actual_quarter
#print axioms DoubleExp.Pool.pressure_half
#print axioms DoubleExp.Pool.pressure_quarter
#print axioms DoubleExp.Pool.pressure_local
#print axioms DoubleExp.Pool.density_budget
#print axioms DoubleExp.Pool.unit_test
#print axioms DoubleExp.Pool.stopping
#print axioms DoubleExp.Pool.concentration
#print axioms DoubleExp.Pool.slab_mass
#print axioms DoubleExp.Pool.regularity
#print axioms DoubleExp.Pool.blowup
#print axioms DoubleExp.Pool.epoch_of_heat
#print axioms DoubleExp.Pool.regularity_of_heat
#print axioms DoubleExp.Pool.blowup_of_heat

open DoubleExp MeasureTheory Set

example : Elliptic.Interior := Pool.interior
example (q : ℝ) (hq : 1 < q) : Elliptic.ScalarEstimate (ENNReal.ofReal q) :=
  Pool.scalar_estimate q hq
example : PressureBound (3 / 2) := Pool.pressure_half
example : PressureBound (9 / 4) := Pool.pressure_quarter
example : Elliptic.NearFar := Pool.pressure_local

example : ∃ C : ℝ, 0 < C ∧ ∀ {a b t : ℝ} {u : Velocity} {p : Pressure},
    a < b → ClassicalOn u p (Icc a b) → t ∈ Icc a b →
    eLpNorm (fun x ↦ p (x, t)) (3 / 2) volume ≤ ENNReal.ofReal C * sliceNorm u 3 t ^ 2 ∧
      sliceNorm u 3 t < ⊤ := by
  simpa only [Elliptic.SliceBound, Stopping.twice_half] using Pool.actual_half

example : ∃ C : ℝ, 0 < C ∧ ∀ {a b t : ℝ} {u : Velocity} {p : Pressure},
    a < b → ClassicalOn u p (Icc a b) → t ∈ Icc a b →
    eLpNorm (fun x ↦ p (x, t)) (9 / 4) volume ≤ ENNReal.ofReal C * sliceNorm u (9 / 2) t ^ 2 ∧
      sliceNorm u (9 / 2) t < ⊤ := by
  have he : (2 : ENNReal) * (9 / 4) = 9 / 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  simpa only [Elliptic.SliceBound, he] using Pool.actual_quarter

example : GoodTime.SixBudget → GoodTime.DensityBudget := Pool.density_budget
example : LocalSmallness → Backward.UnitTest := Pool.unit_test
example : LocalSmallness → StoppingPoint := Pool.stopping
example : LocalSmallness → BackwardConcentration := Pool.concentration
example : LocalSmallness → RegularEpoch → SlabMass := Pool.slab_mass
example : LocalSmallness → RegularEpoch → Regularity := Pool.regularity
example : LocalSmallness → RegularEpoch → Continuation → Blowup := Pool.blowup
example : LocalSmallness → GoodTime.SixBudget → RegularEpoch := Pool.epoch_of_heat
example : LocalSmallness → GoodTime.SixBudget → Regularity := Pool.regularity_of_heat
example : LocalSmallness → GoodTime.SixBudget → Continuation → Blowup := Pool.blowup_of_heat

example (small : LocalSmallness)
    (heat : ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {u : Velocity} {p : Pressure}, 2 ≤ A →
      ClassicalOn u p (Icc (-2) 0) → CriticalBound u (Icc (-2) 0) A →
      (∫⁻ t in Icc (-2 : ℝ) 0, sliceNorm u 6 t ^ 2) ≤ ENNReal.ofReal (C * A ^ 4))
    (cont : Continuation) : Blowup := Pool.blowup_of_heat small heat cont

#print axioms DoubleExp.six_budget
#print axioms DoubleExp.Pool.density
#print axioms DoubleExp.Pool.epoch
#print axioms DoubleExp.Pool.target_of_local
#print axioms DoubleExp.Pool.terminal_of_local
#print axioms DoubleExp.Pool.mass_of_local
#print axioms DoubleExp.Pool.regularity_of_local
#print axioms DoubleExp.Pool.blowup_of_local

example : GoodTime.DensityBudget := Pool.density
example : LocalSmallness → RegularEpoch := Pool.epoch
example : LocalSmallness → TargetBallLower := Pool.target_of_local
example : LocalSmallness → TerminalEnstrophy := Pool.terminal_of_local
example : LocalSmallness → SlabMass := Pool.mass_of_local
example : LocalSmallness → Regularity := Pool.regularity_of_local
example : LocalSmallness → Continuation → Blowup := Pool.blowup_of_local

#print axioms CKN.Foundation.Heat.weak_harmonic_interior_displays
#print axioms CKN.Foundation.Heat.weakly_harmonic_interior_representative_ae
#print axioms CKN.young_convolution_nonneg_integral_one_of_aemeasurable
#print axioms MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
#print axioms DoubleExp.Pool.spacetime_haar
#print axioms DoubleExp.Pool.young_on
#print axioms DoubleExp.Pool.young
#print axioms DoubleExp.Pool.first_convolution
#print axioms DoubleExp.Pool.vorticity_exponents
#print axioms DoubleExp.Pool.local_pressure_slices
#print axioms DoubleExp.Pool.pressure_contraction
#print axioms DoubleExp.Pool.local_quadratic

open DoubleExp.Smallness Metric
open scoped ENNReal

example : YoungOn Space ∧ YoungOn SpaceTime := Pool.young
example : Gain 2 3 ∧ Gain 3 6 ∧ Gain 6 ⊤ := Pool.vorticity_exponents
example : SliceSplit := Pool.local_pressure_slices
example : QuadraticPressure := Pool.local_quadratic

example {f g : ScalarField} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun z ↦ ∫ w, f w * g (z - w)) ⊤ volume ≤
      eLpNorm f (6 / 5) volume * eLpNorm g 6 volume := Pool.vorticity_exponents.2.2 hf hg

example : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure},
    ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) p → LocalSolution u p 0 0 1 →
    eLpNorm (p - regularPart p) (3 / 2)
      (volume.restrict (ball (0 : Space) (3 / 4) ×ˢ Ioo (-1 : ℝ) 0)) ≤
      ENNReal.ofReal C * eLpNorm u 3 (volume.restrict (cylinder 0 0 1)) ^ 2 := by
  obtain ⟨C, hc, h⟩ := Pool.local_quadratic
  refine ⟨C, hc, ?_⟩
  intro u p hu hp hs
  simpa only [interiorDomain, unit_times, Radial.region, B, quadraticPart, Q] using
    h (u := u) (p := p) ⟨hu, hp, hs⟩

#print axioms DoubleExp.Pool.local_pressure
#print axioms DoubleExp.Pool.oscillation_decay
#print axioms DoubleExp.Pool.iterate_of_velocity

example : SplitBound := Pool.local_pressure
example : PressureDecay := Pool.oscillation_decay
example : VelocityDecay → ScaleDecay := Pool.iterate_of_velocity

example : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure},
    ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) p → LocalSolution u p 0 0 1 →
    ∀ {r θ : ℝ}, 0 < r → r ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
    pressureOscillation p 0 0 (θ * r) ≤
      ENNReal.ofReal (C * θ ^ (-(4 / 3 : ℝ))) * localVelocity u 0 0 r ^ 2 +
      ENNReal.ofReal (C * θ ^ (5 / 3 : ℝ)) * pressureOscillation p 0 0 r := by
  obtain ⟨C, hc, h⟩ := Pool.oscillation_decay
  exact ⟨C, hc, fun hu hp he ↦ h ⟨hu, hp, he⟩⟩

example (vel : ∃ L : ℝ, 0 < L ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Controlled E u p → ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 → localVelocity u 0 0 r ≤
      ENNReal.ofReal (L * (r * E + r ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ)))) :
    ∃ θ ε M : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ M ∧
      ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
        localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ n : ℕ,
          localSize u p 0 0 (θ ^ n) ≤ ENNReal.ofReal (E * (θ ^ n) ^ (3 / 4 : ℝ)) ∧
          pressureOscillation p 0 0 (θ ^ n) ≤
            ENNReal.ofReal (M * E * (θ ^ n) ^ (3 / 2 : ℝ)) := by
  obtain ⟨θ, ε, M, h⟩ := Pool.iterate_of_velocity vel
  exact ⟨θ, ε, M, h.pos, h.small, h.threshold, h.unit, h.large, h.bound⟩

#print axioms TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
#print axioms TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le
#print axioms TauCeti.exists_norm_fderiv_heatDuhamelPotential_le
#print axioms DoubleExp.Pool.HeatKernel.laplace_eq
#print axioms DoubleExp.Pool.HeatKernel.formula
#print axioms DoubleExp.Pool.HeatKernel.mass
#print axioms DoubleExp.Pool.HeatKernel.equation
#print axioms DoubleExp.Pool.HeatKernel.gaussian
#print axioms DoubleExp.Pool.HeatKernel.derivative_integral
#print axioms DoubleExp.Pool.HeatKernel.orbit_derivative
#print axioms DoubleExp.Pool.HeatKernel.duhamel_gradient

example : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x : Space,
    ‖iteratedFDeriv ℝ 2 (Pool.HeatKernel.kernel t) x‖ ≤
      C * t ^ (-(5 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
  obtain ⟨C, hc, h⟩ := Pool.HeatKernel.gaussian 2
  refine ⟨C, hc, fun t ht x ↦ ?_⟩
  have he := h t ht x
  rw [Nat.cast_ofNat, show (3 : ℝ) + 2 = 5 by norm_num, neg_div] at he
  exact he

example {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {t : ℝ} (ht : 0 < t)
    (x : Space) : HasDerivAt (fun s ↦ Pool.HeatKernel.orbit f s x)
      (Pool.HeatKernel.orbit (Elliptic.laplace f) t x) t :=
  Pool.HeatKernel.orbit_derivative hf hc ht x

#print axioms TauCeti.tendsto_heatKernel_convolution
#print axioms DoubleExp.Pool.HeatKernel.transfer
#print axioms DoubleExp.Pool.HeatKernel.transfer_laplace
#print axioms DoubleExp.Pool.HeatKernel.moving_derivative
#print axioms DoubleExp.Pool.HeatKernel.moving_trace
#print axioms DoubleExp.Pool.HeatKernel.moving_integrable
#print axioms DoubleExp.Pool.HeatKernel.representation
#print axioms DoubleExp.Pool.HeatKernel.flux_intervalIntegrable
#print axioms DoubleExp.Pool.HeatKernel.flux_representation
#print axioms DoubleExp.Pool.HeatKernel.cutoff_equation
#print axioms DoubleExp.Pool.HeatKernel.cutoff_representation
#print axioms DoubleExp.Pool.HeatKernel.first_representation

open DoubleExp.Pool.HeatKernel in
example {u : Velocity} {p : Pressure} (h : Core u p) (i : Fin 3) :
    u (0, 0) i = (∑ j, ∫ s in (-1 : ℝ)..0, fluxOrbit (fluxSource velocityCut u p i j) j 0 0 s) +
      ∫ s in (-1 : ℝ)..0, moving (errorSource velocityCut u p i) 0 0 s := by
  apply first_representation h
  · exact mem_closedBall_self (by norm_num)
  · exact ⟨by norm_num, le_rfl⟩

#print axioms DoubleExp.Pool.HeatKernel.lag_integrable
#print axioms DoubleExp.Pool.HeatKernel.causal_integrable
#print axioms DoubleExp.Pool.HeatKernel.causal_derivative_integrable
#print axioms DoubleExp.Pool.HeatKernel.lag_convolution
#print axioms DoubleExp.Pool.HeatKernel.flux_convolution
#print axioms DoubleExp.Pool.HeatKernel.flux_young
#print axioms DoubleExp.Pool.HeatKernel.gaussian_off_diagonal
#print axioms DoubleExp.Pool.HeatKernel.dKernel_off_diagonal
#print axioms DoubleExp.Pool.HeatKernel.velocity_error_separation
#print axioms DoubleExp.Pool.HeatKernel.principal_flux_bound
#print axioms DoubleExp.Pool.HeatKernel.principal_quadratic
#print axioms DoubleExp.Pool.HeatKernel.first_pieces
#print axioms DoubleExp.Pool.HeatKernel.source_envelope
#print axioms DoubleExp.Pool.HeatKernel.regular_potential_linear

open DoubleExp.Pool.HeatKernel in
example : ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Core u p → 0 ≤ E → E ≤ 1 → localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ i,
    eLpNorm (principal u (atUnit p) i) (3 / 2) volume ≤ ENNReal.ofReal (C * E ^ 2) := by
  obtain ⟨C, hc, h⟩ := principal_quadratic
  exact ⟨C, hc, fun hu he h₁ hy ↦ h (hu.control he h₁ hy)⟩

#print axioms DoubleExp.Pool.HeatKernel.remote_convolution
#print axioms DoubleExp.Pool.HeatKernel.remote_rims
#print axioms DoubleExp.Pool.HeatKernel.cutSize_bound
#print axioms DoubleExp.Pool.HeatKernel.rim_pointwise
#print axioms DoubleExp.Pool.HeatKernel.stressSize_lone
#print axioms DoubleExp.Pool.HeatKernel.rim_lone
#print axioms DoubleExp.Pool.HeatKernel.first_remainder
#print axioms DoubleExp.Pool.HeatKernel.principalVector_measurable
#print axioms DoubleExp.Pool.HeatKernel.heat_velocity_pieces
#print axioms DoubleExp.Pool.HeatKernel.velocity_decay
#print axioms DoubleExp.Pool.HeatKernel.heat_scale_decay

example : ∃ L : ℝ, 0 < L ∧ ∀ {u : Velocity} {p : Pressure} {E : ℝ},
    Core u p → 0 ≤ E → E ≤ 1 → localSize u p 0 0 1 ≤ ENNReal.ofReal E →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 → localVelocity u 0 0 r ≤
      ENNReal.ofReal (L * (r * E + r ^ (-(2 / 3 : ℝ)) * E ^ (12 / 11 : ℝ))) := by
  obtain ⟨L, hl, h⟩ := Pool.HeatKernel.velocity_decay
  exact ⟨L, hl, fun hu he h₁ hy ↦ h (hu.control he h₁ hy)⟩

example : ∃ θ ε M : ℝ, 0 < θ ∧ θ < 1 / 4 ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ M ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ n : ℕ,
        localSize u p 0 0 (θ ^ n) ≤ ENNReal.ofReal (E * (θ ^ n) ^ (3 / 4 : ℝ)) ∧
        pressureOscillation p 0 0 (θ ^ n) ≤ ENNReal.ofReal (M * E * (θ ^ n) ^ (3 / 2 : ℝ)) := by
  obtain ⟨θ, ε, M, h⟩ := Pool.HeatKernel.heat_scale_decay
  exact ⟨θ, ε, M, h.pos, h.small, h.threshold, h.unit, h.large, h.bound⟩

#print axioms DoubleExp.Pool.HeatKernel.full_equation
#print axioms DoubleExp.Pool.HeatKernel.full_representation
#print axioms DoubleExp.Pool.HeatKernel.odd_shell_integral
#print axioms DoubleExp.Pool.HeatKernel.shell_kernel
#print axioms DoubleExp.Pool.HeatKernel.shell_budget
#print axioms DoubleExp.Pool.HeatKernel.center_convolution
#print axioms DoubleExp.Pool.HeatKernel.shell_recenter
#print axioms DoubleExp.Pool.HeatKernel.shell_decay
#print axioms DoubleExp.Pool.HeatKernel.shells_cover
#print axioms DoubleExp.Pool.HeatKernel.center_principal
#print axioms DoubleExp.Pool.HeatKernel.extraRim_linear
#print axioms DoubleExp.Pool.HeatKernel.center_rims
#print axioms DoubleExp.Pool.HeatKernel.center_speed
#print axioms DoubleExp.Pool.HeatKernel.half_speed
#print axioms DoubleExp.Pool.HeatKernel.local_speed

example : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ), 0 < r → LocalSolution u p y b r →
      localSize u p y b r ≤ ENNReal.ofReal ε → ∀ z ∈ cylinder y b (r / 2),
        ENNReal.ofReal (r * ‖u z‖) ≤ ENNReal.ofReal C * localSize u p y b r :=
  Pool.HeatKernel.local_speed

#print axioms DoubleExp.Pool.HeatKernel.lag_six
#print axioms DoubleExp.Pool.HeatKernel.kernel_six
#print axioms DoubleExp.Pool.HeatKernel.gradient_six
#print axioms DoubleExp.Pool.HeatKernel.local_momentum_dx
#print axioms DoubleExp.Pool.HeatKernel.omega_transport
#print axioms DoubleExp.Pool.HeatKernel.omega_solenoidal
#print axioms DoubleExp.Pool.HeatKernel.omega_divergence
#print axioms DoubleExp.Pool.HeatKernel.nested_cut
#print axioms DoubleExp.Pool.HeatKernel.cut_divergence
#print axioms DoubleExp.Pool.HeatKernel.omega_representation
#print axioms DoubleExp.Pool.HeatKernel.omega_source_norm
#print axioms DoubleExp.Pool.HeatKernel.omega_potential_norm
#print axioms DoubleExp.Pool.HeatKernel.omega_gain
#print axioms DoubleExp.Pool.HeatKernel.omega_sq
#print axioms DoubleExp.Pool.HeatKernel.omega_initial
#print axioms DoubleExp.Pool.HeatKernel.omega_iteration
#print axioms DoubleExp.Pool.HeatKernel.omega_endpoint
#print axioms DoubleExp.Pool.HeatKernel.omega_linear

open DoubleExp.Pool.HeatKernel in
example : MemLp (lag kernel) (6 / 5) volume ∧
    ∀ i, MemLp (lag (dKernel i)) (6 / 5) volume := ⟨kernel_six, gradient_six⟩

example : ∃ ε D : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < D ∧
    ∀ {u : Velocity} {p : Pressure} {E : ℝ}, Core u p → 0 ≤ E → E ≤ ε →
      localSize u p 0 0 1 ≤ ENNReal.ofReal E → ∀ z ∈ cylinder 0 0 (3 / 8),
        ‖u z‖ + ‖curl u z‖ ≤ D * E := Pool.HeatKernel.omega_linear

#print axioms DoubleExp.Pool.HeatKernel.zero_gradient
#print axioms DoubleExp.Pool.HeatKernel.short_gradient
#print axioms DoubleExp.Pool.HeatKernel.short_interior
#print axioms DoubleExp.Pool.HeatKernel.short_scale
#print axioms DoubleExp.Pool.HeatKernel.curl_curl
#print axioms DoubleExp.Pool.HeatKernel.freeze_velocity
#print axioms DoubleExp.Pool.HeatKernel.joint_local
#print axioms DoubleExp.Pool.HeatKernel.joint_step
#print axioms DoubleExp.Pool.HeatKernel.margin_improve
#print axioms DoubleExp.Pool.HeatKernel.joint_absorb
#print axioms DoubleExp.Pool.HeatKernel.four_terms
#print axioms DoubleExp.Pool.center_estimate
#print axioms DoubleExp.Pool.local_smallness
#print axioms DoubleExp.Proved.stopping
#print axioms DoubleExp.Proved.concentration
#print axioms DoubleExp.Proved.epoch
#print axioms DoubleExp.Proved.target
#print axioms DoubleExp.Proved.terminal
#print axioms DoubleExp.Proved.mass
#print axioms DoubleExp.Proved.regularity
#print axioms DoubleExp.Proved.blowup_of_continuation

example : LocalSmallness := Pool.local_smallness
example : StoppingPoint := Proved.stopping
example : BackwardConcentration := Proved.concentration
example : RegularEpoch := Proved.epoch
example : TargetBallLower := Proved.target
example : TerminalEnstrophy := Proved.terminal
example : SlabMass := Proved.mass
example : Regularity := Proved.regularity
example : Continuation → Blowup := Proved.blowup_of_continuation

-- The open conclusion needs no top-face hypothesis. Both use the outer r.
example : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Velocity) (p : Pressure) (y : Space) (b r : ℝ), 0 < r →
      LocalSolution u p y b r → localSize u p y b r ≤ ENNReal.ofReal ε →
      let estimate := fun z ↦ ENNReal.ofReal (r * ‖u z‖ +
        r ^ 2 * (gradNorm u z + ‖curl u z‖) + r ^ 3 * gradNorm (curl u) z) ≤
          ENNReal.ofReal C * localSize u p y b r
      (∀ z ∈ Metric.ball y (r / 4) ×ˢ Ioo (b - (r / 4) ^ 2) b, estimate z) ∧
      (SmoothToTop u p y b r → ∀ x ∈ Metric.ball y (r / 4), estimate (x, b)) :=
  Pool.local_smallness

-- The bound is uniform in the solution. Check the two exponentials, the
-- parameter order and the unit coefficient in the sharper inner exponent.
example : ∃ A₀ C : ℝ, 2 ≤ A₀ ∧ 2 ≤ C ∧
    ∀ (T A : ℝ) (u : Velocity) (p : Pressure), 0 < T → 2 ≤ A →
      ClassicalOn u p (Icc 0 T) →
      (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ u (x, t)) 3 volume ≤ ENNReal.ofReal A) →
      let value := ENNReal.ofReal (Real.sqrt T) * eLpNorm (fun x ↦ u (x, T)) ⊤ volume
      value ≤ ENNReal.ofReal (Real.exp (Real.exp (C * A ^ Q₀))) ∧
        (A₀ ≤ A → value ≤ ENNReal.ofReal (2 * Real.sqrt 2 *
          Real.exp ((P₀ : ℝ) * A ^ 3 * Real.log A * Real.exp (A ^ Q₀)))) :=
  Proved.regularity
