import Routing
open Cue.Routing
-- The final three types are inhabited by the audited theorems below.
#check TerminalTheorem
#check RoutingTheorem
#check AllocationTheorem
#print axioms Cue.terminal_set_certificate
#print axioms Cue.terminal_relative_bound
#print axioms Cue.terminal_relative_limit
#print axioms Cue.mismatch_mass
#print axioms Cue.flip_energy
#print axioms Cue.shell_trap
#print axioms Cue.sign_cover
#print axioms Cue.relative_sandwich
#print axioms Cue.stable_error_sum
#print axioms Cue.intersection_transfer
#print axioms disorder_probability
#print axioms finite_ground_exists
#print axioms fair_termination
#print axioms stable_iff_local
#print axioms physical_stability
#print axioms field_split
#print axioms rawNoise_centered
#print axioms rawNoise_covariance
#print axioms bit_product_mean
#print axioms row_pair_char
#print axioms clamped_projection_limit
#print axioms grid_card
#print axioms grid_covers
#print axioms sign_square_mgf
#print axioms mills_ratio
#print axioms normal_overshoot
#print axioms gaussian_pair_retention
#print axioms correlation_scale_finite
#print axioms correlation_scale_infinite
#print axioms kernel_zero
#print axioms kernel_strictConvex
#print axioms allocation_comparison
#print axioms endpoints_of_reference
#print axioms bank_tail
#print axioms global_spectral
#print axioms restricted_spectral
#print axioms response_energy
#print axioms restricted_response
#print axioms reference_residual
#print axioms finite_site_cover
#print axioms energy_defects
#print axioms stable_defect_sum
#print axioms conditional_char_error
#print axioms project_fields
#print axioms row_signed_char
#print axioms gaussian_routing_finite
#print axioms gaussian_routing_infinite
#print axioms faster_tail
#print axioms array_field_char
#print axioms pairLaw_char_at_load
#print axioms branch_char
#print axioms replica_limit
#print axioms site_fraction_concentrates
#print axioms reference_lln
#print axioms silent_sites
#print axioms silent_rate
#print axioms rival_silent_difference
#print axioms finite_shell_energy
#print axioms finite_trapping
#print axioms class_joint
#print axioms common_predicted
#print axioms grouped_inner
#print axioms routing_given_sites
#print axioms allocation_given_sites
#print axioms finite_noise_power
#print axioms power_concentrates
#print axioms margin_lln
#print axioms band_relative
#print axioms design_sparse
#print axioms separation
#print axioms truncated_margin
#print axioms tail_radius
#print axioms restricted_small
#print axioms reachable_inside
#print axioms target_coarse
#print axioms rival_shell
#print axioms strong_gain_law
#print axioms barrier_law
#print axioms finite_band
#print axioms relative_endpoint
#print axioms site_law
#print axioms terminal_theorem
#print axioms routing_theorem
#print axioms allocation_theorem
#print axioms flag_sites
#print axioms flag_rate
#print axioms common_silent
#print axioms divergent_silent
#print axioms allocated_silent
#print axioms rival_silent
#print axioms memory_scale
#print axioms vanishing_density
#print axioms normal_quartile
#print axioms half_retention
#print axioms menus_cov
#print axioms shared_variance
#print axioms stable_gain_bound
#print axioms upper_gain_bracket
#print axioms lower_gain_bracket
#print axioms recurrent_moments
#print axioms stored_variances
#print axioms three_counts
#print axioms finite_joint_reference
#print axioms finite_ensemble
#print axioms lower_grid_tail
#print axioms gram_concentrates
#print axioms bounded_test
#print axioms linear_test
#print axioms fair_strong_gain
#print axioms stable_load_rate
#print axioms shared_menu
#print axioms conditional_power_is_variance
#print axioms balanced_banks
#print axioms stored_ratio
#print axioms ratio_limit
#print axioms recurrent_norm_limit
#print axioms sparse_vector_bounds
#print axioms gaussian_first_tail
#print axioms truncation_mean
#print axioms reported_shell
#print axioms hr_integral
#print axioms sorted_shell
#print axioms rounded_ground
#print axioms certificate_form
#print axioms ground_matrix_certificate

-- Enumerate the actual imports so private helpers and future project results
-- are covered even when they have no separately named entry above.
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, info in env.header.moduleData do
    if m == `Cue || m.getRoot == `Routing then
      modules := modules+1
      for ci in info.constants do
        match ci with
        | .thmInfo _ =>
          proofs := proofs+1
          let used ← collectAxioms ci.name
          for ax in used do
            unless permitted.contains ax do
              throwError "Unapproved axiom {ax} in {ci.name}"
        | .axiomInfo ax => throwError "Project declares an axiom: {ax.name}"
        | _ => pure ()
  logInfo m!"PROJECT_AUDIT {modules} modules, {proofs} theorem declarations"
