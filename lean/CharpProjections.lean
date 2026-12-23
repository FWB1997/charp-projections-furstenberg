module

public import CharpProjections.HighLowAndFalconer
public import CharpProjections.ObstructionAtlas
public import CharpProjections.LocalSimilitudePruning
public import CharpProjections.BabyProjection
public import CharpProjections.ProjectionReduction
public import CharpProjections.BourgainProjection
public import CharpProjections.CantorFurstenberg

/-!
# Discretized Projections, Obstruction Geometry, and Sub-Half Furstenberg Sets over `𝔽_q((t))`

Root export and axiom-audit entry point for the `CharpProjections` Lean 4.36.0 formalization.

## Modules
1. `CharpProjections.HighLowAndFalconer`: 2D finite-ring Plancherel/Parseval, exact high-low
   incidence theorem, and exact Falconer–Mattila `L²` projection theorem.
2. `CharpProjections.ObstructionAtlas`: universal proper-subfield ratio `≤ 1/2`, Möbius subfield
   circle projection saturation and odd-valuation 7 escape of `Q_2`, non-monomial `𝔽_2[[t² + t³]]`
   closed subring, and truncated `R_d`-module progression triples.
3. `CharpProjections.LocalSimilitudePruning`: exact shifted unit decomposition, exact algebraic
   local similitude mod `t^L`, and unconditional regular-branching projective tree pruning for `C_D`.
4. `CharpProjections.BabyProjection`: all-intermediate-scales projected Frostman, fiber-Ruzsa
   non-unit reduction, `L²`-flattening to sumset expansion, and sub-half / super-half non-unit
   baby projection theorems.
5. `CharpProjections.ProjectionReduction`: Graph BSG, Ruzsa–Petridis difference product bound,
   2D Frostman non-concentration pre-filtering, fixed-shell Möbius bi-Lipschitz inheritance, and
   coordinate-change identities.
6. `CharpProjections.BourgainProjection`: triple-counting shell extraction, BSG heavy-fiber
   reduction, and the explicit-depth, compact-box, and pointwise discretized Bourgain projection
   theorems over `𝔽_q[[t]] / (t^m)`.
7. `CharpProjections.CantorFurstenberg`: Frostman regularity of `C_D(m)`, unconditional sub-half
   Cantor Bourgain projection theorem, and unconditional sub-half finite-ring `(s, t)`-Cantor
   Furstenberg theorem.
-/

-- Axiom audit across all 7 modules (expected: subset of `{propext, Classical.choice, Quot.sound}`).

-- 1. HighLowAndFalconer
#print axioms CharpProjections.plancherel_2D
#print axioms CharpProjections.parseval_2D
#print axioms CharpProjections.finite_ring_high_low_incidence_abs
#print axioms CharpProjections.finite_ring_high_low_incidence
#print axioms CharpProjections.falconer_proj_parseval
#print axioms CharpProjections.finite_ring_falconer_l2_bound
#print axioms CharpProjections.finite_ring_falconer_frostman_l2_bound
#print axioms CharpProjections.finite_ring_falconer_projection_lower_bound
#print axioms CharpProjections.finite_ring_falconer_projection_exceptional_bound

-- 2. ObstructionAtlas
#print axioms CharpProjections.universal_proper_subfield_ratio_le_half
#print axioms CharpProjections.mobius_subfield_circle_projection_sharp
#print axioms CharpProjections.mobius_circle_escapes_Q2
#print axioms CharpProjections.mobius_circle_not_quotient_twisted_tree
#print axioms CharpProjections.nonmonomial_f2_subring_card_and_projection
#print axioms CharpProjections.truncated_module_triple_abc_and_furstenberg_failure
#print axioms CharpProjections.truncated_module_triple_furstenberg_2s_sharp
#print axioms CharpProjections.truncated_module_triple_abc_superhalf_example

-- 3. LocalSimilitudePruning
#print axioms CharpProjections.exists_tPow_mul_unit
#print axioms CharpProjections.mobius_local_similitude_mod_tL
#print axioms CharpProjections.mobius_local_similitude_tPow_mod_tL
#print axioms CharpProjections.mobius_local_similitude_diff_mod_tL
#print axioms CharpProjections.mobius_local_similitude_lead_coeff
#print axioms CharpProjections.cantorFinset_card
#print axioms CharpProjections.cantor_proj_tree_ball_bound_of_two_le_d
#print axioms CharpProjections.cantor_proj_tree_ball_bound_of_proper_subfield
#print axioms CharpProjections.cantor_strong_proj_tree_pruning
#print axioms CharpProjections.cantor_digit_set_strong_proj_tree_avoidance

-- 4. BabyProjection
#print axioms CharpProjections.proj_all_scale_frostman
#print axioms CharpProjections.fiber_ruzsa_nonunit_reduction
#print axioms CharpProjections.l2_flattening_to_sumset_expansion
#print axioms CharpProjections.nonunit_baby_projection_subhalf
#print axioms CharpProjections.nonunit_baby_projection_super_half

-- 5. ProjectionReduction
#print axioms CharpProjections.graph_bsg_dense_sumset
#print axioms CharpProjections.ruzsa_petridis_diff_product_bound
#print axioms CharpProjections.injective_sumset_le_diff_mul_restricted
#print axioms CharpProjections.injective_sumset_le_diff_mul_restricted_unit
#print axioms CharpProjections.proj_strip_inter_in_ball
#print axioms CharpProjections.exists_separated_subset_of_frostman
#print axioms CharpProjections.bad_concentration_directions_small
#print axioms CharpProjections.mobiusUnit_sub_val_bounds
#print axioms CharpProjections.mobius_shell_frostman_and_tree
#print axioms CharpProjections.coordChange_proj_identity
#print axioms CharpProjections.coordChange_proj_image_card_le

-- 6. BourgainProjection
#print axioms CharpProjections.bourgain_shell_high_degree_extraction
#print axioms CharpProjections.bourgain_bsg_heavy_fiber_and_unit_expansion
#print axioms CharpProjections.discretized_bourgain_projection_explicit_deltaP
#print axioms CharpProjections.discretized_bourgain_projection_compact_box
#print axioms CharpProjections.discretized_bourgain_projection_subhalf

-- 7. CantorFurstenberg
#print axioms CharpProjections.cantorFinset_isFrostman
#print axioms CharpProjections.cantor_digit_set_bourgain_projection_subhalf
#print axioms CharpProjections.finite_ring_cantor_furstenberg_subhalf
