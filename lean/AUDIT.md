# Kernel axiom audit

Lean reported dependencies for 46 distinct declarations in 10 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `TraceZeroAdelic.CongruenceLift.binomial_coeff_div_prime_mod` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.closed_subgroup_eq_top_of_layers` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.exists_nth_root_principal_unit_padicInt` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.layer_induction_pow_prime` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.pow_prime_sub_one_eq_sum_mod_sq` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.sl_perfect_of_transvection_gen` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.split_prime_commutator_eq_SL` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.CongruenceLift.transvectionSL_mem_commutator` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.OSubgroup_preservesNondegenForm` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.Sp4Subgroup_preservesNondegenForm` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.exists_fixed_point_free_of_transitive` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.frob_trace_zero_iff_satake_sum_zero` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.induced_and_trace_zero_coset_of_block_decomp` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.matrix_trace_zero_of_derangement_on_blocks` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.perm_le_four_commutator_lt_top` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.scalar_semisimple_implies_adjoint_unipotent` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Dichotomy.unipotent_mem_zariskiIdentityComponent` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.adjointTraceField_omission_invariant` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.center_pgl_eq_bot` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.exists_unomitted_generator_ne_of_algHom_ne` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.graph_self_normalizing_of_center_eq_bot` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.lie_ideal_eq_top_of_surj_perfect_factors` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.no_graph_of_adjoint_trace_ne` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.pglAdjointTrace_actPGL` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Openness.pglAdjointTrace_of_charpoly_scaled_prod` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Paper.theorem_H` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Paper.theorem_H_adelic` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Paper.theorem_H_cm_class_number_one` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Paper.theorem_H_dichotomy` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.Paper.theorem_H_interfaces_jointly_consistent` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.card_squares_zmod_ge` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.eigenvalue_ratio_bound_of_square_conj` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.finite_simple_quotient_kills_pro_p` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.goursat_profinite_product_surjective` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.nonabelian_simple_quotient_factors_through_coord` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.sl2_normalizer_squares_PSL` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.PrimeSeparation.sl2_normalizer_squares_PSU` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.commutator_eq_plus_of_index_lt` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.diagonal_torus_not_finite_exponent` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.index_lt_prime_of_bezout_bound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.int_poly_dvd_of_infinitely_many_primes` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.mem_of_pow_prime_eq_one_of_index_lt` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.normalizer_sl_normalizes_mat` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.sl_commutator_eq_self` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.standard_irred_of_adjoint_irred` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TraceZeroAdelic.ResidualImage.unique_lie_intertwiner_of_irred` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
