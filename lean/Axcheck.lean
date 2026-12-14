import OddCarrier

-- Stage 2.1: M_k, W′, constant-free Term, Iso extension, covering one-hot
#print axioms OddCarrier.M.meet_assoc
#print axioms OddCarrier.M.join_assoc
#print axioms OddCarrier.M.meet_eq_cases
#print axioms OddCarrier.M.join_eq_cases
#print axioms OddCarrier.Wprime_sub_V
#print axioms OddCarrier.Wprime_RxR
#print axioms OddCarrier.Term.eval_origin_confinement
#print axioms OddCarrier.Iso.term_equivariant
#print axioms OddCarrier.Iso.extendInj
#print axioms OddCarrier.covering_term_onehot

-- Stage 2.2: Canonical descriptors, extraction, 4-constraint Spec necessity
#print axioms OddCarrier.inPart_iso_of_rep
#print axioms OddCarrier.exists_even_mem
#print axioms OddCarrier.exists_gap_mem
#print axioms OddCarrier.extractProfile_realizesR
#print axioms OddCarrier.realizesR_satisfies_Spec
#print axioms OddCarrier.extractProfile_Spec

-- Stage 2.3: Guard gadgets, nonempty Q_J, and 5-case overlap zero-leakage
#print axioms OddCarrier.eval_maskQOfPart_all_anf
#print axioms OddCarrier.eval_maskQOfPart_all_e
#print axioms OddCarrier.eval_maskQOfPart_mixed
#print axioms OddCarrier.eval_branchEven_own
#print axioms OddCarrier.eval_branchEven_other_even
#print axioms OddCarrier.eval_branchGap_own
#print axioms OddCarrier.eval_branchGap_overlap_case1
#print axioms OddCarrier.eval_branchGap_overlap_case2a
#print axioms OddCarrier.eval_branchGap_overlap_case2b
#print axioms OddCarrier.eval_branchGap_overlap_case3a
#print axioms OddCarrier.eval_branchGap_overlap_case3b

-- Stage 2.4: Global all-strata assembly, DF-2 bijection, per-branch quadratic (O(n^2) per descriptor) size bound
#print axioms OddCarrier.InEven_unique
#print axioms OddCarrier.InGap_unique
#print axioms OddCarrier.assembleTerm_realizes
#print axioms OddCarrier.realizable_iff_Spec
#print axioms OddCarrier.DF2_roundtrip_profile
#print axioms OddCarrier.DF2_bijection_witness
#print axioms OddCarrier.assembleTerm_size_bound

-- Stage 2.5: All-parameter counting (`F * Z`), constructive Stirling, N1a, N1b, n=4..7, & tier bounds
#print axioms OddCarrier.enumPartialRaw_nodup
#print axioms OddCarrier.enumPartialRaw_count_b
#print axioms OddCarrier.countTrueUpto_eq_countTrue
#print axioms OddCarrier.indepSum_perm
#print axioms OddCarrier.indepSum_eq_prod_of_no_edges
#print axioms OddCarrier.indepSum_clique_append
#print axioms OddCarrier.indepSum_append_isolated
#print axioms OddCarrier.indepSum_append_no_edges_right
#print axioms OddCarrier.dInact_stabilizes
#print axioms OddCarrier.natChoose_allMasks_count
#print axioms OddCarrier.natChoose_allMasks_dropCoord
#print axioms OddCarrier.evenProfileCount_eq_evenCount
#print axioms OddCarrier.gapMaskOptions_eq_aBlock
#print axioms OddCarrier.gapMaskWeight_eq_maskWeight
#print axioms OddCarrier.indepSum_eq_sum_allIndepSubsets
#print axioms OddCarrier.Spec_iff_indep_active_masks
#print axioms OddCarrier.card_Spec_eq_F_mul_Z
#print axioms OddCarrier.allSpecProfiles_nodup
#print axioms OddCarrier.mem_allSpecProfiles_iff
#print axioms OddCarrier.allSpecProfiles_length
#print axioms OddCarrier.allSpecProfilesSubtype_nodup
#print axioms OddCarrier.mem_allSpecProfilesSubtype
#print axioms OddCarrier.card_Spec_subtype_eq_F_mul_Z
#print axioms OddCarrier.allMasks_nodup
#print axioms OddCarrier.allProperMaskLists_nodup
#print axioms OddCarrier.abandMasks_nodup
#print axioms OddCarrier.allProperMaskLists_perm_layers
#print axioms OddCarrier.abandMasks_clique
#print axioms OddCarrier.cellsMasks_no_edges
#print axioms OddCarrier.cells_diffuse_no_edges
#print axioms OddCarrier.aband_survivors_no_edges
#print axioms OddCarrier.N1a_two_branch_theorem
#print axioms OddCarrier.N1a_strict_two_valued
#print axioms OddCarrier.Dn_divisibility_iff
#print axioms OddCarrier.dInact_4_all_k
#print axioms OddCarrier.N1b_petersen_corona_all_k
#print axioms OddCarrier.Z_Cover_4_all_k
#print axioms OddCarrier.Z_Cover_5_all_k
#print axioms OddCarrier.D4_non_integer_all_k
#print axioms OddCarrier.D5_non_integer_all_k
#print axioms OddCarrier.petersen_vertex_count
#print axioms OddCarrier.petersen_edge_count
#print axioms OddCarrier.petersen_indep_poly_exact
#print axioms OddCarrier.O_1_k_eq_2
#print axioms OddCarrier.anchor_O_3_1
#print axioms OddCarrier.anchor_F_2_3
#print axioms OddCarrier.anchor_O_3_2
#print axioms OddCarrier.anchor_rem_4_1
#print axioms OddCarrier.anchor_Z_3_2
#print axioms OddCarrier.anchor_Z_3_3
#print axioms OddCarrier.anchor_L_4_1
#print axioms OddCarrier.anchor_O_4_1
#print axioms OddCarrier.anchor_O_4_2_50digits
#print axioms OddCarrier.anchor_e_5_5
#print axioms OddCarrier.anchor_n5_tier_separation
#print axioms OddCarrier.anchor_L_5_4_eq_5_5
#print axioms OddCarrier.anchor_L_5_5_173d_lo
#print axioms OddCarrier.anchor_L_5_5_173d_hi
#print axioms OddCarrier.anchor_F_4_5_173d_lo
#print axioms OddCarrier.anchor_F_4_5_173d_hi
#print axioms OddCarrier.anchor_Z_5_4_242d_lo
#print axioms OddCarrier.anchor_Z_5_4_242d_hi
#print axioms OddCarrier.anchor_O_5_1_44d_lo
#print axioms OddCarrier.anchor_O_5_2_256d_lo
#print axioms OddCarrier.anchor_O_5_3_392d_lo
#print axioms OddCarrier.anchor_O_5_4_415d_lo
#print axioms OddCarrier.anchor_O_5_4_415d_hi
#print axioms OddCarrier.anchor_O_5_5_416d_lo
#print axioms OddCarrier.anchor_O_5_5_416d_hi
#print axioms OddCarrier.anchor_O_5_5_eq_ten_mul_O_5_4

-- Stage 2.5 Part C2: Higher strata (n = 6 symbolic corona & n = 7 modular 267-term)
#print axioms OddCarrier.natPowMod_eq
#print axioms OddCarrier.aBlockMod_eq
#print axioms OddCarrier.indepSum_append_split
#print axioms OddCarrier.indepSum_filtered_pairs
#print axioms OddCarrier.dInact_6_all_k
#print axioms OddCarrier.Z_Cover_6_all_k
#print axioms OddCarrier.dInact6Mod_eq
#print axioms OddCarrier.dAct6Mod_eq
#print axioms OddCarrier.rem6Last6_eq
#print axioms OddCarrier.D6_non_integer_all_k
#print axioms OddCarrier.D6_remainders_last6_exact
#print axioms OddCarrier.dInact7Terms_count
#print axioms OddCarrier.dInact7Terms_coeff_sum
#print axioms OddCarrier.dInact7Mod_eq
#print axioms OddCarrier.dAct7Mod_eq
#print axioms OddCarrier.dAct_7_le_dInact7Formula
#print axioms OddCarrier.rem7Last6_eq
#print axioms OddCarrier.D7_non_integer_all_k
#print axioms OddCarrier.D7_remainders_last6_exact
#print axioms OddCarrier.D4_not_dvd_all_k
#print axioms OddCarrier.D5_not_dvd_all_k
#print axioms OddCarrier.D6_not_dvd_all_k

-- Mut-G2: Constraint C4 necessity & (4,1) witness obstruction
#print axioms OddCarrier.witness41_U3Spec
#print axioms OddCarrier.witness41_not_Spec
#print axioms OddCarrier.witness41_not_realizable
#print axioms OddCarrier.mutG2_x_inGap
#print axioms OddCarrier.mutG2_y_inGap
#print axioms OddCarrier.mutG2_direct_obstruction
