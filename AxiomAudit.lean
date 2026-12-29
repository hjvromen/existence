/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence

/-!
# Axiom Audit

This file verifies that every key theorem in the project depends only on the
standard Lean 4 axioms:

- `propext`            (propositional extensionality)
- `Classical.choice`   (classical choice / excluded middle)
- `Quot.sound`         (quotient soundness)

**How to read the output**: After building this file, each `#print axioms`
command prints the set of axioms transitively used by that declaration.
If any declaration printed an axiom outside the three listed above,
that would indicate a soundness issue.
-/

-- ============================================================================
-- Infrastructure — Modal Logic (S5Frame namespace)
-- ============================================================================

#print axioms S5Frame.axiom_M
#print axioms S5Frame.axiom_B
#print axioms S5Frame.axiom_4
#print axioms S5Frame.axiom_5

-- ============================================================================
-- Infrastructure — Modal Prover
-- ============================================================================

#print axioms auto_axiom_K
#print axioms auto_axiom_T
#print axioms auto_axiom_5
#print axioms auto_axiom_B
#print axioms auto_axiom_4
#print axioms auto_necessitation
#print axioms auto_box_dia_dual
#print axioms auto_ScottAxioms_consistent
#print axioms auto_PrussAxioms_consistent
#print axioms s5_universal_box
#print axioms s5_universal_dia
#print axioms s5_box_idempotent
#print axioms s5_dia_necessary
#print axioms modal_mp
#print axioms auto_Coro
#print axioms auto_NegBot
#print axioms auto_PosTop
#print axioms auto_T1
#print axioms auto_box_conj_dist
#print axioms auto_dia_box_dual
#print axioms auto_dia_disj_dist

-- ============================================================================
-- Infrastructure — First-Order Modal Logic
-- ============================================================================

#print axioms ho_godlike_implies_fo
#print axioms fo_godlike_strictly_weaker
#print axioms A3_inexpressible_fo
#print axioms A3_independent
#print axioms A3_independence_no_god
#print axioms cantor_signature_incomplete
#print axioms cantor_signature_incomplete_modal
#print axioms godlike_requires_property_quant
#print axioms A3_is_impredicative
#print axioms essence_requires_property_quant
#print axioms ho_features_catalogue

-- ============================================================================
-- Infrastructure — Historical Utilities
-- ============================================================================

#print axioms S5_possible_necessary_implies_necessary
#print axioms S5_possible_implies_necessarily_possible
#print axioms S5_necessary_iterates
#print axioms S5_necessary_implies_true
#print axioms S5_true_implies_necessarily_possible
#print axioms necessary_or_contingent
#print axioms necessary_not_contingent
#print axioms necessary_not_impossible
#print axioms godlike_is_supreme
#print axioms self_caused_iff_necessary
#print axioms independent_implies_self_caused
#print axioms godlike_existence_propagates

-- ============================================================================
-- Tutorial
-- ============================================================================

#print axioms tutorial_main
#print axioms tutorial_actual_existence
#print axioms TutorialAxioms_consistent
#print axioms tutorial_no_modal_collapse
#print axioms scott_implies_tutorial

-- ============================================================================
-- Variants — Scott
-- ============================================================================

#print axioms T1
#print axioms T2
#print axioms T3
#print axioms Coro
#print axioms NegBot
#print axioms PosTop
#print axioms Monotheism
#print axioms ModalCollapse
#print axioms ScottAxioms_consistent

-- ============================================================================
-- Variants — Gödel
-- ============================================================================

#print axioms Goedel_inconsistent
#print axioms NecEx_absurd
#print axioms empty_essence_lemma

-- ============================================================================
-- Variants — Anderson
-- ============================================================================

#print axioms Anderson_T1
#print axioms Anderson_T2
#print axioms Anderson_T3
#print axioms Anderson_Coro
#print axioms Anderson_ModalCollapse
#print axioms AndersonOneSidedAxioms_consistent
#print axioms AndersonGodlike_necessary
#print axioms AndersonGodlike_implies_Godlike
#print axioms Scott_implies_Anderson_A1
#print axioms Anderson_A1_strictly_weaker
#print axioms AndersonOneSidedPossibilistAxioms_consistent
#print axioms Anderson_T1_oneSided
#print axioms Anderson_T2_oneSided
#print axioms Anderson_T3_oneSided
#print axioms Anderson_Coro_oneSided
#print axioms Anderson_ModalCollapse_oneSided
#print axioms anderson1990_T1
#print axioms anderson1990_gstar_forward
#print axioms anderson1990_unique
#print axioms anderson1990_T2
#print axioms anderson1990_T3
#print axioms anderson1990_necessary_being
#print axioms anderson1990_model
#print axioms anderson1990_no_modal_collapse
#print axioms anderson1990_consistent

-- ============================================================================
-- Variants — Pruss (2012)
-- ============================================================================

#print axioms Pruss2012_main
#print axioms prussN3_model
#print axioms PrussAxiomsN3_consistent
#print axioms PrussN3_no_modal_collapse
#print axioms negative_to_positive_axioms
#print axioms unique_with_U

-- ============================================================================
-- Variants — Pruss
-- ============================================================================

#print axioms Pruss_L1
#print axioms Pruss_L2
#print axioms Pruss_L3
#print axioms Pruss_L5
#print axioms Pruss_L6
#print axioms Pruss_T1
#print axioms Pruss_T2
#print axioms Pruss_T3
#print axioms Pruss_no_modal_collapse
#print axioms PrussAxioms_consistent
#print axioms EssHas_entails_EssEssHas
#print axioms EssHas_invariant_S5
#print axioms stronglyPositive_is_positive

-- ============================================================================
-- Variants — Leibniz
-- ============================================================================

#print axioms Leibniz_Compossibility
#print axioms Leibniz_PossibleExemplification
#print axioms Leibniz_PossibleExistence
#print axioms Leibniz_NegBot
#print axioms Leibniz_PosTop
#print axioms LeibnizAxioms_consistent
#print axioms LeibnizExt_iff_Scott
#print axioms Leibniz_Essence
#print axioms Leibniz_NecessaryExistence
#print axioms Leibniz_ModalCollapse
#print axioms LeibnizAxiomsExt_consistent
#print axioms LeibnizExt_implies_Scott
#print axioms Scott_implies_LeibnizExt

-- ============================================================================
-- Variants — Leibniz, the 1676 note's own premises
-- ============================================================================

#print axioms leibniz1676_possible_existence
#print axioms leibniz1676_compossibility
#print axioms leibnizCore_implies_leibniz1676
#print axioms leibniz1676_partly_empty
#print axioms Leibniz1676Axioms_consistent
#print axioms leibniz1676_frame_iff
#print axioms leibniz1676_iff_tier_zero

-- ============================================================================
-- Variants — Maydole
-- ============================================================================

#print axioms maydole_T1
#print axioms maydole_T2
#print axioms maydole_T3
#print axioms maydole_monotheism
#print axioms maydole_modal_collapse
#print axioms MaydoleAxiomsGoedelised_consistent
#print axioms maydole_iff_scott
#print axioms maydole_P6_redundant
#print axioms maydole_god_necessary
#print axioms maydole_neg_bot
#print axioms maydole_pos_top
#print axioms supremely_perfect_eq_godlike
#print axioms maydole_implies_scott
#print axioms maydole_implies_plantinga
#print axioms maydole_implies_hartshorne
#print axioms maydole_implies_malcolm
#print axioms maydole_implies_anselm
#print axioms maydole_implies_descartes

-- ============================================================================
-- Variants — Plantinga
-- ============================================================================

#print axioms plantinga_T1
#print axioms plantinga_T2
#print axioms plantinga_no_modal_collapse
#print axioms PlantingaAxioms_consistent
#print axioms plantinga_uniqueness
#print axioms plantinga_implies_anselm
#print axioms plantinga_implies_hartshorne
#print axioms plantinga_implies_malcolm

-- ============================================================================
-- Variants — Hartshorne
-- ============================================================================

#print axioms hartshorne_T1
#print axioms hartshorne_god_necessary
#print axioms hartshorne_no_modal_collapse
#print axioms HartshorneAxioms_consistent
#print axioms hartshorne_iff_malcolm
#print axioms S5_dia_box
#print axioms S5_dia_box_collapse
#print axioms hartshorne_implies_malcolm
#print axioms hartshorne_via_S5_bridge
#print axioms hartshorne_implies_anselm
#print axioms malcolm_implies_hartshorne
#print axioms plantinga_implies_hartshorne

-- ============================================================================
-- Variants — Malcolm
-- ============================================================================

#print axioms malcolm_T1
#print axioms MalcolmAxioms_consistent
#print axioms malcolm_no_modal_collapse
#print axioms malcolm_god_necessary
#print axioms malcolm_iff_conclusion
#print axioms plantinga_implies_malcolm
#print axioms malcolm_implies_anselm

-- ============================================================================
-- Variants — Anselm
-- ============================================================================

#print axioms anselm_proslogion_II
#print axioms anselm_proslogion_III
#print axioms AnselmAxioms_consistent
#print axioms anselm_no_modal_collapse
#print axioms anselm_iff_hartshorne
#print axioms anselm_iff_malcolm
#print axioms anselm_god_necessary
#print axioms anselm_implies_hartshorne
#print axioms anselm_implies_malcolm
#print axioms anselm_via_S5_bridge
#print axioms constructive_AnselmAxioms_consistent
#print axioms constructive_anselm_proslogion_II
#print axioms constructive_anselm_proslogion_III
#print axioms gaunilo_not_entailed
#print axioms gaunilo_parody_structure

-- ============================================================================
-- Variants — Descartes
-- ============================================================================

#print axioms descartes_classical_existence
#print axioms DescartesAxiomsClassical_consistent
#print axioms descartes_T1
#print axioms DescartesAxioms_consistent
#print axioms descartes_modal_collapse
#print axioms descartes_implies_malcolm
#print axioms descartes_implies_hartshorne
#print axioms descartes_implies_plantinga
#print axioms descartes_T1_via_maydole
#print axioms descartes_classical_empty_unsatisfiable
#print axioms descartes_classical_nonempty
#print axioms descartes_essence_with_necessary_perfections
#print axioms descartes_god_necessary_from_essence
#print axioms descartes_not_implies_leibniz
#print axioms descartes_not_implies_maydole
#print axioms descartes_possible_existence
#print axioms descartes_supremely_perfect_has_nec_existence
#print axioms descartes_supremely_perfect_is_perfection
#print axioms descartes_worlds_collapse
#print axioms leibniz_implies_descartes
#print axioms maydole_implies_descartes

-- ============================================================================
-- Variants — Spinoza
-- ============================================================================

#print axioms spinoza_prop11
#print axioms spinoza_prop14
#print axioms spinoza_god_self_caused
#print axioms spinoza_unique_god
#print axioms SpinozaAxioms_consistent
#print axioms spinoza_no_modal_collapse
#print axioms spinoza_god_actual
#print axioms spinoza_god_independent
#print axioms spinoza_implies_hartshorne_style
#print axioms spinoza_implies_malcolm_conclusion
#print axioms spinoza_not_implies_scott
#print axioms spinoza_substance_is_necessary
#print axioms spinoza_substance_necessary

-- ============================================================================
-- Analysis — Additional Results
-- ============================================================================

#print axioms ultra
#print axioms superset_closure
#print axioms non_triviality
#print axioms intersection_closure
#print axioms NoEvil
#print axioms double_neg_pos

-- ============================================================================
-- Analysis — Additional Objections (Gaunilo, Kant, Rowe)
-- ============================================================================

#print axioms gaunilo_generalized_parody
#print axioms gaunilo_any_anselmian
#print axioms gaunilo_scott_parody
#print axioms gaunilo_nontrivial_parody
#print axioms gaunilo_response_axioms_not_entailed
#print axioms gaunilo_conceivability_challenge
#print axioms kant_existence_is_positive
#print axioms kant_existence_redundant_in_godlike
#print axioms kant_existence_entailed_by_godlike
#print axioms kant_positive_beyond_existence
#print axioms kant_no_type_distinction
#print axioms kant_existence_not_privileged
#print axioms rowe_S5_collapse
#print axioms rowe_S5_equiv
#print axioms rowe_possibility_equiv_necessity
#print axioms rowe_dual_argument
#print axioms rowe_dialectical_symmetry
#print axioms rowe_fails_without_S5
#print axioms rowe_needs_symmetry
#print axioms rowe_S5_sufficient

-- ============================================================================
-- Analysis — Ultrafilter Results
-- ============================================================================

#print axioms positiveSets_univ
#print axioms positiveSets_superset
#print axioms positiveSets_inter
#print axioms positiveSets_not_empty
#print axioms positiveSets_ultra
#print axioms positiveFilter_eq_principal
#print axioms rigid_iff_collapse_of_ultrafilter
#print axioms positiveUltrafilter
#print axioms positiveSets_compl_not_mem_iff
#print axioms godlike_mem_of_positive
#print axioms positive_of_godlike_mem

-- ============================================================================
-- Analysis — Category-Theoretic Perspective
-- ============================================================================

#print axioms positive_preserves_compl
#print axioms positive_preserves_inf
#print axioms positive_preserves_sup
#print axioms positive_preserves_top
#print axioms positive_preserves_bot
#print axioms positive_is_boolean_hom
#print axioms positive_representable
#print axioms representing_object_unique
#print axioms propsOf_indivsOf_gc
#print axioms godlike_in_kernel
#print axioms positive_sets_eq_propsOf
#print axioms positive_sets_galois_closed
#print axioms positive_ultrafilter_is_eval
#print axioms stone_point_characterization
#print axioms stone_point_unique

-- ============================================================================
-- Analysis — Fitting Intensional Logic
-- ============================================================================

#print axioms fitting_T1
#print axioms fitting_Coro
#print axioms fitting_T2
#print axioms fitting_T3
#print axioms fitting_monotheism
#print axioms fitting_intension_rigidity
#print axioms fitting_no_general_modal_collapse
#print axioms fitting_collapse_of_constant
#print axioms fitting_modal_collapse_surjective
#print axioms fitting_collapse_without_constant
#print axioms fitting_NegBot
#print axioms FittingAxioms_consistent
#print axioms extensional_adequacy
#print axioms extensional_collapse
#print axioms intensional_strict_enrichment
#print axioms godlike_intensional_sensitivity

-- ============================================================================
-- Variants — Fitting (extensional, 2002 ch. 11 §9)
-- ============================================================================

#print axioms fittingExt_T1
#print axioms fittingExt_posG
#print axioms fittingExt_T2
#print axioms fittingExt_T3
#print axioms fittingExt_unique
#print axioms fittingExt_necessary_being
#print axioms FittingExtAxioms_consistent
#print axioms fittingExt_no_modal_collapse
#print axioms fittingExt_frame_plantinga
#print axioms plantinga_frame_fittingExt
#print axioms fittingExt_iff_plantinga
#print axioms fittingExt_iff_tier_two

-- ============================================================================
-- Variants — Descartes, Maydole's reconstruction (2009, pp. 566–567)
-- ============================================================================

#print axioms descartesMaydole_nec_exists
#print axioms descartesMaydole_DC
#print axioms descartesMaydole_necessary_being
#print axioms DescartesMaydoleAxioms_consistent
#print axioms descartesMaydole_no_modal_collapse
#print axioms descartesMaydole_frame_plantinga
#print axioms plantinga_frame_descartesMaydole
#print axioms descartesMaydole_iff_plantinga
#print axioms descartesMaydole_iff_tier_two

-- ============================================================================
-- Analysis — Shallow Safety (the collapse condition, met harmlessly)
-- ============================================================================

#print axioms ShallowSafety.mprop_eq_iff
#print axioms ShallowSafety.mproperty_eq_iff
#print axioms ShallowSafety.valid_eq_mTop
#print axioms ShallowSafety.positive_respects_coextension
#print axioms ShallowSafety.scott_T3_eq_mTop
#print axioms ShallowSafety.scott_coro_eq_mTop
#print axioms ShallowSafety.scott_modal_collapse_eq_mTop
#print axioms ShallowSafety.scott_one_world_model
#print axioms ShallowSafety.scott_two_world_model
#print axioms ShallowSafety.henkin_safe_props
#print axioms ShallowSafety.henkin_safe_properties

-- ============================================================================
-- Analysis — Modal Cosmological Arguments
-- ============================================================================

#print axioms bccf_holds_at_own_world
#print axioms bccf_is_contingent
#print axioms bccf_entails_contingent_truths
#print axioms contingent_entailed_by_bccf
#print axioms bccf_explanation_not_contingent
#print axioms pruss_cosmological_necessary_explanation
#print axioms necessary_truth_persists
#print axioms koons_conditional_necessary_being
#print axioms scott_entails_necessary_being
#print axioms cosmological_strictly_weaker_than_ontological
#print axioms necessary_being_not_godlike
#print axioms hume_psr_deniable
#print axioms composition_fallacy
#print axioms PrussCosmologicalAxioms_consistent
#print axioms KoonsCosmologicalAxioms_consistent
#print axioms necessary_truth_s5_stable
#print axioms contingency_possible_everywhere
#print axioms psr_equiv_no_brute_facts

-- ============================================================================
-- Analysis — Benzmüller–Scott Analysis
-- ============================================================================

#print axioms goedelAx_iff_scott
#print axioms GoedelAx_T3
#print axioms GoedelAx_ModalCollapse
#print axioms monotheism_from_A1
#print axioms modal_collapse_from_T3
#print axioms GoedelAxNumbering_consistent
#print axioms Ax1_eq_A4
#print axioms Ax2_eq_A2
#print axioms Ax2a_eq_A1
#print axioms Ax3_eq_A5
#print axioms Ax4_eq_A3
#print axioms A2_from_A1_A4_T3
#print axioms essence_constant_domain
#print axioms necexistence_constant_domain
#print axioms positivity_world_independent
#print axioms nonpositivity_necessary
#print axioms godlike_backward
#print axioms godlike_iff_positive

-- ============================================================================
-- Analysis — Independence Results
-- ============================================================================

#print axioms A1_independent
#print axioms A4_independent
#print axioms A2_independent
#print axioms A5_independent
#print axioms R_trivial_from_A1_A2_A5
#print axioms A4_from_A1_A2_A5
#print axioms A4_from_A2_A5
#print axioms R_trivial_from_A1_half
#print axioms no_collapse_without_A1_half
#print axioms A4_independent_S4
#print axioms no_ultrafilter_without_A3
#print axioms FrameClassification.oneSided_collapse
#print axioms FrameClassification.oneSided_frame_iff
#print axioms FrameClassification.pruss_frame_iff
#print axioms FrameClassification.pruss_below_tierZero
#print axioms Separations.anselm_existsEverywhere
#print axioms Separations.mpa_constantDomain

-- ============================================================================
-- Analysis — Sobel–Hájek Objections
-- ============================================================================

#print axioms sobel_hajek_worlds_identical
#print axioms hajek_all_positive_necessary
#print axioms hajek_no_divine_freedom
#print axioms hajek_proves_too_much
#print axioms T3_iff_exists
#print axioms hajek_cross_world_identity
#print axioms hajek_god_properties_necessary
#print axioms hajek_property_rigidity
#print axioms sobel_T3_deflated
#print axioms sobel_box_iff
#print axioms sobel_dia_iff
#print axioms sobel_modal_trivial
#print axioms sobel_no_contingency

-- ============================================================================
-- Analysis — Constructive Analysis
-- ============================================================================

#print axioms constructive_ScottAxioms_consistent
#print axioms constructive_T1_double_negation
#print axioms constructive_NegBot
#print axioms constructive_PosTop
#print axioms constructive_Goedel_inconsistent
#print axioms constructive_AndersonOneSidedAxioms_consistent
#print axioms constructive_PrussAxioms_consistent
#print axioms constructive_Pruss_no_modal_collapse
#print axioms constructive_AndersonGodlike_implies_Godlike
#print axioms constructive_AndersonGodlike_necessary
#print axioms constructive_EssHas_entails_EssEssHas
#print axioms constructive_EssHas_invariant
#print axioms constructive_NecEx_absurd
#print axioms constructive_Pruss_L1_dn
#print axioms constructive_Pruss_L3
#print axioms constructive_Pruss_L5
#print axioms scott_model_of_not_not_em
#print axioms T1_implies_em_stable
#print axioms T2_implies_em_stable
#print axioms T3_implies_em_stable
#print axioms possible_existence_implies_em_stable
#print axioms collapse_implies_em_stable
#print axioms A1Disjunctive_implies_A1
#print axioms constructive_T2_of_A1Disjunctive
#print axioms constructive_T1_dual_possibility
#print axioms A1Disjunctive_of_weak_em
#print axioms T1_disjunctive_implies_em
#print axioms T3_disjunctive_implies_em
#print axioms collapse_disjunctive_implies_em
#print axioms ClassicalStrength.T2_double_negation
#print axioms ClassicalStrength.essence_all_properties
#print axioms ClassicalStrength.T3_double_negation
#print axioms ClassicalStrength.collapse_double_negation
#print axioms ClassicalStrength.model_exists
#print axioms ClassicalStrength.model_individuals
#print axioms ClassicalStrength.model_worlds
#print axioms ClassicalStrength.T1_iff_em
#print axioms ClassicalStrength.T2_iff_em
#print axioms ClassicalStrength.T3_iff_em
#print axioms ClassicalStrength.possible_existence_iff_em
#print axioms ClassicalStrength.collapse_iff_em
#print axioms ClassicalStrength.A1Disjunctive_of_implied
#print axioms ClassicalStrength.T1_disjunctive
#print axioms ClassicalStrength.T3_disjunctive
#print axioms ClassicalStrength.collapse_disjunctive
#print axioms DeepHOL.sound_later
#print axioms DeepHOL.sound_now
#print axioms DeepHOL.scott_std
#print axioms DeepHOL.A1or_std
#print axioms DeepHOL.T1_std
#print axioms DeepHOL.T2_std
#print axioms DeepHOL.T3_std
#print axioms DeepHOL.collapse_std
#print axioms DeepHOL.modelN_now
#print axioms DeepHOL.modelI_now
#print axioms DeepHOL.not_derivable
#print axioms DeepHOL.no_constructive_proof
#print axioms DeepHOL.no_constructive_proof_disjunctive
#print axioms DeepHOL.em_not_derivable
#print axioms DeepHOL.T2_derivable_disjunctive
#print axioms constructive_Scott_implies_Anderson_A1
#print axioms constructive_axiom_4
#print axioms constructive_axiom_5
#print axioms constructive_axiom_B
#print axioms constructive_axiom_M
#print axioms constructive_empty_essence

-- ============================================================================
-- Analysis — Historical Comparison (inter-variant implications)
-- ============================================================================

#print axioms scott_implies_plantinga
#print axioms scott_implies_malcolm
#print axioms scott_implies_hartshorne
#print axioms scott_implies_maydole
#print axioms scott_implies_anselm
#print axioms scott_implies_spinoza
#print axioms scott_implies_descartes
#print axioms constructive_MalcolmAxioms_consistent
#print axioms constructive_hartshorne_T1
#print axioms constructive_hartshorne_implies_malcolm
#print axioms constructive_malcolm_T1
#print axioms constructive_plantinga_implies_malcolm
#print axioms constructive_spinoza_prop11
#print axioms constructive_spinoza_prop14
#print axioms leibniz_ext_implies_anselm
#print axioms leibniz_ext_implies_hartshorne
#print axioms leibniz_ext_implies_malcolm
#print axioms leibniz_ext_implies_spinoza
#print axioms spinoza_implies_hartshorne
#print axioms spinoza_implies_malcolm
#print axioms spinoza_not_implies_maydole'

-- ============================================================================
-- Analysis — Modal Strength
-- ============================================================================

#print axioms scott_T1_in_K
#print axioms scott_T2_in_K
#print axioms scott_Coro_in_K
#print axioms scott_T3_in_KB
#print axioms scott_T3_in_K5
#print axioms scott_NegBot_in_K
#print axioms scott_PosTop_in_K
#print axioms pruss_L1_in_K
#print axioms pruss_L2_in_K
#print axioms pruss_T1_in_KB4
#print axioms prussNE_of_identity
#print axioms pruss_L5_in_S4
#print axioms scott_T3_fails_without_symmetry
#print axioms pruss_T1_fails_without_symmetry

-- ============================================================================
-- Analysis — Oppy Parody
-- ============================================================================

#print axioms scott_parody_joint_inconsistent
#print axioms scott_no_anti_god
#print axioms parody_structural_symmetry
#print axioms antiGodlike_eq_godlike_dual
#print axioms antiGodlike_has_all_negative
#print axioms dualP_iff_not_pos
#print axioms dual_fails_A2
#print axioms dual_satisfies_A1
#print axioms dual_satisfies_A4
#print axioms pruss_admits_distinct_predicates
#print axioms pruss_dual_fails_F2

-- ============================================================================
-- Analysis — Modal Prover Benchmark
-- ============================================================================

#print axioms bench_K
#print axioms bench_T
#print axioms bench_B
#print axioms bench_4
#print axioms bench_5
#print axioms bench_Nec
#print axioms bench_dual
#print axioms bench_dia_box
#print axioms bench_box_or_dia_neg
#print axioms bench_box_proj
#print axioms bench_box_conj
#print axioms bench_dia_disj
#print axioms bench_box_top
#print axioms bench_not_dia_bot
#print axioms bench_box_box_impl
#print axioms bench_dia_dual
#print axioms bench_neg_box
#print axioms bench_box_impl_dia
#print axioms bench_box_to_dia
#print axioms bench_box_iff
#print axioms bench_dia_iff
#print axioms bench_box_forall
#print axioms bench_exists_dia
#print axioms bench_box_forall_impl
#print axioms bench_forall_box
#print axioms bench_dia_exists_conj
#print axioms bench_T1
#print axioms bench_coro
#print axioms bench_neg_pos
#print axioms bench_A3
#print axioms bench_dia_not_impl
#print axioms bench_scott_consistent
#print axioms bench_pruss_consistent
#print axioms bench_no_collapse_fin
#print axioms bench_no_T_without_refl
#print axioms bench_no_4_without_trans
#print axioms aesop_axiom_5
#print axioms aesop_countermodel
#print axioms aesop_dia_iff
#print axioms tauto_K
#print axioms tauto_box_to_dia

-- ============================================================================
-- Variants — Maydole's own argument (MPA)
-- ============================================================================

#print axioms mpa_possible
#print axioms mpa_supreme_back
#print axioms mpa_domain
#print axioms mpa_T3
#print axioms mpa_unique
#print axioms mpaP_possible
#print axioms mpaP_T3
#print axioms mpaP_unique
#print axioms mpaP_supported

-- ============================================================================
-- Analysis — Separations by consequence
-- ============================================================================

#print axioms Separations.scott_collapse
#print axioms Separations.maydole_collapse
#print axioms Separations.leibnizExt_collapse
#print axioms Separations.descartes_collapse
#print axioms Separations.plantinga_necessary_being
#print axioms Separations.spinoza_necessary_being
#print axioms Separations.dd_malcolm
#print axioms Separations.dd_anselm
#print axioms Separations.dd_hartshorne
#print axioms Separations.dr_plantinga
#print axioms Separations.dr_spinoza
#print axioms Separations.malcolm_not_frame_plantinga
#print axioms Separations.malcolm_not_frame_spinoza
#print axioms Separations.anselm_not_frame_plantinga
#print axioms Separations.anselm_not_frame_spinoza
#print axioms Separations.hartshorne_not_frame_plantinga
#print axioms Separations.hartshorne_not_frame_spinoza
#print axioms Separations.anselm_not_frame_scott
#print axioms Separations.malcolm_not_frame_scott
#print axioms Separations.hartshorne_not_frame_scott
#print axioms Separations.plantinga_not_frame_scott
#print axioms Separations.plantinga_not_frame_maydoleGoedelised
#print axioms Separations.plantinga_not_frame_leibnizExt
#print axioms Separations.plantinga_not_frame_descartes
#print axioms Separations.spinoza_not_frame_scott
#print axioms Separations.spinoza_not_frame_maydoleGoedelised
#print axioms Separations.spinoza_not_frame_leibnizExt
#print axioms Separations.spinoza_not_frame_descartes
#print axioms Separations.mpa_necessary_being
#print axioms Separations.dr_maydole
#print axioms Separations.mpa_no_modal_collapse
#print axioms Separations.ct_plantinga
#print axioms Separations.ct_not_constant
#print axioms Separations.anselm_not_frame_maydoleMPA
#print axioms Separations.malcolm_not_frame_maydoleMPA
#print axioms Separations.hartshorne_not_frame_maydoleMPA
#print axioms Separations.plantinga_not_frame_maydoleMPA
#print axioms Separations.maydoleMPA_not_frame_scott
#print axioms Separations.maydoleMPA_not_frame_maydoleGoedelised
#print axioms Separations.maydoleMPA_not_frame_leibnizExt
#print axioms Separations.maydoleMPA_not_frame_descartes
#print axioms Separations.leibnizCore_frame_iff
#print axioms Separations.pe_leibnizCore
#print axioms Separations.pe_nothing_at_false
#print axioms Separations.leibnizCore_not_frame_anselm
#print axioms Separations.leibnizCore_not_frame_scott
#print axioms Separations.leibnizCore_not_frame_leibnizExt
#print axioms Separations.maydole_premises_without_barcan
#print axioms Separations.descartes_implies_malcolm_direct
#print axioms Separations.descartes_implies_anselm_direct
#print axioms Separations.descartes_implies_hartshorne_direct
#print axioms Separations.descartes_implies_plantinga_direct

-- ============================================================================
-- Analysis — Frame-level classification
-- ============================================================================

#print axioms FrameClassification.descartes_frame_scott
#print axioms FrameClassification.plantinga_frame_spinoza
#print axioms FrameClassification.spinoza_frame_plantinga
#print axioms FrameClassification.mpa_frame_plantinga
#print axioms FrameClassification.scott_frame_mpa
#print axioms FrameClassification.spinoza_not_frame_maydoleMPA
#print axioms FrameClassification.maydole_goedelised_distance
#print axioms FrameClassification.tierFrame_one_zero
#print axioms FrameClassification.tier_zero_not_one
#print axioms FrameClassification.anderson1990_frame_plantinga
#print axioms FrameClassification.plantinga_frame_anderson
#print axioms FrameClassification.systemFrame_iff_tier
#print axioms FrameClassification.tierFrame_down
#print axioms FrameClassification.tier_separation
#print axioms FrameClassification.frame_classification
#print axioms FrameClassification.tierZero_iff
#print axioms FrameClassification.tierOne_iff
#print axioms FrameClassification.tierTwo_iff
#print axioms FrameClassification.tierThree_iff
#print axioms FrameClassification.tierFour_iff
#print axioms FrameClassification.tierFrame_iff_class
#print axioms FrameClassification.systemFrame_iff_class
#print axioms FrameClassification.comparedFrame_iff_tier
#print axioms FrameClassification.frame_classification_fourteen
#print axioms FrameClassification.comparedFrame_iff_class
#print axioms FrameClassification.descartesOwn_frame_iff
#print axioms FrameClassification.plantinga_frame_unique

-- ============================================================================
-- Analysis — Translations of primitives and the symmetry obstruction
-- ============================================================================

#print axioms InvariantTranslations.leibnizCore_of_frame
#print axioms InvariantTranslations.leibniz1676_of_frame
#print axioms InvariantTranslations.hartshorne_of_frame
#print axioms InvariantTranslations.anselm_of_frame
#print axioms InvariantTranslations.malcolm_of_frame
#print axioms InvariantTranslations.descartesMaydole_of_frame
#print axioms InvariantTranslations.plantinga_pointed
#print axioms InvariantTranslations.plantinga_of_pointed
#print axioms InvariantTranslations.anderson_pointed
#print axioms InvariantTranslations.anderson_of_pointed
#print axioms InvariantTranslations.plantinga_interprets_anderson
#print axioms InvariantTranslations.anderson_interprets_plantinga
#print axioms InvariantTranslations.symPerf_invariant
#print axioms InvariantTranslations.sym_descartes
#print axioms InvariantTranslations.sym_descartesMaydole
#print axioms InvariantTranslations.no_invariant_pointed
#print axioms InvariantTranslations.no_invariant_plantinga
#print axioms InvariantTranslations.no_invariant_anderson
#print axioms InvariantTranslations.scott_pointed
#print axioms InvariantTranslations.leibnizExt_pointed
#print axioms InvariantTranslations.maydole_pointed
#print axioms InvariantTranslations.spinoza_pointed
#print axioms InvariantTranslations.fitting_pointed
#print axioms InvariantTranslations.pointedAttr_substance
#print axioms InvariantTranslations.spinoza_of_pointed
#print axioms InvariantTranslations.fitting_of_pointed
#print axioms InvariantTranslations.maydole_of_pointed
#print axioms InvariantTranslations.scott_of_pointed
#print axioms InvariantTranslations.leibnizExt_of_pointed
#print axioms InvariantTranslations.scott_interprets_maydole
#print axioms InvariantTranslations.maydole_interprets_plantinga
#print axioms InvariantTranslations.godlike_invariant
#print axioms InvariantTranslations.no_invariant_scott
#print axioms InvariantTranslations.no_invariant_leibnizExt
#print axioms InvariantTranslations.no_invariant_spinoza
#print axioms InvariantTranslations.no_invariant_fitting
#print axioms InvariantTranslations.no_invariant_maydole
#print axioms InvariantTranslations.plantinga_of_frame
#print axioms InvariantTranslations.sym_plantinga

-- Frames of the 2012 system of Pruss, and Anderson's A4 and A5
#print axioms FrameClassification.prussN3_frame_iff
#print axioms anderson1990_A4_redundant
#print axioms anderson1990_A5_independent

-- Axioms that are equivalent to T3, given the others
#print axioms positive_of_godlike
#print axioms A2_from_A1_T3
#print axioms A3_from_A1_T3
#print axioms A5_from_A1_A4_T3
#print axioms A2_iff_T3
#print axioms A3_iff_T3
#print axioms A4_iff_T3
#print axioms A5_iff_T3
#print axioms A1_not_from_T3
#print axioms A5_not_from_A1_A2_A3_T3
#print axioms A1_half_iff_T3
#print axioms scott_iff_A1_A4_T3

-- Definable translations: the invariance lemma and the classification of interpretations
#print axioms DefinableTranslations.act_app
#print axioms DefinableTranslations.Env.act_cons
#print axioms DefinableTranslations.eval_act
#print axioms DefinableTranslations.invariance
#print axioms DefinableTranslations.not_interprets
#print axioms DefinableTranslations.comparedFrame_of_sys
#print axioms DefinableTranslations.sys_of_comparedFrame
#print axioms DefinableTranslations.tier_le_of_interprets
#print axioms DefinableTranslations.pointed_defines
#print axioms DefinableTranslations.pointed_defined
#print axioms DefinableTranslations.frame_defined
#print axioms DefinableTranslations.no_invariant_model
#print axioms DefinableTranslations.descartes_not_interprets
#print axioms DefinableTranslations.descartesMaydole_not_interprets
#print axioms DefinableTranslations.interprets_iff
#print axioms DefinableTranslations.mem_allSystems
#print axioms DefinableTranslations.eleven_pairs

-- Henkin semantics: the frames of Scott's system
#print axioms HenkinSemantics.henkinScott_full_iff
#print axioms HenkinSemantics.env₁_mem
#print axioms HenkinSemantics.nil_mem
#print axioms HenkinSemantics.Comprehensive.neg
#print axioms HenkinSemantics.Comprehensive.godlike
#print axioms HenkinSemantics.Comprehensive.const
#print axioms HenkinSemantics.Comprehensive.exists_indiv
#print axioms HenkinSemantics.henkinScott_T1
#print axioms HenkinSemantics.henkinScott_T2
#print axioms HenkinSemantics.henkinScott_T3
#print axioms HenkinSemantics.henkinScott_collapse
#print axioms HenkinSemantics.henkinScott_constant_domain
#print axioms HenkinSemantics.clusterDomains_comprehensive
#print axioms HenkinSemantics.henkinScott_of_tier_three
#print axioms HenkinSemantics.henkinScott_iff_tier_three
#print axioms HenkinSemantics.henkin_not_standard

-- Henkin semantics: countermodels for A4 and for Descartes with D3
#print axioms HenkinSemantics.BitModel.flip_flip
#print axioms HenkinSemantics.BitModel.flip_comm
#print axioms HenkinSemantics.BitModel.act_act
#print axioms HenkinSemantics.BitModel.act_comm
#print axioms HenkinSemantics.BitModel.Beyond.mono
#print axioms HenkinSemantics.BitModel.supportDomains_act
#print axioms HenkinSemantics.BitModel.actEnv_cons
#print axioms HenkinSemantics.BitModel.eval_act
#print axioms HenkinSemantics.BitModel.env_bound
#print axioms HenkinSemantics.BitModel.supportDomains_comprehensive
#print axioms HenkinSemantics.BitModel.single_beyond
#print axioms HenkinSemantics.BitModel.no_essence
#print axioms HenkinSemantics.BitModel.s5_total
#print axioms HenkinSemantics.BitModel.firstBit_mem
#print axioms HenkinSemantics.BitModel.hasIt_comprehensive
#print axioms HenkinSemantics.henkin_A4_independent
#print axioms HenkinSemantics.henkin_A4_not_from_T3
#print axioms HenkinSemantics.henkin_T3_needs_A4
#print axioms HenkinSemantics.henkinScott_iff_A1_A4_T3
#print axioms HenkinSemantics.full_comprehensive
#print axioms HenkinSemantics.hNecExistence_full
#print axioms HenkinSemantics.henkin_A1_not_from_T3
#print axioms HenkinSemantics.henkin_A2_independent
#print axioms HenkinSemantics.henkin_A3_independent
#print axioms HenkinSemantics.henkin_A5_independent
#print axioms HenkinSemantics.hNecExistence_isolates
#print axioms HenkinSemantics.henkin_A4_of_worldNaming
#print axioms HenkinSemantics.BitModel.setFirst_of
#print axioms HenkinSemantics.BitModel.flip_setFirst
#print axioms HenkinSemantics.BitModel.sometimes_act
#print axioms HenkinSemantics.BitModel.hasItThere_comprehensive
#print axioms HenkinSemantics.BitModel.supremelyPerfect_of
#print axioms HenkinSemantics.BitModel.hasItThere_descartes
#print axioms HenkinSemantics.henkinDescartes_full_iff
#print axioms HenkinSemantics.henkin_descartes_not_tier_one
#print axioms HenkinSemantics.henkin_descartes_conclusion_fails

-- Henkin semantics: the frames of the other systems, and the ordering
#print axioms HenkinSemantics.cons_mem
#print axioms HenkinSemantics.Comprehensive.and
#print axioms HenkinSemantics.Comprehensive.eqTo
#print axioms HenkinSemantics.Comprehensive.necExistence
#print axioms HenkinSemantics.henkinLeibnizExt_iff_scott
#print axioms HenkinSemantics.hGodlike_full
#print axioms HenkinSemantics.henkinLeibniz_possible
#print axioms HenkinSemantics.henkinLeibniz_iff_class
#print axioms HenkinSemantics.henkinLeibniz1676_iff_class
#print axioms HenkinSemantics.henkinLeibnizExt_iff_class
#print axioms HenkinSemantics.henkinSpinoza_iff_class
#print axioms HenkinSemantics.Comprehensive.gStar
#print axioms HenkinSemantics.Comprehensive.neStar
#print axioms HenkinSemantics.henkinAnderson_forward
#print axioms HenkinSemantics.henkinAnderson_T3
#print axioms HenkinSemantics.henkinAnderson_iff_class
#print axioms HenkinSemantics.Comprehensive.necIfAtAll
#print axioms HenkinSemantics.henkinDescartesMaydole_iff_class
#print axioms HenkinSemantics.Comprehensive.supreme
#print axioms HenkinSemantics.henkinMaydole_iff_class
#print axioms HenkinSemantics.Extensional.fnil_mem
#print axioms HenkinSemantics.Extensional.fcons_mem
#print axioms HenkinSemantics.Extensional.FComprehensive.compl
#print axioms HenkinSemantics.Extensional.FComprehensive.singleton
#print axioms HenkinSemantics.Extensional.FComprehensive.positive
#print axioms HenkinSemantics.Extensional.FComprehensive.godlike
#print axioms HenkinSemantics.Extensional.FComprehensive.necExistence
#print axioms HenkinSemantics.Extensional.henkinFitting_pos
#print axioms HenkinSemantics.Extensional.henkinFitting_T3
#print axioms HenkinSemantics.Extensional.henkinFitting_iff_class
#print axioms HenkinSemantics.henkinFrame_iff_class
#print axioms HenkinSemantics.henkin_classification
#print axioms HenkinSemantics.henkinDescartes_of_tier_three
#print axioms HenkinSemantics.henkinDescartes_tier_zero
#print axioms HenkinSemantics.contingent_not_henkinDescartes
#print axioms HenkinSemantics.henkin_tier_two_not_descartes
#print axioms HenkinSemantics.Comprehensive.prop_and
#print axioms HenkinSemantics.Comprehensive.prop_not
#print axioms HenkinSemantics.Comprehensive.prop_app
#print axioms HenkinSemantics.exists_separator
#print axioms HenkinSemantics.exists_atom
#print axioms HenkinSemantics.descartesFrame_of_henkinDescartes
#print axioms HenkinSemantics.PermModel.act_one
#print axioms HenkinSemantics.PermModel.act_mul
#print axioms HenkinSemantics.PermModel.act_inv_act
#print axioms HenkinSemantics.PermModel.act_act_inv
#print axioms HenkinSemantics.PermModel.InLevel.mono
#print axioms HenkinSemantics.PermModel.InLevel.inv
#print axioms HenkinSemantics.PermModel.InLevel.conj
#print axioms HenkinSemantics.PermModel.levelDomains_act
#print axioms HenkinSemantics.PermModel.actEnv_cons
#print axioms HenkinSemantics.PermModel.eval_act
#print axioms HenkinSemantics.PermModel.env_bound
#print axioms HenkinSemantics.PermModel.levelDomains_comprehensive
#print axioms HenkinSemantics.PermModel.property_move
#print axioms HenkinSemantics.PermModel.exists_digits
#print axioms HenkinSemantics.SameDomain.symm
#print axioms HenkinSemantics.SameDomain.trans
#print axioms HenkinSemantics.ConstantAt.move
#print axioms HenkinSemantics.henkinDescartes_of_descartesFrame
#print axioms HenkinSemantics.henkinDescartes_iff_descartesFrame
#print axioms HenkinSemantics.henkinDescartes_iff_descartesFrame_of_finite
#print axioms HenkinSemantics.henkinDescartes_iff_tier_three
#print axioms HenkinSemantics.eval_trans
#print axioms HenkinSemantics.Comprehensive.perfOf
#print axioms HenkinSemantics.henkinScott_unique
#print axioms HenkinSemantics.henkinScott_rigid
#print axioms HenkinSemantics.maydole_of_henkinScott
#print axioms HenkinSemantics.scott_not_of_henkinMaydole
#print axioms HenkinSemantics.henkin_descartes_no_collapse
