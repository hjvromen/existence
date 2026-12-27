/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.ShallowSafety

/-!
# Axiom audit for `ShallowSafety`

The part of `AxiomAudit.lean` that concerns `Existence/Analysis/ShallowSafety.lean`,
for use with only that module and the modules it imports.  Run with
`lake env lean AxiomAuditShallowSafety.lean` after
`lake build Existence.Analysis.ShallowSafety`.
-/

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
#print axioms T3
#print axioms ModalCollapse
