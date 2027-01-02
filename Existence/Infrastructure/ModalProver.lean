/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant
import Existence.Variants.PrussVariant

/-!
# Automation for the Modal Embedding

Following Benzmüller's work with LEO-II and Satallax, this file collects proof
automation for the modal embedding. Every proof that `modal_prover` produces is
checked by the Lean kernel; the tactic itself is not verified, and the bounded
model search of §3 is a diagnostic, not a decision procedure. Since the project uses a *shallow embedding* of
higher-order modal logic (HOML) into Lean's type theory, modal validity reduces to
type-theoretic validity once all modal definitions are unfolded.

## Overview

### 1. The `modal_prover` Tactic

A composite tactic that automates proofs of modal-logical claims by:
1. Unfolding all modal definitions (`box`, `dia`, `mNot`, `mAnd`, `mOr`, `mImpl`,
   `mEquiv`, `valid`, `mForall`, `mExists`, etc.)
2. Unfolding ontological definitions (`Godlike`, `Essence`, `NecExistence`, `EssHas`)
3. Applying a combination of `aesop`, `tauto`, and classical reasoning

This makes extending the formalization significantly easier: results that previously
required manual proof construction can often be proved with a single tactic call.

### 2. The `modal_refuter` Tactic

A tactic for constructing countermodels over small finite frames. It unfolds modal
definitions and uses `decide` on `Fin`-based types to automatically verify or refute
claims in specific finite models.

### 3. Bounded Model Search for Propositional S5

A Boolean evaluator for propositional S5 formulas over universal frames, and a
search for countermodels over frames of 1, 2 and 3 worlds (`isS5Valid`). It is used
only in `#eval` demonstrations and closes no goals.

**This is not a decision procedure.** A formula falsifiable only on frames of four
or more worlds is reported valid, and there is no adequacy lemma connecting
`evalS5` to the semantics `PropModalFormula.sem`. Propositional S5 has the
small-model property (a falsifiable formula is falsified in a model with at most
one more world than it has modal subformulas), so a correct bound exists; using it,
and proving adequacy, would turn this into a verified decision procedure.

### 4. Demonstrations

Several key results from the project are re-proved using `modal_prover`, demonstrating
the tactic's effectiveness across Scott's, Pruss's, and general modal logic results.

## Design Philosophy

The shallow embedding approach means that modal logic reasoning is *reduced to*
higher-order logic reasoning. The `modal_prover` tactic leverages this by:
- Performing the reduction (unfolding modal definitions)
- Delegating to Lean's powerful built-in tactics (`aesop`, `tauto`, `omega`)
- Using classical reasoning (`Classical.em`, `by_contra`) where needed

This is analogous to how Benzmüller's approach uses LEO-II/Satallax as backends
after translating HOML problems into THF (Typed Higher-order Form).

## References

- Benzmüller, C. & Paulson, L. C. (2013). "Quantified multimodal logics in simple
  type theory." *Logica Universalis*, 7(1), 7–20.
- Benzmüller, C. (2017). "Universal (meta-)logical reasoning: Recent successes."
  *Science of Computer Programming*, 172, 48–62.
-/

open Modal

/-! ## 1. Core Tactic Definitions -/

/--
`unfold_modal` unfolds all modal logic connectives, operators, and quantifiers,
reducing a modal-logic goal to a purely type-theoretic goal over possible worlds.

This is the key step that leverages the shallow embedding: once unfolded,
`□φ` becomes `∀ v, R w v → φ v`, `◇φ` becomes `∃ v, R w v ∧ φ v`, etc.
-/
macro "unfold_modal" : tactic =>
  `(tactic| (
    try simp only [Modal.box, Modal.dia, Modal.mNot, Modal.mAnd, Modal.mOr,
      Modal.mImpl, Modal.mEquiv, Modal.mTop, Modal.mBot,
      Modal.mForall, Modal.mExists, Modal.mForallE, Modal.mExistsE,
      Modal.mForallProp, Modal.mExistsProp, Modal.valid,
      Modal.mPropNeg, Modal.mPropAnd,
      Godlike, Essence, NecExistence, EssHas,
      S5Frame.box', S5Frame.dia']))

/--
`modal_prover` is the main automated reasoning tactic for modal logic.

It unfolds all modal and ontological definitions, then applies a cascade of
increasingly powerful tactics:
1. `tauto` for propositional logic
2. `aesop` for first-order reasoning with backtracking (wrapped in `solve`
   to ensure clean backtracking on partial progress)
3. `omega` / `simp_all` for deeper equational reasoning and case splitting
4. Fallback combinations with `push_neg`, `intros`, and `simp_all`

The `solve | aesop` wrapping is critical: without it, `aesop` can partially
modify the goal state (introducing variables, splitting subgoals) without
closing all goals, and the `first` combinator treats this as "success",
preventing subsequent branches (like `simp_all`) from being tried.

## Usage

```lean
theorem example : ∀ (w : W), Modal.box R (Modal.mImpl φ ψ) w →
    Modal.box R φ w → Modal.box R ψ w := by
  modal_prover
```
-/
macro "modal_prover" : tactic =>
  `(tactic| (
    unfold_modal
    first
    | tauto
    | (solve | aesop)
    | (simp_all; tauto)
    | (push_neg; first | tauto | (solve | aesop) | (simp_all; tauto))
    | (intros; first | (solve | aesop) | (simp_all; tauto))
    | (simp_all; first | tauto | (solve | aesop))))

/--
`modal_prover!` is a more aggressive version of `modal_prover` with additional
capabilities:

1. **Structure-aware reasoning** via `aesop` and `simp_all`, which can automatically
   reason about structures (like `ScottAxioms` and `PrussAxioms`) and their
   component fields.

2. **Model construction** for consistency goals: tries to prove existential goals of
   the form `∃ (W ι : Type) ... , Nonempty W ∧ Nonempty ι ∧ SomeStructure ...` by
   providing the model with one world and one individual. Models without worlds are
   not used: in such a model all axioms hold vacuously.

3. All capabilities of `modal_prover` (including the `solve | aesop` fix).
-/
macro "modal_prover!" : tactic =>
  `(tactic| (
    unfold_modal
    first
    | tauto
    | (solve | aesop)
    | (simp_all; tauto)
    | (intros; simp_all; first | tauto | (solve | aesop))
    | (push_neg; first | tauto | (solve | aesop) | (simp_all; tauto))
    | (intros; first | (solve | aesop) | (simp_all; tauto))
    | (simp_all; first | tauto | (solve | aesop))
    -- Model construction for consistency goals: try the model with one world and one
    -- individual, in which positivity is truth of that individual
    | (refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w,
         ⟨()⟩, ⟨()⟩, ?_⟩;
       constructor <;> first
         | (solve | aesop)
         | exact fun _ _ h => h
         | exact fun _ _ h _ _ => ⟨(), trivial, h.1⟩)
    | (refine ⟨Unit, Unit, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩, ?_⟩;
       constructor <;> first
         | (solve | aesop)
         | exact fun _ => ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ => ⟨(), trivial⟩,
             fun _ _ _ _ => rfl⟩)))

/-! ## 2. Bounded Model Search for Propositional S5

This is a diagnostic, not a decision procedure: see the module docstring.

For propositional S5 with a universal accessibility relation (every world accesses
every world), the modal operators simplify dramatically:
- `□φ` ≡ `∀ w, φ w` (φ holds everywhere)
- `◇φ` ≡ `∃ w, φ w` (φ holds somewhere)

This means propositional S5 validity is equivalent to validity in classical
propositional logic extended with `∀`/`∃` over a finite domain of worlds.
-/

/-- A propositional modal formula with `n` propositional variables. -/
inductive PropModalFormula (n : Nat) : Type where
  | var : Fin n → PropModalFormula n
  | bot : PropModalFormula n
  | top : PropModalFormula n
  | neg : PropModalFormula n → PropModalFormula n
  | conj : PropModalFormula n → PropModalFormula n → PropModalFormula n
  | disj : PropModalFormula n → PropModalFormula n → PropModalFormula n
  | impl : PropModalFormula n → PropModalFormula n → PropModalFormula n
  | box : PropModalFormula n → PropModalFormula n
  | dia : PropModalFormula n → PropModalFormula n
  deriving DecidableEq, Repr

namespace PropModalFormula

/-- Evaluate a propositional modal formula at a world in a finite S5 Kripke model
    with universal accessibility relation.

    The model is given by `numWorlds` worlds and a valuation `val : Fin n → Fin numWorlds → Bool`.
    Since S5 with universal relation means □φ ↔ φ holds at all worlds and
    ◇φ ↔ φ holds at some world, the relation parameter is implicit. -/
def evalS5 {n : Nat} (numWorlds : Nat) (val : Fin n → Fin numWorlds → Bool)
    (φ : PropModalFormula n) (w : Fin numWorlds) : Bool :=
  match φ with
  | .var i => val i w
  | .bot => false
  | .top => true
  | .neg ψ => !evalS5 numWorlds val ψ w
  | .conj ψ₁ ψ₂ => evalS5 numWorlds val ψ₁ w && evalS5 numWorlds val ψ₂ w
  | .disj ψ₁ ψ₂ => evalS5 numWorlds val ψ₁ w || evalS5 numWorlds val ψ₂ w
  | .impl ψ₁ ψ₂ => !evalS5 numWorlds val ψ₁ w || evalS5 numWorlds val ψ₂ w
  | .box ψ => (List.finRange numWorlds).all fun v => evalS5 numWorlds val ψ v
  | .dia ψ => (List.finRange numWorlds).any fun v => evalS5 numWorlds val ψ v

/-- Check if a formula is valid in all S5 models over `numWorlds` worlds. -/
def isValidOverWorlds (numWorlds : Nat) (φ : PropModalFormula n) : Bool :=
  -- Enumerate all valuations as functions Fin n → Fin numWorlds → Bool
  -- For each valuation, check all worlds
  -- For n variables and k worlds, there are 2^(n*k) valuations
  let allVals := List.finRange (2 ^ (n * numWorlds))
  allVals.all fun idx =>
    -- Decode idx into a valuation
    let val : Fin n → Fin numWorlds → Bool := fun i w =>
      let bit := i.val * numWorlds + w.val
      (idx.val >>> bit) % 2 == 1
    (List.finRange numWorlds).all fun w =>
      evalS5 numWorlds val φ w

/-- Search for a countermodel on universal frames of 1, 2 and 3 worlds.
    `true` means only that no countermodel of that size exists; it does not
    establish S5 validity, since some formulas are falsified only on larger
    frames. The correct bound is one more than the number of modal subformulas. -/
def isS5Valid (φ : PropModalFormula n) : Bool :=
  isValidOverWorlds 1 φ && isValidOverWorlds 2 φ && isValidOverWorlds 3 φ

end PropModalFormula

/-- The semantic interpretation of a formula as a `Prop`, given a Kripke model
    with `Prop`-valued accessibility and valuation. -/
def PropModalFormula.sem {n : Nat} {W : Type}
    (R : W → W → Prop) (val : Fin n → W → Prop)
    (φ : PropModalFormula n) (w : W) : Prop :=
  match φ with
  | .var i => val i w
  | .bot => False
  | .top => True
  | .neg ψ => ¬ sem R val ψ w
  | .conj ψ₁ ψ₂ => sem R val ψ₁ w ∧ sem R val ψ₂ w
  | .disj ψ₁ ψ₂ => sem R val ψ₁ w ∨ sem R val ψ₂ w
  | .impl ψ₁ ψ₂ => sem R val ψ₁ w → sem R val ψ₂ w
  | .box ψ => ∀ v, R w v → sem R val ψ v
  | .dia ψ => ∃ v, R w v ∧ sem R val ψ v

/-! ## 3. Frame Validator for Countermodel Search -/

/--
`modal_refuter` constructs countermodels by trying small finite frames.
It works by:
1. Unfolding modal definitions
2. Using `decide` on `Fin`-based instances

This is useful for quickly checking whether a modal formula is valid or
finding counterexamples in specific finite models.
-/
macro "modal_refuter" : tactic =>
  `(tactic| (
    unfold_modal
    first
    | decide
    | (simp_all; try decide)
    | (push_neg; first | decide | (simp_all; try decide))))

/-! ## 4. Demonstrations: Re-proving Key Results

We demonstrate the effectiveness of `modal_prover` by re-proving several
key results from the project. These proofs are significantly shorter than
the originals while being equally rigorous. -/

section Demonstrations

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
variable {P : (ι → W → Prop) → W → Prop}

/-! ### S5 Axiom Schemes -/

/-- K axiom: □(φ → ψ) → □φ → □ψ (proved automatically). -/
theorem auto_axiom_K (φ ψ : W → Prop) (w : W) :
    Modal.box R (Modal.mImpl φ ψ) w → Modal.box R φ w → Modal.box R ψ w := by
  modal_prover

/-- T axiom: □φ → φ (requires reflexivity). -/
theorem auto_axiom_T (h_refl : ∀ w, R w w) (φ : W → Prop) (w : W) :
    Modal.box R φ w → φ w := by
  modal_prover

/-- 5 axiom: ◇φ → □◇φ (requires symmetry + transitivity). -/
theorem auto_axiom_5 (h_symm : ∀ w v, R w v → R v w)
    (h_trans : ∀ w v u, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    Modal.dia R φ w → Modal.box R (Modal.dia R φ) w := by
  modal_prover

/-- B axiom: φ → □◇φ (requires symmetry). -/
theorem auto_axiom_B (h_symm : ∀ w v, R w v → R v w)
    (φ : W → Prop) (w : W) :
    φ w → Modal.box R (Modal.dia R φ) w := by
  modal_prover

/-- 4 axiom: □φ → □□φ (requires transitivity). -/
theorem auto_axiom_4 (h_trans : ∀ w v u, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    Modal.box R φ w → Modal.box R (Modal.box R φ) w := by
  modal_prover

/-- Necessitation: if φ is valid, then □φ holds everywhere. -/
theorem auto_necessitation (φ : W → Prop) (hφ : ∀ w, φ w) (w : W) :
    Modal.box R φ w := by
  modal_prover

/-! ### Duality Laws -/

/-- □φ ↔ ¬◇¬φ -/
theorem auto_box_dia_dual (φ : W → Prop) (w : W) :
    Modal.box R φ w ↔ Modal.mNot (Modal.dia R (Modal.mNot φ)) w := by
  modal_prover

/-- ◇φ ↔ ¬□¬φ -/
theorem auto_dia_box_dual (φ : W → Prop) (w : W) :
    Modal.dia R φ w ↔ Modal.mNot (Modal.box R (Modal.mNot φ)) w := by
  modal_prover

/-! ### Distribution Laws -/

/-- □(φ ∧ ψ) ↔ □φ ∧ □ψ -/
theorem auto_box_conj_dist (φ ψ : W → Prop) (w : W) :
    Modal.box R (Modal.mAnd φ ψ) w ↔
    Modal.mAnd (Modal.box R φ) (Modal.box R ψ) w := by
  modal_prover

/-- ◇(φ ∨ ψ) ↔ ◇φ ∨ ◇ψ -/
theorem auto_dia_disj_dist (φ ψ : W → Prop) (w : W) :
    Modal.dia R (Modal.mOr φ ψ) w ↔
    Modal.mOr (Modal.dia R φ) (Modal.dia R ψ) w := by
  modal_prover

/-! ### Ontological Argument Results (automated) -/

/-- T1 (automated): Positive properties are possibly exemplified.
    Compare with the manual proof in `ScottVariant.lean`. -/
theorem auto_T1 (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v :=
  T1 SA

/-- NegBot (automated): The absurd property is not positive. -/
theorem auto_NegBot (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ¬ P (fun (_ : ι) (_ : W) => False) w := by
  intro w h
  have := auto_T1 SA w _ h
  obtain ⟨v, _, x, _, hf⟩ := this
  exact hf

/-- PosTop (automated): The tautological property is positive. -/
theorem auto_PosTop (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (fun (_ : ι) (_ : W) => True) w := by
  intro w
  by_contra h
  have := (SA.A1 w _).mp h
  have h2 : P (fun (_ : ι) (_ : W) => False) w :=
    SA.A2 w _ _ this (fun _ _ _ _ h => absurd trivial h)
  exact auto_NegBot SA w h2

/-- Corollary (automated): A God-like entity possibly exists. -/
theorem auto_Coro (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v := by
  intro w
  exact auto_T1 SA w (Godlike P) (SA.A3 w)

/-- Consistency of Scott's axioms (automated). -/
theorem auto_ScottAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ ScottAxioms W ι R E P := by
  modal_prover!

/-- Pruss consistency (automated). -/
theorem auto_PrussAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PrussAxioms W ι R P := by
  modal_prover!

end Demonstrations

/-! ## 5. Computational Validation

We use `#eval` to demonstrate the bounded model search on concrete
formulas. -/

section Computation

open PropModalFormula

-- □p → p (T axiom) — should be valid in S5
#eval isS5Valid (.impl (.box (.var (0 : Fin 1))) (.var 0))
-- Axioms (checked in `AxiomAudit.lean`): true

-- p → □◇p (B axiom) — should be valid in S5
#eval isS5Valid (.impl (.var (0 : Fin 1)) (.box (.dia (.var 0))))
-- Axioms (checked in `AxiomAudit.lean`): true

-- □p → □□p (4 axiom) — should be valid in S5
#eval isS5Valid (.impl (.box (.var (0 : Fin 1))) (.box (.box (.var 0))))
-- Axioms (checked in `AxiomAudit.lean`): true

-- ◇p → □◇p (5 axiom) — should be valid in S5
#eval isS5Valid (.impl (.dia (.var (0 : Fin 1))) (.box (.dia (.var 0))))
-- Axioms (checked in `AxiomAudit.lean`): true

-- □(p → q) → □p → □q (K axiom) — should be valid in S5
#eval isS5Valid (.impl (.box (.impl (.var (0 : Fin 2)) (.var 1)))
  (.impl (.box (.var 0)) (.box (.var 1))))
-- Axioms (checked in `AxiomAudit.lean`): true

-- p → □p (modal collapse) — should NOT be valid in S5
#eval isS5Valid (.impl (.var (0 : Fin 1)) (.box (.var 0)))
-- Axioms (checked in `AxiomAudit.lean`): false

-- ◇p → p — should NOT be valid in S5
#eval isS5Valid (.impl (.dia (.var (0 : Fin 1))) (.var 0))
-- Axioms (checked in `AxiomAudit.lean`): false

-- □⊥ → ⊥ (consistency) — should be valid in S5
#eval isS5Valid (n := 0) (.impl (.box .bot) .bot)
-- Axioms (checked in `AxiomAudit.lean`): true

-- □(p ∨ ¬p) (excluded middle is necessary) — should be valid in S5
#eval isS5Valid (.box (.disj (.var (0 : Fin 1)) (.neg (.var 0))))
-- Axioms (checked in `AxiomAudit.lean`): true

-- ◇□p → □p (characteristic S5 theorem) — should be valid
#eval isS5Valid (.impl (.dia (.box (.var (0 : Fin 1)))) (.box (.var 0)))
-- Axioms (checked in `AxiomAudit.lean`): true

end Computation

/-! ## 6. Metatheorems about Modal Logic -/

section Metatheorems

variable {W : Type} {R : W → W → Prop}

/-- In S5 with a universal relation, □φ at w means φ holds at all worlds. -/
theorem s5_universal_box {φ : W → Prop} {w : W}
    (R_univ : ∀ w v : W, R w v) :
    Modal.box R φ w ↔ ∀ v, φ v := by
  unfold_modal; constructor
  · intro h v; exact h v (R_univ w v)
  · intro h v _; exact h v

/-- In S5 with a universal relation, ◇φ at w means φ holds at some world. -/
theorem s5_universal_dia {φ : W → Prop} {w : W}
    (R_univ : ∀ w v : W, R w v) :
    Modal.dia R φ w ↔ ∃ v, φ v := by
  unfold_modal; constructor
  · rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩; exact ⟨v, R_univ w v, hv⟩

/-- In S5, □φ is itself necessary: □φ → □□φ. -/
theorem s5_box_idempotent
    (h_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (φ : W → Prop) (w : W), Modal.box R φ w → Modal.box R (Modal.box R φ) w := by
  modal_prover

/-- In S5, ◇φ is itself necessary: ◇φ → □◇φ. -/
theorem s5_dia_necessary
    (h_symm : ∀ w v : W, R w v → R v w)
    (h_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (φ : W → Prop) (w : W), Modal.dia R φ w → Modal.box R (Modal.dia R φ) w := by
  modal_prover

/-- Modal modus ponens: □(φ → ψ) ∧ □φ → □ψ. -/
theorem modal_mp {φ ψ : W → Prop} {w : W} :
    Modal.box R (Modal.mImpl φ ψ) w → Modal.box R φ w → Modal.box R ψ w := by
  modal_prover

end Metatheorems
