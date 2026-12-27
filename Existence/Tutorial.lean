/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Infrastructure.ModalProver

/-!
# Tutorial: Formalizing a New Ontological Argument Variant

This file is a **step-by-step tutorial** showing how to use the project's modal
logic framework to formalize a new variant of the ontological argument. It walks
through the canonical structure of a variant file using a simplified, pedagogical
example.

## Who This Is For

- Researchers wanting to formalize additional ontological arguments (e.g., Duns
  Scotus, Leibniz's later arguments, contemporary variants).
- Students learning about modal logic formalization in Lean 4.
- Anyone extending the project with new variants or related arguments.

## Prerequisites

Familiarity with:
- Basic Lean 4 syntax (structures, theorems, tactics).
- S5 modal logic (□, ◇, possible worlds, accessibility).
- The ontological argument (at least one variant).

## The Tutorial Variant

We formalize a **minimal pedagogical variant** loosely inspired by Malcolm (1960):

> (T1) God's existence is either impossible or necessary.
> (T2) God's existence is possible.
> ∴ God necessarily exists.

This is intentionally simple — real variants require more nuanced axiom systems.
The goal is to demonstrate the *workflow*, not to contribute a novel formalization.

## Outline

1. Define the axiom system as a Lean `structure`.
2. State and prove the main theorem.
3. Prove consistency via an explicit model.
4. Investigate metatheoretic properties (e.g., modal collapse).
5. Connect to existing variants.
-/

open Modal

/-! ## Step 1: Define the Axiom System

Every variant defines its axioms as a Lean `structure`. This bundles S5 frame
conditions with the variant-specific ontological axioms.

**Key pattern:** Include S5 properties (`R_refl`, `R_symm`, `R_trans`) and an
existence predicate `E` for actualist quantification. Then add your variant's
specific axioms as additional fields. -/

/-- **TutorialAxioms**: A minimal axiom system for the tutorial variant.

    The system consists of:
    - S5 frame conditions (reflexive, symmetric, transitive accessibility)
    - An existence predicate `E` for free logic
    - A God-predicate `G` for identifying God-like entities
    - **Axiom T1**: God's existence is either impossible or necessary in each world
    - **Axiom T2**: God's existence is possible (there is always an accessible world
      with a God-like entity) -/
structure TutorialAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (G : ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom T1 (Impossible or Necessary)**: In every world, either no accessible
      world contains a God-like entity, or every accessible world does. -/
  T1 : ∀ w : W, (∀ v, R w v → ¬ ∃ x, E x v ∧ G x v) ∨
               (∀ v, R w v → ∃ x, E x v ∧ G x v)
  /-- **Axiom T2 (Possibility)**: God's existence is possible — from every world,
      some accessible world contains a God-like entity. -/
  T2 : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ G x v

/-! ## Step 2: State and Prove the Main Theorem

The main theorem should show that the axioms entail the desired conclusion.
Use `modal_prover` when possible, or unfold modal definitions manually.

**Tip:** The `unfold_modal` tactic reduces modal goals to plain quantifier goals,
which can then be solved by `tauto`, `aesop`, or manual reasoning. -/

/-- **Main Theorem**: Under the tutorial axioms, God necessarily exists.
    That is, in every world, every accessible world contains a God-like entity. -/
theorem tutorial_main (TA : TutorialAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w
  -- From T1, either God's existence is impossible or necessary at w
  obtain h | h := TA.T1 w
  · -- Impossible case: contradicts T2 (possibility)
    exfalso
    obtain ⟨v, hv, hx⟩ := TA.T2 w
    exact h v hv hx
  · -- Necessary case: exactly what we need
    exact h

/-- **Corollary**: God exists in the actual world (using reflexivity). -/
theorem tutorial_actual_existence (TA : TutorialAxioms W ι R E G) :
    ∀ w : W, ∃ x, E x w ∧ G x w := by
  intro w
  exact tutorial_main TA w w (TA.R_refl w)

/-! ## Step 3: Prove Consistency

Consistency proofs construct an explicit model satisfying all axioms. Use minimal
types (`Unit`, `PEmpty`, `Fin n`) for worlds and individuals.

**Key pattern:** Use `⟨..., ?_⟩` or `refine` to build the structure, then solve
each field with `tauto`, `simp`, or explicit construction. -/

/-- **Consistency**: The tutorial axioms are satisfiable.
    Model: one world, one individual, everything exists and is God-like. -/
theorem TutorialAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    TutorialAxioms W ι R E G := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun _ _ => True, ?_⟩
  exact {
    R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    T1 := fun _ => Or.inr (fun _ _ => ⟨(), trivial, trivial⟩)
    T2 := fun w => ⟨w, trivial, (), trivial, trivial⟩
  }

/-! ## Step 4: Investigate Metatheoretic Properties

Common metatheoretic questions to answer for each variant:
- **Modal collapse**: Does the variant entail `φ → □φ` for all φ?
- **Independence**: Are the axioms independent of each other?
- **Constructivity**: Does the main theorem require classical logic?

**Key pattern for negative results:** Construct a countermodel — a structure
satisfying the axioms but *not* the property in question. Use `Fin n`-based
types so `decide` can verify everything automatically. -/

/-- **No Modal Collapse**: The tutorial axioms do not entail modal collapse.
    Countermodel: two worlds with a proposition true in one but not the other. -/
theorem tutorial_no_modal_collapse :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      TutorialAxioms W ι R E G →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  intro h
  -- Build a countermodel with two worlds
  let E : Unit → Fin 2 → Prop := fun _ _ => True
  let G : Unit → Fin 2 → Prop := fun _ _ => True
  have : ∀ (φ : Fin 2 → Prop) (w : Fin 2), φ w → ∀ v, (fun (_ _ : Fin 2) => True) w v → φ v := by
    apply h (E := E) (G := G)
    exact {
      R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      T1 := fun _ => Or.inr (fun _ _ => ⟨(), trivial, trivial⟩)
      T2 := fun w => ⟨w, trivial, ⟨(), trivial, trivial⟩⟩
    }
  -- Use a proposition that distinguishes the two worlds
  have h2 := this (fun w => w = 0) 0 rfl 1 trivial
  simp at h2

/-! ## Step 5: Connect to Existing Variants

For integration with the project, show how your variant relates to others.
Common patterns:
- **A → B**: Construct B's axioms from A's axioms.
- **A ↛ B**: Countermodel satisfying A but not B.

Here we show that Scott's axioms entail the tutorial axioms (the tutorial variant
is weaker than Scott). -/

/-- **Scott → Tutorial**: Scott's axioms entail the tutorial axioms.
    This follows because Scott's axioms entail necessary existence of a God-like
    entity, which gives both T1 and T2. -/
theorem scott_implies_tutorial (SA : ScottAxioms W ι R E P) :
    TutorialAxioms W ι R E (Godlike P) where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  T1 := by
    intro w
    right
    exact fun v hv => T3 SA w v hv
  T2 := by
    intro w
    have ⟨v, hv, hx⟩ := T1 SA w (Godlike P) (SA.A3 w)
    exact ⟨v, hv, hx⟩

/-! ## Additional Tips

### Using `modal_prover`

The `modal_prover` tactic automates many modal logic proofs. It works by:
1. Unfolding all modal definitions (`box`, `dia`, `mNot`, etc.)
2. Trying `tauto`, `aesop`, and `simp_all` in sequence

It's most effective for propositional modal logic goals and simple first-order
goals. For complex goals involving specific axiom structures, you may need
manual proof construction.

### Using `modal_refuter`

The `modal_refuter` tactic helps construct countermodels over finite frames
using `decide`. It's useful for independence results and non-entailment proofs.

### File Organization

When creating a real variant file, follow this structure:
1. Module docstring (historical context, key ideas, main results, references)
2. Axiom structure (extending S5 properties)
3. Core definitions (variant-specific predicates)
4. Main theorems (T1, T2, … with docstrings)
5. Consistency proof (explicit model)
6. Independence / modal-strength results
7. Comparison lemmas linking to other variants

See `MalcolmVariant.lean` or `HartshorneVariant.lean` for clean examples
of this pattern.

### Connecting to Mathlib

For results that connect to standard mathematics (e.g., filter theory,
order theory), import the relevant Mathlib modules. See
`UltrafilterResults.lean` for an example connecting Scott's positive
properties to Mathlib's `Ultrafilter` API.
-/
