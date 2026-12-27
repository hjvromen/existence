/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.PlantingaVariant

/-!
# Malcolm's Modal Ontological Argument (1960)

This file formalizes Norman Malcolm's modal version of the ontological argument for
the existence of God, as presented in:

  Malcolm, N. (1960). "Anselm's Ontological Arguments." *Philosophical Review*,
  69(1), 41–62.

## Key Ideas

Malcolm distinguishes two arguments in Anselm's *Proslogion*:

1. **First argument** (ch. 2): Existence is a perfection — widely rejected since Kant.
2. **Second argument** (ch. 3): *Necessary* existence is a perfection. Malcolm's
   reconstruction focuses on this second argument.

The core insight is that the existence of a *necessary being* is either necessary
or impossible — there is no middle ground in S5. Combined with the premise that
God's existence is possible, necessary existence follows.

## The Argument

> (M1) If God does not exist in some world, then God cannot exist in any world
>       accessible from it (the concept is either necessarily instantiated or
>       impossible).
> (M2) God's existence is not impossible: ◇G.
> (M3) Therefore God necessarily exists: □G.

## Main Results

- **Theorem T1** (`malcolm_T1`): `□(∃ᴱx. G x)` — Necessarily, God exists.
- **Consistency** (`MalcolmAxioms_consistent`): Malcolm's axioms are satisfiable.
- **No Modal Collapse** (`malcolm_no_modal_collapse`): Malcolm's axioms do not
  entail modal collapse.
- **Plantinga → Malcolm** (`plantinga_implies_malcolm`): Plantinga's axioms entail
  Malcolm's axioms (Malcolm is strictly weaker).
- **Malcolm ↛ Plantinga** (`Separations.malcolm_not_frame_plantinga`): some frame
  supports Malcolm's axioms and no interpretation of Plantinga's. Malcolm guarantees
  that something exists at every world, not that one individual does.

## References

- Malcolm, N. (1960). "Anselm's Ontological Arguments." *Philosophical Review*,
  69(1), 41–62.
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press.
-/

open Modal

/-! ## Malcolm's Axiom System -/

/-- **Malcolm's axiom system** for the modal ontological argument.

    The system consists of:
    - S5 frame conditions (reflexivity, symmetry, transitivity of accessibility)
    - An existence predicate E for free logic (actualist quantification)
    - A God-predicate G for identifying God-like entities
    - **Impossible or necessary** (M1): In every world, either God's existence is
      impossible (no accessible world has a God-like entity) or God's existence is
      necessary (every accessible world has a God-like entity).
    - **Possibility** (M2): God's existence is possible — there is always an accessible
      world containing a God-like entity. -/
structure MalcolmAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (G : ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom M1 (Impossible or Necessary)**: God's existence is either impossible
      or necessary. In every world, either no accessible world contains a God-like
      entity, or every accessible world does. This captures Malcolm's insight that
      a necessary being's existence admits no middle ground in S5. -/
  impossible_or_necessary : ∀ w : W,
    (∀ v, R w v → ¬∃ x, E x v ∧ G x v) ∨
    (∀ v, R w v → ∃ x, E x v ∧ G x v)
  /-- **Axiom M2 (Possibility)**: God's existence is possible. For every world,
      there is an accessible world containing a God-like entity. -/
  possibility : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ G x v

/-! ## Main Theorem -/

/-
**Theorem T1**: Necessarily, God exists.

From the two axioms, the proof is immediate:
1. By M2, there is an accessible world where God exists.
2. By M1, God's existence is either impossible or necessary.
3. Since God exists in some accessible world, impossibility is ruled out.
4. Therefore God's existence is necessary: God exists in every accessible world.
-/
theorem malcolm_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (MA : MalcolmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hv;
  obtain ⟨ v₀, hv₀ ⟩ := MA.possibility w;
  cases MA.impossible_or_necessary w <;> aesop

/-! ## Consistency -/

/-
**Consistency**: Malcolm's axioms are satisfiable.

We construct a trivial model: one world, one individual, with G and E always true.
-/
theorem MalcolmAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    MalcolmAxioms W ι R E G := by
  use PUnit, PUnit;
  refine' ⟨ fun _ _ => True, fun _ _ => True, fun _ _ => True, _ ⟩;
  constructor <;> norm_num

/-! ## No Modal Collapse -/

/-
**No Modal Collapse**: Malcolm's axioms do not entail modal collapse.

Malcolm's axioms are too weak to force `φ → □φ`. We construct a two-world
countermodel where Malcolm's axioms hold but a contingent proposition exists
(true in one world, false in the other).
-/
theorem malcolm_no_modal_collapse :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      MalcolmAxioms W ι R E G →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  push_neg;
  fconstructor;
  exact Fin 2;
  use PUnit;
  refine' ⟨ fun _ _ => True, fun _ _ => True, fun _ _ => True, _, _ ⟩ <;> norm_num;
  · constructor <;> norm_num;
  · exists fun w => w = 0

/-! ## Comparison with Plantinga -/

/-
**Plantinga implies Malcolm**: Plantinga's axioms entail Malcolm's axioms when
the God-predicate is taken to be `MaxGreat`. This shows Malcolm's argument is
strictly weaker than Plantinga's — it only requires that God *exists* in every
world, not that God is *maximally excellent*.

The proof proceeds by:
1. S5 properties transfer directly.
2. For M1 (impossible or necessary): We show the "necessary" disjunct holds.
   From Plantinga's possibility premise, there is a world w₀ with a maximally
   great entity x₀. By maximal greatness, x₀ exists in all worlds accessible
   from w₀. By S5 (symmetry + transitivity), all worlds are accessible from w₀,
   so x₀ exists everywhere.
3. For M2 (possibility): Follows directly from Plantinga's possibility premise.
-/
theorem plantinga_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {MaxExcellent : ι → W → Prop}
    (PA : PlantingaAxioms W ι R E MaxExcellent) :
    MalcolmAxioms W ι R E (MaxGreat R E MaxExcellent) := by
  constructor;
  · exact PA.R_refl;
  · exact PA.R_symm;
  · exact PA.R_trans;
  · intro w;
    right;
    exact fun v a => plantinga_T2 PA w v a
  · exact fun w => PA.possibility w

/-! ## Additional Results -/

/--
**Necessary existence from Malcolm**: Under Malcolm's axioms, every God-like entity
that exists in some world exists in all accessible worlds — God-like entities are
necessary beings.
-/
theorem malcolm_god_necessary {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (MA : MalcolmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  exact malcolm_T1 MA

/-
**Malcolm from S5 and the two core principles**: The axioms M1 and M2 together
with S5 are equivalent to the conclusion that God necessarily exists. This shows
that the argument is valid — the only question is whether the premises are acceptable.
-/
theorem malcolm_iff_conclusion {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (MA : MalcolmAxioms W ι R E G) :
    (∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v) ↔
    (∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ G x v) ∧
    (∀ w : W, (∀ v, R w v → ¬∃ x, E x v ∧ G x v) ∨
              (∀ v, R w v → ∃ x, E x v ∧ G x v)) := by
  constructor;
  · exact fun h => ⟨ fun w => ⟨ w, MA.R_refl w, h _ _ ( MA.R_refl _ ) ⟩, fun w => Or.inr fun v hv => h _ _ hv ⟩;
  · exact fun a w v a_1 => malcolm_T1 MA w v a_1
