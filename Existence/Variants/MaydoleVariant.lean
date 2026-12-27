/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.HartshorneVariant

/-!
# Maydole's argument, Gödelised

This file formalizes a *Gödelised* reading of Robert Maydole's modal perfection
argument, in which Maydole's premises are replaced by Scott's axioms A1–A5 under
relabelling. It is kept as `MaydoleAxiomsGoedelised`. Maydole's own argument, with
his premises M1–M3 and supremity defined from a greater-than relation, is
`MaydoleMPA` in `MaydoleMPA.lean`, which also shows that the Gödelised reading is
strictly stronger than Maydole's. The source is:

  Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to
  Natural Theology*, ed. W. L. Craig & J. P. Moreland, pp. 553–592.

## Key Ideas

The Gödelised reading uses Maydole's language of *perfections* but Scott's axioms.
These are not Maydole's premises: Maydole's M1 is the conditional `P φ → ¬ P (¬φ)`,
his M3 concerns supremity rather than having all perfections, and he has no
counterpart of P4 or P5 (see `MaydoleMPA.lean`). The axioms of this reading are:

> (P1) A property is a perfection iff its negation is not a perfection.
> (P2) Perfections entail only perfections (closure under necessary entailment).
> (P3) The property of being supremely perfect (having all perfections) is itself
>       a perfection.
> (P4) Perfections are necessarily perfections.
> (P5) Necessary existence is a perfection.
> (P6) Supreme perfection is possibly exemplified.

The identification `Perfection = P` (positive property), `SupremelyPerfect = Godlike`
reveals that P1–P5 are exactly Scott's axioms A1–A5 under relabeling, while P6 is
an additional axiom that Scott *derives* as a corollary. This makes the two systems
logically equivalent — P6 is redundant in the presence of P1–P5.

## Main Results

- **Theorem T1** (`maydole_T1`): Perfections are possibly exemplified.
- **Theorem T2** (`maydole_T2`): Supreme perfection is an essence of any supremely
  perfect entity.
- **Theorem T3** (`maydole_T3`): `□(∃ᴱx. SupremelyPerfect x)` — Necessarily, a
  supremely perfect entity exists.
- **P6 Redundancy** (`maydole_P6_redundant`): P6 follows from P1–P5 alone.
- **Scott ↔ Maydole** (`maydole_iff_scott`): The two axiom systems are logically
  equivalent under the identification `Perfection = P`.
- **Consistency** (`MaydoleAxiomsGoedelised_consistent`): Maydole's axioms are satisfiable.
- **Modal Collapse** (`maydole_modal_collapse`): Modal collapse follows (as in Scott).
- **Maydole → Malcolm** (`maydole_implies_malcolm`): Maydole's axioms entail Malcolm's.
- **Maydole → Hartshorne** (`maydole_implies_hartshorne`): Maydole's axioms entail
  Hartshorne's.

## References

- Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to
  Natural Theology*, ed. W. L. Craig & J. P. Moreland, pp. 553–592.
- Scott, D. (c. 1972). Unpublished notes on the ontological argument.
- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of
  the ontological argument." *Monatshefte für Mathematik*.
-/

open Modal

/-! ## Definitions -/

/-- **Supremely Perfect**: An entity x is supremely perfect at world w if it possesses
    all perfections at that world. This is exactly `Godlike` (from `ScottVariant.lean`)
    under the identification `Perfection = P` (positive property).

    Maydole's terminology: "A being is *supremely perfect* if and only if it has every
    perfection." -/
def SupremelyPerfect {W ι : Type} (Perfection : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ, Perfection φ w → φ x w

/-! ## Maydole's Axiom System -/

/-- **Maydole's axiom system** for the Modal Perfection Argument.

    The system consists of S5 frame conditions together with six axioms about
    perfections. Under the identification `Perfection = P` (positive property),
    axioms P1–P5 correspond exactly to Scott's A1–A5, while P6 (possible
    exemplification of supreme perfection) is an additional axiom that Scott
    *derives* as a corollary of A1–A3.

    **Philosophical significance:** Maydole explicitly assumes P6, treating it
    as a substantive philosophical premise (analogous to Leibniz's compossibility
    premise), whereas Gödel and Scott derive it from their axioms about positive
    properties. This makes the logical structure more transparent at the cost of
    making the axiom system redundant: P6 follows from P1–P5. -/
structure MaydoleAxiomsGoedelised (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (Perfection : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom P1 (Perfection Dichotomy)**: A property is a non-perfection iff its
      negation is a perfection. Equivalently, every property is either a perfection
      or its negation is. This corresponds to Scott's A1. -/
  P1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
  /-- **Axiom P2 (Closure)**: Perfections are closed under necessary entailment.
      If φ is a perfection and φ necessarily entails ψ (for existing entities),
      then ψ is a perfection. This corresponds to Scott's A2. -/
  P2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w
  /-- **Axiom P3 (Supreme Perfection is a Perfection)**: The property of being
      supremely perfect — having all perfections — is itself a perfection.
      This corresponds to Scott's A3. -/
  P3 : ∀ w : W, Perfection (SupremelyPerfect Perfection) w
  /-- **Axiom P4 (Necessary Perfection)**: Perfections are necessarily perfections.
      If a property is a perfection at a world, it is a perfection at every accessible
      world. This corresponds to Scott's A4. -/
  P4 : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v
  /-- **Axiom P5 (Necessary Existence)**: Necessary existence (in the sense of
      Scott/Gödel) is a perfection. This corresponds to Scott's A5. -/
  P5 : ∀ w : W, Perfection (NecExistence R E) w
  /-- **Axiom P6 (Possible Exemplification)**: Supreme perfection is possibly
      exemplified — there is an accessible world containing a supremely perfect entity.
      This axiom is *redundant* given P1–P5 (it follows from them as a theorem), but
      Maydole includes it as an explicit premise to make the argument's structure more
      transparent. -/
  P6 : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ SupremelyPerfect Perfection x v

/-! ## Definitional Equivalence with Scott -/

/-- `SupremelyPerfect Perfection` is definitionally equal to `Godlike Perfection`.
    Both are `fun x w => ∀ φ, Perfection φ w → φ x w`. -/
theorem supremely_perfect_eq_godlike {W ι : Type}
    (Perfection : (ι → W → Prop) → W → Prop) :
    SupremelyPerfect Perfection = Godlike Perfection := by
  rfl

/-! ## Conversion to Scott's Axiom System -/

/-- Convert Maydole's axioms to Scott's axioms. Since P1–P5 are exactly A1–A5
    under the identification `Perfection = P`, this is immediate. -/
def MaydoleAxiomsGoedelised.toScott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) : ScottAxioms W ι R E Perfection :=
  { R_refl := MA.R_refl
    R_symm := MA.R_symm
    R_trans := MA.R_trans
    A1 := MA.P1
    A2 := MA.P2
    A3 := by convert MA.P3
    A4 := MA.P4
    A5 := MA.P5 }

/-! ## Main Theorems -/

/--
**Theorem T1**: Perfections are possibly exemplified.

Any property that is a perfection is exemplified in some accessible world.
This follows from P1 and P2 (corresponding to Scott's T1).
-/
theorem maydole_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    Perfection φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  exact T1 MA.toScott

/-
**Corollary**: A supremely perfect entity possibly exists.

This is P6 derived from P1–P3 alone (without assuming P6 as an axiom), showing
that Maydole's P6 is redundant.
-/
theorem maydole_P6_redundant {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (_R_refl : ∀ w : W, R w w) (_R_symm : ∀ w v : W, R w v → R v w)
    (_R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (P1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w))
    (P2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (P3 : ∀ w : W, Perfection (SupremelyPerfect Perfection) w) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  intro w
  by_contra h_contra
  push_neg at h_contra
  have h_empty : ∀ v, R w v → ¬∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
    exact fun v hv => by push_neg; exact h_contra v hv;
  have h_perfect : Perfection (fun _ _ => False) w := by
    exact P2 _ _ _ ( P3 _ ) fun v hv y hy hy' => False.elim <| h_empty v hv ⟨ y, hy, hy' ⟩
  have h_perfect_top : Perfection (fun _ _ => True) w := by
    exact P2 _ _ _ h_perfect (fun _ _ _ _ h => absurd h id)
  have h_contradiction : ¬Perfection (fun _ _ => True) w := by
    specialize P1 w ( fun _ _ => False ) ; aesop;
  exact h_contradiction h_perfect_top

/-
**Theorem T2**: Supreme perfection is an essence of any supremely perfect entity.

If x is supremely perfect, then `SupremelyPerfect Perfection` is an essential
property of x (in the sense of Scott/Gödel's essence definition). This follows
from P1 and P4 (corresponding to Scott's T2).
-/
theorem maydole_T2 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, ∀ x : ι,
    SupremelyPerfect Perfection x w →
    Essence R E (SupremelyPerfect Perfection) x w := by
  convert T2 _;
  exact MaydoleAxiomsGoedelised.toScott MA

/-
**Theorem T3 (Main Theorem)**: Necessarily, a supremely perfect entity exists.

This is the culmination of Maydole's Modal Perfection Argument:
from axioms P1–P6 (or equivalently P1–P5, since P6 is derivable),
we derive that in every accessible world, there exists a supremely perfect entity.

The proof proceeds via the equivalence with Scott's axiom system.
-/
theorem maydole_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  convert T3 MA.toScott

/-! ## Consistency -/

/-! ## Modal Collapse -/

/--
**Modal Collapse**: Maydole's axioms entail modal collapse (`φ → □φ`).

Since Maydole's axioms are equivalent to Scott's (which entail modal collapse),
Maydole's system suffers from the same philosophical objection: every truth is a
necessary truth, collapsing the distinction between contingent and necessary truths.

This is an important negative result: unlike Malcolm's and Hartshorne's systems,
Maydole's stronger axioms force modal trivialism.
-/
theorem maydole_modal_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  exact ModalCollapse MA.toScott

/-! ## Monotheism -/

/-
**Monotheism**: Any two supremely perfect entities in the same world share all
properties. This is a direct consequence of the equivalence with Scott's system.
-/
theorem maydole_monotheism {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ (x y : ι) (w : W),
    SupremelyPerfect Perfection x w → SupremelyPerfect Perfection y w →
    ∀ φ : ι → W → Prop, (φ x w ↔ φ y w) := by
  -- Apply the monotheism theorem from Scott's axioms to conclude the proof.
  apply Monotheism (MaydoleAxiomsGoedelised.toScott MA)

/-! ## Equivalence with Scott -/

/-
**Scott implies Maydole**: Scott's axioms entail Maydole's axioms. The only
non-trivial step is deriving P6 (possible exemplification of supreme perfection),
which follows from Scott's Corollary (a God-like entity possibly exists).
-/
theorem scott_implies_maydole {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    MaydoleAxiomsGoedelised W ι R E P := by
  cases SA;
  constructor;
  any_goals tauto;
  convert Coro _;
  constructor <;> assumption

/--
**Maydole implies Scott**: Maydole's axioms entail Scott's axioms. This is
immediate since P1–P5 are exactly A1–A5 under the identification
`Perfection = P`, `SupremelyPerfect = Godlike`.
-/
theorem maydole_implies_scott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ScottAxioms W ι R E Perfection :=
  MA.toScott

/--
**Scott ↔ Maydole**: The two axiom systems are logically equivalent under the
identification `Perfection = P`. This is the central metatheoretic result of this
file: Maydole's "Modal Perfection Argument" is, formally, the same argument as
Scott's variant with P6 added as a (redundant) explicit premise.

**Philosophical significance**: This equivalence shows that the choice between
"positive property" (Gödel/Scott) and "perfection" (Maydole) language is purely
terminological — the underlying logical content is identical.
-/
theorem maydole_iff_scott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} :
    MaydoleAxiomsGoedelised W ι R E P ↔ ScottAxioms W ι R E P :=
  ⟨fun MA => MA.toScott, scott_implies_maydole⟩

/-- **Consistency**: the Gödelised axioms are satisfiable, in the one-world model of
    Scott's axioms. -/
theorem MaydoleAxiomsGoedelised_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perfection : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ MaydoleAxiomsGoedelised W ι R E Perfection := by
  obtain ⟨W, ι, R, E, P, hW, hι, h⟩ := ScottAxioms_consistent
  exact ⟨W, ι, R, E, P, hW, hι, maydole_iff_scott.mpr h⟩

/-! ## Relationships with Other Variants -/

/-
**Maydole implies Malcolm**: Maydole's axioms entail Malcolm's axioms when
the God-predicate G is taken to be `SupremelyPerfect Perfection`. Since Maydole's
T3 gives necessary existence of a supremely perfect entity, both of Malcolm's
axioms (M1 and M2) follow.
-/
theorem maydole_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    MalcolmAxioms W ι R E (SupremelyPerfect Perfection) := by
  convert hartshorne_implies_malcolm _;
  constructor;
  · exact MA.R_refl;
  · exact MA.R_symm;
  · exact MA.R_trans;
  · exact fun w a v a_1 => maydole_T3 MA w v a_1;
  · exact fun w => MA.P6 w

/--
**Maydole implies Hartshorne**: Maydole's axioms entail Hartshorne's axioms when
the God-predicate G is taken to be `SupremelyPerfect Perfection`. This follows
from the equivalence between Hartshorne and Malcolm plus Maydole → Malcolm.
-/
theorem maydole_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    HartshorneAxioms W ι R E (SupremelyPerfect Perfection) :=
  malcolm_implies_hartshorne (maydole_implies_malcolm MA)

/-
**Maydole implies Plantinga**: Maydole's axioms entail Plantinga's axioms when
the maximal excellence predicate is taken to be `SupremelyPerfect Perfection`
(which equals `Godlike Perfection`). This follows from the equivalence with
Scott, since Scott implies Plantinga.
-/
theorem maydole_implies_plantinga {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    PlantingaAxioms W ι R E (SupremelyPerfect Perfection) := by
  -- Apply the Plantinga axioms to the Godlike Perfection predicate.
  apply scott_implies_plantinga; exact MA.toScott

/-! ## Negative Property Results -/

/--
**The absurd property is not a perfection**: Under Maydole's axioms, the property
`λx.⊥` (which no entity satisfies) is not a perfection.
-/
theorem maydole_neg_bot {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, ¬ Perfection (fun (_ : ι) (_ : W) => False) w := by
  exact NegBot MA.toScott

/--
**The tautological property is a perfection**: Under Maydole's axioms, the property
`λx.⊤` (which every entity satisfies) is a perfection.
-/
theorem maydole_pos_top {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, Perfection (fun (_ : ι) (_ : W) => True) w := by
  exact PosTop MA.toScott

/-! ## Supremely Perfect Entities are Necessary Beings -/

/--
**Necessary existence**: Under Maydole's axioms, every supremely perfect entity
has necessary existence in the sense that it exists in all accessible worlds.
-/
theorem maydole_god_necessary {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  exact maydole_T3 MA
