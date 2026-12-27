/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.MaydoleVariant

/-!
# Anselm's Ontological Argument — Proslogion (1078)

This file formalizes the ontological argument of St. Anselm of Canterbury, as
presented in:

  Anselm of Canterbury (1078). *Proslogion*, Chapters II–III.

This is the **original** ontological argument — the historical source from which all
subsequent variants descend. Malcolm (1960) and Hartshorne (1962) explicitly present
their modal arguments as reconstructions of Anselm's reasoning. Our formalization
provides both Anselm's conceptual apparatus (the notion of "that than which nothing
greater can be conceived") and a modal reconstruction in S5, then establishes the
formal relationship to Malcolm and Hartshorne.

## Historical Context

Anselm's *Proslogion* contains two distinguishable arguments:

### Proslogion II — Existence in Reality

> "The fool has said in his heart, there is no God." But even the fool understands
> the concept of "that than which nothing greater can be conceived" (aliquid quo
> nihil maius cogitari possit). If such a being existed only in the understanding
> and not in reality, then something greater could be conceived (one that also
> exists in reality). This contradicts the definition; therefore, that than which
> nothing greater can be conceived exists in reality.

### Proslogion III — Necessary Existence

> Something that cannot be conceived not to exist is greater than something that
> can be conceived not to exist. Therefore, if "that than which nothing greater
> can be conceived" could be conceived not to exist, it would not be that than
> which nothing greater can be conceived — a contradiction. Hence it cannot even
> be conceived not to exist, i.e., it exists necessarily.

## Modal Reconstruction

Following the standard approach in philosophical logic, we reconstruct Anselm's
arguments in S5 modal logic:

- **"Exists in the understanding"** = **is conceivable** = `◇(∃x. E x ∧ G x)`,
  where `G` is the predicate "is that than which nothing greater can be conceived."
- **"Exists in reality"** = `∃x. E x w ∧ G x w` at the actual world `w`.
- **"Cannot be conceived not to exist"** = **exists necessarily** =
  `□(∃x. E x ∧ G x)`.

The key axioms capture Anselm's two insights:
- **A1 (Conceivability)**: TTWNGCBC is conceivable — it exists in some possible world.
  This corresponds to Proslogion II's premise that even the fool has the concept.
- **A2 (Greatness requires necessity)**: If TTWNGCBC exists at a world, it exists at
  every accessible world. This captures Proslogion III's argument that necessary
  existence is greater than contingent existence, so TTWNGCBC must exist necessarily.

## Main Results

- **Theorem P2** (`anselm_proslogion_II`): `∃x. E x w ∧ G x w` — TTWNGCBC exists
  in reality (at the actual world). This is Proslogion II's conclusion.
- **Theorem P3** (`anselm_proslogion_III`): `□(∃ᴱx. G x)` — TTWNGCBC necessarily
  exists. This is Proslogion III's conclusion.
- **Equivalence with Hartshorne** (`anselm_iff_hartshorne`): Anselm's axiom system
  is logically equivalent to Hartshorne's.
- **Equivalence with Malcolm** (`anselm_iff_malcolm`): Anselm's axiom system is
  logically equivalent to Malcolm's (via Hartshorne).
- **Consistency** (`AnselmAxioms_consistent`): Anselm's axioms are satisfiable.
- **No Modal Collapse** (`anselm_no_modal_collapse`): Anselm's axioms do not entail
  modal collapse.
- **Plantinga → Anselm** (`plantinga_implies_anselm`): Plantinga's axioms entail
  Anselm's.
- **Anselm ↛ Plantinga** (`Separations.anselm_not_frame_plantinga`): some frame
  supports Anselm's axioms and no interpretation of Plantinga's (no necessary being).
- **Scott → Anselm** (`scott_implies_anselm`): Scott's axioms entail Anselm's.
- **Anselm ↛ Scott** (`Separations.anselm_not_frame_scott`): some frame supports
  Anselm's axioms and no interpretation of Scott's (no modal collapse).
- **Constructive P3** (`constructive_anselm_proslogion_III`): Proslogion III is
  provable without classical logic.

## Gaunilo's Objection

Gaunilo of Marmoutiers (1078) objected that Anselm's reasoning could equally prove
the existence of a "perfect island." We formalize and analyze this objection:
the parody argument is structurally valid (the modal logic is the same), but its
conceivability premise is philosophically unmotivated — there is no reason to think
a "greatest conceivable island" is even coherent.

## References

- Anselm of Canterbury (1078). *Proslogion*. Chapters II–III.
- Gaunilo of Marmoutiers (1078). "On Behalf of the Fool" (*Pro Insipiente*).
- Malcolm, N. (1960). "Anselm's Ontological Arguments." *Philosophical Review*,
  69(1), 41–62.
- Hartshorne, C. (1965). *Anselm's Discovery*. La Salle, IL: Open Court.
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press.
-/

open Modal

/-! ## Anselm's Axiom System -/

/-- **Anselm's axiom system** for the ontological argument from the *Proslogion*.

    The predicate `G` represents "is that than which nothing greater can be
    conceived" (TTWNGCBC). The axioms capture the two core Anselmian insights:

    - **A1 (Conceivability)**: TTWNGCBC is conceivable — even the fool understands
      the concept, so it exists in some possible world.
    - **A2 (Greatness requires necessity)**: If TTWNGCBC exists at a world, it
      exists at every accessible world. Necessary existence is a greatness-making
      property; a being that could fail to exist would not be TTWNGCBC.

    These axioms are a direct modal translation of Proslogion II–III. The S5
    frame conditions ensure that the accessibility relation is an equivalence
    relation, giving us the full strength of `◇□φ → □φ`. -/
structure AnselmAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (G : ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom A1 (Conceivability)**: TTWNGCBC is conceivable. Even the fool has
      the concept of "that than which nothing greater can be conceived" in the
      understanding. In modal terms: it is possible that such a being exists.
      This corresponds to Proslogion II's initial premise. -/
  A1_conceivability : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ G x v
  /-- **Axiom A2 (Greatness Requires Necessity)**: If TTWNGCBC exists at a world,
      then it exists at every accessible world. This captures Proslogion III's
      argument: something that cannot be conceived not to exist is greater than
      something that can be conceived not to exist. Therefore TTWNGCBC, if it
      exists, cannot be conceived not to exist — it exists necessarily.

      Equivalently: TTWNGCBC's existence is not contingent. A being whose
      existence could fail in some world would be less than one whose existence
      is necessary, contradicting the definition of TTWNGCBC. -/
  A2_necessary_if_exists : ∀ w : W,
    (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v

/-! ## Main Theorems -/

/-! ### Proslogion II: Existence in Reality -/

/--
**Proslogion II**: TTWNGCBC exists in reality (at the actual world).

The proof reconstructs Anselm's reductio:
1. By A1, TTWNGCBC is conceivable: it exists in some accessible world v₀.
2. By A2, from v₀, TTWNGCBC exists in every world accessible from v₀.
3. By S5 (symmetry + transitivity), the actual world w is accessible from v₀.
4. Therefore TTWNGCBC exists at w.
-/
theorem anselm_proslogion_II {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∃ x, E x w ∧ G x w := by
  intro w
  obtain ⟨v₀, hv₀R, hv₀G⟩ := AA.A1_conceivability w
  exact AA.A2_necessary_if_exists v₀ hv₀G w (AA.R_symm w v₀ hv₀R)

/-! ### Proslogion III: Necessary Existence -/

/--
**Proslogion III**: TTWNGCBC necessarily exists — it exists in every accessible world.

The proof extends Proslogion II to all accessible worlds:
1. By A1, TTWNGCBC is conceivable at w: it exists at some v₀ accessible from w.
2. By A2, from v₀, TTWNGCBC exists at every world accessible from v₀.
3. For any target world v with R w v, by S5 (symmetry of R w v₀ gives R v₀ w,
   transitivity of R v₀ w and R w v gives R v₀ v), so TTWNGCBC exists at v.

This is the full modal force of Anselm's argument: not merely that God exists,
but that God *necessarily* exists — God cannot even be conceived not to exist.
-/
theorem anselm_proslogion_III {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hv
  obtain ⟨v₀, hv₀R, hv₀G⟩ := AA.A1_conceivability w
  exact AA.A2_necessary_if_exists v₀ hv₀G v (AA.R_trans v₀ w v (AA.R_symm w v₀ hv₀R) hv)

/-! ## Consistency -/

/--
**Consistency**: Anselm's axioms are satisfiable.

We construct a model with one world and one entity where G and E are always true.
This demonstrates that the axiom system is non-trivially consistent.
-/
theorem AnselmAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    AnselmAxioms W ι R E G := by
  use PUnit, PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True
  exact {
    R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    A1_conceivability := fun _ => ⟨(), trivial, (), trivial, trivial⟩
    A2_necessary_if_exists := fun _ _ _ _ => ⟨(), trivial, trivial⟩
  }

/-! ## No Modal Collapse -/

/--
**No Modal Collapse**: Anselm's axioms do not entail modal collapse (`φ → □φ`).

Like Malcolm and Hartshorne, Anselm's axioms are too weak to force every truth
to be a necessary truth. We construct a two-world countermodel where the axioms
hold but a contingent proposition exists (true in one world, false in the other).
-/
theorem anselm_no_modal_collapse :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      AnselmAxioms W ι R E G →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  push_neg
  refine ⟨Bool, PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True, ?_, ?_⟩
  · exact {
      R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      A1_conceivability := fun _ => ⟨true, trivial, (), trivial, trivial⟩
      A2_necessary_if_exists := fun _ _ _ _ => ⟨(), trivial, trivial⟩
    }
  · exact ⟨fun w => w = true, true, rfl, false, trivial, by decide⟩

/-! ## Equivalence with Hartshorne and Malcolm -/

/--
**Anselm → Hartshorne**: Anselm's axioms entail Hartshorne's axioms.

The correspondence is direct: Anselm's A1 is Hartshorne's H2, and Anselm's A2
is Hartshorne's H1. -/
theorem anselm_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (AA : AnselmAxioms W ι R E G) :
    HartshorneAxioms W ι R E G where
  R_refl := AA.R_refl
  R_symm := AA.R_symm
  R_trans := AA.R_trans
  H1 := AA.A2_necessary_if_exists
  H2 := AA.A1_conceivability

/--
**Hartshorne → Anselm**: Hartshorne's axioms entail Anselm's axioms.

The correspondence is direct: Hartshorne's H2 is Anselm's A1, and Hartshorne's H1
is Anselm's A2. -/
theorem hartshorne_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (HA : HartshorneAxioms W ι R E G) :
    AnselmAxioms W ι R E G where
  R_refl := HA.R_refl
  R_symm := HA.R_symm
  R_trans := HA.R_trans
  A1_conceivability := HA.H2
  A2_necessary_if_exists := HA.H1

/--
**Anselm ↔ Hartshorne**: Anselm's and Hartshorne's axiom systems are logically
equivalent. This formalizes the historical observation that Hartshorne's 1962
argument is a faithful modal reconstruction of Anselm's Proslogion III. -/
theorem anselm_iff_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop} :
    AnselmAxioms W ι R E G ↔ HartshorneAxioms W ι R E G :=
  ⟨anselm_implies_hartshorne, hartshorne_implies_anselm⟩

/--
**Anselm → Malcolm**: Anselm's axioms entail Malcolm's axioms. -/
theorem anselm_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (AA : AnselmAxioms W ι R E G) :
    MalcolmAxioms W ι R E G :=
  hartshorne_implies_malcolm (anselm_implies_hartshorne AA)

/--
**Malcolm → Anselm**: Malcolm's axioms entail Anselm's axioms. -/
theorem malcolm_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (MA : MalcolmAxioms W ι R E G) :
    AnselmAxioms W ι R E G :=
  hartshorne_implies_anselm (malcolm_implies_hartshorne MA)

/--
**Anselm ↔ Malcolm**: Anselm's and Malcolm's axiom systems are logically
equivalent. This confirms Malcolm's (1960) claim that his argument faithfully
reconstructs Anselm's "second" ontological argument from Proslogion III. -/
theorem anselm_iff_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop} :
    AnselmAxioms W ι R E G ↔ MalcolmAxioms W ι R E G :=
  ⟨anselm_implies_malcolm, malcolm_implies_anselm⟩

/-! ## Relationship with Plantinga -/

/--
**Plantinga → Anselm**: Plantinga's axioms entail Anselm's axioms when the
God-predicate is taken to be `MaxGreat`. Plantinga's system is strictly stronger:
it guarantees not just existence but maximal excellence. -/
theorem plantinga_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {MaxExcellent : ι → W → Prop}
    (PA : PlantingaAxioms W ι R E MaxExcellent) :
    AnselmAxioms W ι R E (MaxGreat R E MaxExcellent) :=
  hartshorne_implies_anselm (plantinga_implies_hartshorne PA)

/-! ## Relationship with Scott -/

/--
**Scott → Anselm**: Scott's axioms entail Anselm's axioms when the God-predicate
is taken to be `Godlike P`. -/
theorem scott_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    AnselmAxioms W ι R E (Godlike P) where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  A1_conceivability := fun w => Coro SA w
  A2_necessary_if_exists := fun w _ v hv => T3 SA w v hv

/-! ## Relationship with Maydole -/

/--
**Maydole → Anselm**: Maydole's axioms entail Anselm's axioms (via Scott). -/
theorem maydole_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    AnselmAxioms W ι R E (SupremelyPerfect Perfection) where
  R_refl := MA.R_refl
  R_symm := MA.R_symm
  R_trans := MA.R_trans
  A1_conceivability := fun w => MA.P6 w
  A2_necessary_if_exists := fun w _ v hv => maydole_T3 MA w v hv

/-! ## Gaunilo's Objection -/

/--
**Gaunilo's Parody Structure**: Gaunilo's "On Behalf of the Fool" (1078) objects
that the same reasoning could prove the existence of a "greatest conceivable island."
We formalize this by showing that the argument's modal structure is indeed valid
for *any* predicate — the logical validity does not depend on `G` being about God.

This means the philosophical weight falls entirely on whether the *premises* (A1
and A2) are acceptable for the specific predicate in question. For God (TTWNGCBC),
Anselm argues they are. For a "perfect island," they are not — there is no reason
to think a greatest conceivable island satisfies A2 (why would island-greatness
require necessary existence?). -/
theorem gaunilo_parody_structure {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Island : ι → W → Prop}
    (parody : AnselmAxioms W ι R E Island) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Island x v :=
  anselm_proslogion_III parody

/--
**Gaunilo's objection does not refute Anselm**: The parody argument is structurally
valid (the modal logic is sound), but its conceivability premise for islands is
not entailed by Anselm's axioms. Specifically, Anselm's axioms for God do not
entail the same axioms for an arbitrary "perfect island" predicate. -/
theorem gaunilo_not_entailed :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (G Island : ι → W → Prop),
      AnselmAxioms W ι R E G →
      AnselmAxioms W ι R E Island) := by
  push_neg
  use PUnit, PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True
  refine ⟨fun _ _ => False, ?_, ?_⟩
  · exact {
      R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      A1_conceivability := fun _ => ⟨(), trivial, (), trivial, trivial⟩
      A2_necessary_if_exists := fun _ _ _ _ => ⟨(), trivial, trivial⟩
    }
  · intro ⟨_, _, _, A1, _⟩
    obtain ⟨_, _, x, _, hx⟩ := A1 ()
    exact hx

/-! ## Constructive Analysis -/

/--
**Constructive Proslogion III**: Anselm's main theorem can be proved without classical
logic. The proof uses only S5 frame properties (symmetry, transitivity) and the
axioms — no excluded middle or proof by contradiction is needed. This makes Anselm's
argument one of the constructively valid variants, alongside Malcolm and Hartshorne. -/
theorem constructive_anselm_proslogion_III {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hv
  obtain ⟨v₀, hv₀R, hv₀G⟩ := AA.A1_conceivability w
  exact AA.A2_necessary_if_exists v₀ hv₀G v (AA.R_trans v₀ w v (AA.R_symm w v₀ hv₀R) hv)

#print axioms constructive_anselm_proslogion_III

/--
**Constructive Proslogion II**: Existence in reality is also constructive —
it follows from Proslogion III by reflexivity. -/
theorem constructive_anselm_proslogion_II {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∃ x, E x w ∧ G x w := by
  intro w
  exact constructive_anselm_proslogion_III AA w w (AA.R_refl w)

#print axioms constructive_anselm_proslogion_II

/--
**Constructive consistency**: Anselm's consistency proof is constructive. -/
theorem constructive_AnselmAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    AnselmAxioms W ι R E G :=
  ⟨PUnit, PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True,
    { R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      A1_conceivability := fun _ => ⟨(), trivial, (), trivial, trivial⟩
      A2_necessary_if_exists := fun _ _ _ _ => ⟨(), trivial, trivial⟩ }⟩

#print axioms constructive_AnselmAxioms_consistent

/-! ## S5 Bridge Principle

The following makes explicit the logical structure that connects Proslogion II
(mere existence) to Proslogion III (necessary existence) via S5's characteristic
principle `◇□φ → □φ`. -/

/--
**S5 bridge for Anselm**: From A1 and A2, we can derive `◇□(∃ᴱx. G x)`, and
then S5 collapses this to `□(∃ᴱx. G x)`. This makes explicit the modal-logical
structure underlying Anselm's transition from Proslogion II to III. -/
theorem anselm_via_S5_bridge {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∃ v, R w v ∧ ∀ u, R v u → ∃ x, E x u ∧ G x u := by
  intro w
  obtain ⟨v, hvR, hvG⟩ := AA.A1_conceivability w
  exact ⟨v, hvR, fun u hu => AA.A2_necessary_if_exists v hvG u hu⟩

/--
**Necessary existence from Anselm**: Under Anselm's axioms, TTWNGCBC entities are
necessary beings — if they exist in any world, they exist in all accessible worlds. -/
theorem anselm_god_necessary {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (AA : AnselmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v :=
  anselm_proslogion_III AA
