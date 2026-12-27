/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.MaydoleVariant
import Existence.Variants.LeibnizVariant

/-!
# Descartes' Ontological Argument (1641)

This file formalizes René Descartes' ontological argument for the existence of God,
as presented in:

  Descartes, R. (1641). *Meditations on First Philosophy*, Meditation V.

## Historical Context

Descartes' argument in Meditation V is one of the most famous ontological arguments:

> (D1) I have the idea of a supremely perfect being (a being possessing all
>       perfections).
> (D2) Existence is a perfection.
> (D3) Therefore, a supremely perfect being exists.

This is originally a non-modal, predicate-logic argument. Kant's famous objection
that "existence is not a real predicate" targets premise D2 directly. Leibniz's
contribution was to show that the concept of a supremely perfect being is at least
*possible* (the perfections are compossible), filling a gap Descartes left open.

## Two Formalizations

We provide two formalizations:

### Option A — Classical (Non-Modal) Reconstruction (`DescartesAxiomsClassical`)

A faithful reconstruction in plain higher-order logic without modal operators.
This makes the triviality of the argument *manifest*: the conclusion is literally
built into the axioms (via the compossibility axiom DC3). Formalizing it
demonstrates that the philosophical weight falls entirely on whether the axioms
are acceptable.

### Option B — Modal Reconstruction (`DescartesAxioms`)

Following Maydole and others, we reconstruct Descartes' argument modally:
- Replace "existence is a perfection" with "necessary existence is a perfection."
- Add a possibility premise (Leibniz's contribution).
- The result is a simplified version of Maydole/Scott.

This modal version is historically anachronistic but philosophically more
interesting, as it engages with the S5 infrastructure and connects to the other
formalized variants.

## Main Results

### Classical Version
- **Theorem** (`descartes_classical_existence`): `∃ x, SupremelyPerfectC Perfection x` —
  A supremely perfect being exists (immediate from the axioms).
- **Consistency** (`DescartesAxiomsClassical_consistent`): The classical axioms are
  satisfiable.

### Modal Version
- **Theorem T1** (`descartes_T1`): `□(∃ᴱx. SupremelyPerfect Perfection x)` —
  Necessarily, a supremely perfect being exists (with additional assumptions).
- **Consistency** (`DescartesAxioms_consistent`): The modal axioms are satisfiable.
- **World Collapse** (`descartes_worlds_collapse`): D1–D3 force all accessible worlds
  to be identical (`R w v → w = v`).
- **Modal Collapse** (`descartes_modal_collapse`): D1–D3 entail `φ → □φ` — every truth
  is necessary. This is a surprising result: even though Descartes' axioms are *weaker*
  than Scott/Maydole (lacking A1, A2, A4), the combination of D2 (necessary existence
  is a perfection) with HOML's expressive power forces modal collapse.
- **Descartes ↛ Leibniz** (`descartes_not_implies_leibniz`): Descartes' axioms do not
  entail the extended Leibniz axioms (countermodel).
- **Descartes ↛ Maydole** (`descartes_not_implies_maydole`): Descartes' axioms do not
  entail Maydole's axioms (countermodel).
- **Leibniz → Descartes** (`leibniz_implies_descartes`): The extended Leibniz axioms
  entail Descartes' modal axioms.

## Philosophical Objections (documented in comments)

1. **Kant's Objection**: "Existence is not a real predicate" — D2 is question-begging.
2. **Leibniz's Gap**: Descartes does not prove that the concept of a supremely perfect
   being is consistent (the perfections might be incompossible). The modal version
   addresses this with an explicit possibility premise.
3. **Gaunilo's Objection** (originally against Anselm): The same argument form proves
   the existence of a "perfect island," suggesting the form is invalid.

## References

- Descartes, R. (1641). *Meditations on First Philosophy*, Meditation V.
- Kant, I. (1781). *Critique of Pure Reason*, A592/B620–A602/B630.
- Leibniz, G. W. (1676). "Quod Ens Perfectissimum Existit."
- Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to
  Natural Theology*, ed. W. L. Craig & J. P. Moreland, pp. 553–592.
-/

open Modal

/-! ## Option A: Classical (Non-Modal) Reconstruction -/

/-!
### Definitions for the Classical Version

In the non-modal version, there are no possible worlds or accessibility relations.
Perfections are simply predicates on properties, and a supremely perfect being has
all perfections. "Existence" is treated as an ordinary property.
-/

/-- **Supremely Perfect (Classical)**: An entity x is supremely perfect if it possesses
    all perfections. This is the non-modal analogue of `SupremelyPerfect`. -/
def SupremelyPerfectC {ι : Type} (Perfection : (ι → Prop) → Prop) : ι → Prop :=
  fun x => ∀ φ : ι → Prop, Perfection φ → φ x

/-- **Existence (as a property)**: A trivial property that holds for all entities.
    In the classical reconstruction, "existence" is treated as an ordinary first-order
    property — this is precisely what Kant objected to. -/
def ExistenceProperty {ι : Type} : ι → Prop := fun _ => True

/-- **Descartes' Classical Axiom System (Option A)**

    This is a faithful reconstruction of Descartes' argument in plain higher-order
    logic without modal operators. The axiom system consists of:

    - **DC1 (Existence is a Perfection)**: The property of existence is a perfection.
      This is the axiom Kant attacked: "Being is evidently not a real predicate."
    - **DC2 (Supreme Perfection is a Perfection)**: The property of being supremely
      perfect is itself a perfection. This ensures the concept is non-vacuous.
    - **DC3 (Compossibility)**: All perfections are jointly satisfiable.

    The argument's conclusion (`∃ x, SupremelyPerfectC Perfection x`) follows
    trivially — the axioms essentially encode the conclusion. This triviality is
    itself philosophically significant: it shows that the entire argumentative burden
    falls on the acceptability of the axioms. -/
structure DescartesAxiomsClassical (ι : Type) (Perfection : (ι → Prop) → Prop) : Prop where
  /-- **Axiom DC1**: Existence is a perfection. This is Descartes' key premise from
      Meditation V. Kant's objection: existence is not a "real predicate" that adds
      to the concept of a thing. -/
  DC1 : Perfection ExistenceProperty
  /-- **Axiom DC2**: Supreme perfection is itself a perfection. This ensures that the
      concept of an ens perfectissimum is coherent and non-trivially satisfiable. -/
  DC2 : Perfection (SupremelyPerfectC Perfection)
  /-- **Axiom DC3 (Compossibility)**: All perfections are jointly satisfiable — there
      exists an entity possessing every perfection. This is the implicit premise in
      Descartes' argument that Leibniz later identified as needing explicit justification.
      Descartes took it for granted that the "idea of a supremely perfect being" is
      coherent; Leibniz showed this requires proof. -/
  DC3 : ∃ x : ι, ∀ φ : ι → Prop, Perfection φ → φ x

/-! ### Classical Theorems -/

/--
**Descartes' Classical Conclusion**: A supremely perfect being exists.

This is the culmination of Descartes' non-modal argument. The proof is trivial:
by DC3, there is an entity satisfying all perfections, which is by definition
supremely perfect.

The triviality of this proof is the point: it demonstrates that the entire
argumentative burden falls on the acceptability of the axioms, particularly DC3
(compossibility of perfections) and DC1 (existence is a perfection).
-/
theorem descartes_classical_existence {ι : Type}
    {Perfection : (ι → Prop) → Prop}
    (DC : DescartesAxiomsClassical ι Perfection) :
    ∃ x : ι, SupremelyPerfectC Perfection x := by
  exact ⟨ DC.DC3.choose, DC.DC3.choose_spec ⟩

/--
**Consistency of the Classical Axioms**: Descartes' classical axioms are satisfiable.
We construct a model with one entity where perfections are properties true of that entity.
-/
theorem DescartesAxiomsClassical_consistent :
    ∃ (ι : Type) (Perfection : (ι → Prop) → Prop),
    DescartesAxiomsClassical ι Perfection := by
  use PUnit;
  use fun φ => φ PUnit.unit;
  constructor <;> simp [ExistenceProperty, SupremelyPerfectC]

/--
**Non-emptiness from the axioms**: Descartes' classical axioms (specifically DC3)
force the domain of individuals to be non-empty. This makes explicit that the
argument presupposes the existence of *something* — the compossibility axiom DC3
asserts the existence of an entity satisfying all perfections, which is only
possible if the domain is non-empty.
-/
theorem descartes_classical_nonempty {ι : Type}
    {Perfection : (ι → Prop) → Prop}
    (DC : DescartesAxiomsClassical ι Perfection) :
    ∃ _x : ι, True := by
  exact ⟨DC.DC3.choose, trivial⟩

/--
**The classical axioms are unsatisfiable with an empty domain**: DC3 requires the
existence of an entity, so the axioms cannot be satisfied when ι is empty.
-/
theorem descartes_classical_empty_unsatisfiable :
    ¬∃ (Perfection : (Empty → Prop) → Prop), DescartesAxiomsClassical Empty Perfection := by
  exact fun ⟨ Perfection, DC ⟩ => by obtain ⟨ x, hx ⟩ := DC.DC3; exact x.elim;

/-! ## Option B: Modal Reconstruction -/

/-!
### Descartes' Modal Axiom System

Following Maydole and others, we reconstruct Descartes' argument in S5 modal logic:
- Replace "existence is a perfection" with "necessary existence is a perfection."
- Add a possibility premise (Leibniz's contribution, addressing Descartes' gap).
- The result connects naturally to the existing modal infrastructure.

**Philosophical note**: This modal version is historically anachronistic — Descartes
did not use modal logic. However, it provides the most charitable reconstruction
of the argument, addressing Kant's objection (by using necessary existence instead
of bare existence) and Leibniz's gap (by adding an explicit possibility premise).
-/

/-- **Descartes' Modal Axiom System (Option B)**

    A modal reconstruction of Descartes' argument in S5, using the project's existing
    infrastructure for `SupremelyPerfect`, `NecExistence`, and `Perfection`.

    The axiom system is deliberately minimal:
    - **D1**: Supreme perfection is a perfection (analogue of Scott's A3 / Maydole's P3).
    - **D2**: Necessary existence is a perfection (analogue of Scott's A5 / Maydole's P5).
    - **D3**: A supremely perfect being is possible (Leibniz's addition).
    - S5 frame conditions.

    Note: Unlike Scott/Maydole, this system does NOT include axioms about the
    dichotomy of perfections (A1/P1) or closure under entailment (A2/P2) or
    necessity of perfections (A4/P4). Despite this, it still forces modal collapse
    due to the expressive power of HOML (see `descartes_modal_collapse`). -/
structure DescartesAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop)
    (Perfection : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom D1 (Supreme Perfection is a Perfection)**: The property of being supremely
      perfect — possessing all perfections — is itself a perfection. This corresponds
      to Descartes' premise that we have the idea of a supremely perfect being whose
      concept includes all perfections. Corresponds to Scott's A3 / Maydole's P3. -/
  D1 : ∀ w : W, Perfection (SupremelyPerfect Perfection) w
  /-- **Axiom D2 (Necessary Existence is a Perfection)**: Necessary existence is a
      perfection. This is the modal strengthening of Descartes' premise "existence is
      a perfection" — replacing bare existence with *necessary* existence avoids
      Kant's objection that existence is not a real predicate, since necessary existence
      *is* a substantive modal property. Corresponds to Scott's A5 / Maydole's P5. -/
  D2 : ∀ w : W, Perfection (NecExistence R E) w
  /-- **Axiom D3 (Possibility)**: A supremely perfect being possibly exists. This
      addresses the gap Leibniz identified in Descartes' argument: the perfections
      must be shown to be compossible. Here it is simply assumed as a premise.

      In Leibniz's own formalization, this is *proved* from the simplicity of
      perfections (see `LeibnizVariant.lean`). Descartes took it for granted. -/
  D3 : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ SupremelyPerfect Perfection x v

/-- **Descartes's own premises**, without the possibility premise D3, which is
    Leibniz's addition: supreme perfection is a perfection (D1), and necessary
    existence is a perfection (D2). -/
structure DescartesOwnAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (Perfection : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **D1**: being supremely perfect is a perfection. -/
  D1 : ∀ w : W, Perfection (SupremelyPerfect Perfection) w
  /-- **D2**: necessary existence is a perfection. -/
  D2 : ∀ w : W, Perfection (NecExistence R E) w

/-! ### Modal Theorems -/

/--
**Supremely perfect entities have necessary existence**: Under Descartes' axioms,
any supremely perfect entity possesses the property of necessary existence (since
necessary existence is a perfection and a supremely perfect entity has all perfections).
-/
theorem descartes_supremely_perfect_has_nec_existence
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection) :
    ∀ w : W, ∀ x : ι, SupremelyPerfect Perfection x w →
    NecExistence R E x w := by
  intro w x hx;
  exact hx _ ( DA.D2 w )

/--
**Supremely perfect entities are supremely perfect (self-referential closure)**:
Under Descartes' axioms, any supremely perfect entity has the property of being
supremely perfect (since supreme perfection is a perfection by D1).
-/
theorem descartes_supremely_perfect_is_perfection
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (_DA : DescartesAxioms W ι R E Perfection) :
    ∀ w : W, ∀ x : ι, SupremelyPerfect Perfection x w →
    SupremelyPerfect Perfection x w := by
  tauto

/--
**Key Lemma**: Supreme perfection is an essence of any supremely perfect entity,
*provided* we additionally assume that perfections are necessary (i.e., a property
that is a perfection in one world is a perfection in all accessible worlds).

This is needed because Descartes' minimal axioms D1–D3 alone do not include
the closure and dichotomy axioms (A1, A2, A4) that Scott/Maydole use for the
essence proof. We isolate the additional assumption needed.

Under D1 + D2 + this extra assumption, any supremely perfect entity x has
`SupremelyPerfect Perfection` as an essence (in the sense of Scott's definition),
which combined with NecExistence yields the main theorem.
-/
theorem descartes_essence_with_necessary_perfections
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (_DA : DescartesAxioms W ι R E Perfection)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w) :
    ∀ w : W, ∀ x : ι, SupremelyPerfect Perfection x w →
    Essence R E (SupremelyPerfect Perfection) x w := by
  intro w x hx;
  refine' ⟨ hx, _ ⟩;
  intros ψ hψ v hv y hy hxy
  by_contra h_contra;
  have h_negψ_perfect : Perfection (fun x v => ¬ψ x v) w := by
    apply (h_dichotomy w ψ).mp;
    exact fun h => h_contra <| hxy _ <| h_nec_perf _ _ h _ hv;
  exact absurd ( hx _ h_negψ_perfect ) ( by tauto )

/--
**Theorem T1 (Main Theorem, Modal Version)**: Necessarily, a supremely perfect
being exists.

`□(∃ᴱx. SupremelyPerfect Perfection x)` — In every accessible world, there exists
an entity that is supremely perfect.

**Note**: This proof requires the additional assumptions of perfection dichotomy (A1),
closure under entailment (A2), and necessity of perfections (A4). These are implicit
in Descartes' argument but need to be made explicit in the modal reconstruction.
The proof constructs a `ScottAxioms` instance and delegates to Scott's T3.
-/
theorem descartes_T1_via_maydole
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
    (h_closure : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  convert T3 _
  exact ⟨ DA.R_refl, DA.R_symm, DA.R_trans, h_dichotomy, h_closure, DA.D1, h_nec_perf, DA.D2 ⟩

/--
**Theorem T1 (Direct Version)**: Necessarily, a supremely perfect being exists.

This version is an alias for the Maydole-based proof.
-/
theorem descartes_T1
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
    (h_closure : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  exact descartes_T1_via_maydole DA h_dichotomy h_closure h_nec_perf

/-! ### Consistency -/

/--
**Consistency**: Descartes' modal axioms are satisfiable.

The model has one world and one individual; a perfection is a property of that
individual.
-/
theorem DescartesAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perfection : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ DescartesAxioms W ι R E Perfection := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · intro w φ h
    exact h
  · intro w
    show NecExistence (fun _ _ => True) (fun _ _ => True) () w
    intro _ hφ v _
    cases v
    cases w
    obtain ⟨h1, _⟩ := hφ
    exact ⟨(), trivial, h1⟩
  · intro w
    refine ⟨w, trivial, (), trivial, ?_⟩
    intro φ h
    exact h

/-! ### World Collapse and Modal Collapse -/

/-
**World Collapse**: Descartes' axioms D1–D3 force all accessible worlds to be identical.

This is a striking consequence of the interaction between D2 (necessary existence is
a perfection) and the expressive power of Higher-Order Modal Logic (HOML). The proof
proceeds as follows:

1. By D3, from any world w there is an accessible world u with a supremely perfect
   entity x₀.
2. By D2, x₀ has necessary existence at u.
3. The "complete description" of x₀ at u — the property
   `ψ(y, v) := ∀ ρ, ρ(x₀, u) → ρ(y, v)` — is an essence of x₀ at u.
4. By necessary existence, ψ must be exemplified at every world v accessible from u.
5. But ψ(y, v) implies v = u (take `ρ = fun _ z => z = u`), so every accessible
   world v equals u.
6. Since R w u (from step 1) and R is symmetric, R u w holds, so w = u.

**Philosophical significance**: This shows that the HOML formalization of
"necessary existence is a perfection" is far stronger than Descartes intended.
The higher-order quantification over properties in the definition of `NecExistence`
allows construction of "world-discriminating" essences that force all accessible
worlds to collapse to a single point. This is an artifact of the formalization
methodology, not of Descartes' original argument.
-/
theorem descartes_worlds_collapse
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection) :
    ∀ w v : W, R w v → w = v := by
  intros w v hR
  obtain ⟨u, hu⟩ : ∃ u, R w u ∧ ∃ x₀, E x₀ u ∧ SupremelyPerfect Perfection x₀ u := by
    exact DA.D3 w
  obtain ⟨huR, x₀, hx₀E, hx₀⟩ := hu
  have hNecExist : NecExistence R E x₀ u := by
    exact descartes_supremely_perfect_has_nec_existence DA u x₀ hx₀
  generalize_proofs at *; (
  -- By necessary existence, this essence must be exemplified at every world accessible from u.
  have h_exemplified : ∀ v', R u v' → ∃ y, E y v' ∧ (∀ ρ : ι → W → Prop, ρ x₀ u → ρ y v') := by
    intro v' hv'
    specialize hNecExist (fun y v'' => ∀ ρ : ι → W → Prop, ρ x₀ u → ρ y v'') (by
    constructor <;> tauto;) v' hv';
    exact hNecExist
  generalize_proofs at *; (
  -- Since R w u and R w v, by symmetry R u w, so by transitivity R u v. Thus ∃ y, E y v ∧ ψ y v.
  have huv : R u v ∧ R u w := by
    exact ⟨ DA.R_trans _ _ _ ( DA.R_symm _ _ huR ) hR, DA.R_symm _ _ huR ⟩
  generalize_proofs at *; (
  obtain ⟨ y, hyE, hy ⟩ := h_exemplified v huv.1; obtain ⟨ z, hzE, hz ⟩ := h_exemplified w huv.2; have := hy ( fun _ v' => v' = u ) ; have := hz ( fun _ v' => v' = u ) ; aesop;)))

/-
**Modal Collapse**: Descartes' axioms D1–D3 entail modal collapse (`φ → □φ`).

Every truth is a necessary truth under Descartes' modal axioms. This follows
immediately from `descartes_worlds_collapse`: since all accessible worlds are
identical, any proposition true at one world is true at all accessible worlds.

**Note**: Unlike Scott/Maydole where modal collapse follows from the rich axiom
system (A1–A5), here it follows from the much weaker D1–D3 purely because of
the expressive power of HOML. This is a cautionary result about the strength
of higher-order necessary existence axioms.
-/
theorem descartes_modal_collapse
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  -- By descartes_worlds_collapse, if R w v, then w = v.
  have h_worlds_collapse : ∀ w v, R w v → w = v := by
    exact fun w v a => descartes_worlds_collapse DA w v a
  intro φ w hφ v hv
  exact h_worlds_collapse w v hv ▸ hφ

/-! ### Relationships with Other Variants -/

/--
**Extended Leibniz implies Descartes**: The extended Leibniz axioms (which are
equivalent to Scott's) entail Descartes' modal axioms. This is expected since
Descartes' axioms are a strict subset of the Scott/Leibniz/Maydole axiom system.

Historically, Leibniz *strengthened* Descartes' argument by:
1. Proving the compossibility of perfections (our D3/possibility premise).
2. Adding the necessity and dichotomy of perfections.
-/
theorem leibniz_implies_descartes {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LE : LeibnizAxiomsExt W ι R E Perf) :
    DescartesAxioms W ι R E Perf := by
  have := @LeibnizExt_implies_Scott W ι R E Perf LE;
  exact ⟨ this.R_refl, this.R_symm, this.R_trans, this.A3, this.A5, by simpa using Coro this ⟩

/--
**Scott implies Descartes**: Scott's axioms entail Descartes' modal axioms.
-/
theorem scott_implies_descartes {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    DescartesAxioms W ι R E P := by
  exact ⟨ SA.R_refl, SA.R_symm, SA.R_trans, SA.A3, SA.A5, Coro SA ⟩

/--
**Maydole implies Descartes**: Maydole's axioms entail Descartes' modal axioms.
This is immediate since Maydole's P3, P5, and P6 correspond exactly to D1, D2, and D3.
-/
theorem maydole_implies_descartes {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perfection : (ι → W → Prop) → W → Prop}
    (MA : MaydoleAxiomsGoedelised W ι R E Perfection) :
    DescartesAxioms W ι R E Perfection := by
  cases MA;
  constructor <;> tauto

/-
**Descartes does not imply Leibniz (extended)**: Descartes' minimal axioms (D1–D3)
do not entail the extended Leibniz axioms. Despite both systems forcing modal collapse,
Descartes lacks the perfection dichotomy (the reverse direction of L1 / L1').

The countermodel uses a single world, two individuals, and defines `Perfection φ` to
hold iff φ is true of *both* individuals. This satisfies D1–D3 but violates L1'
(if φ holds for one individual but not the other, ¬φ holds for neither, so
¬Perfection φ does not imply Perfection (¬φ)).
-/
theorem descartes_not_implies_leibniz :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (Perfection : (ι → W → Prop) → W → Prop),
      DescartesAxioms W ι R E Perfection →
      LeibnizAxiomsExt W ι R E Perfection) := by
  push_neg;
  use PUnit;
  refine' ⟨ _, _, _, _, _, _ ⟩;
  exact Bool;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun φ _ => φ true PUnit.unit ∧ φ false PUnit.unit;
  · constructor;
    all_goals norm_num [ SupremelyPerfect, NecExistence ];
    · tauto;
    · unfold Essence; aesop;
  · rintro ⟨ ⟩;
    rename_i h₁ h₂ h₃ h₄;
    specialize h₂ PUnit.unit ( fun x _ => x = Bool.true ) ; simp +decide at h₂

/-
**Descartes does not imply Maydole**: Descartes' minimal axioms do not entail
Maydole's (or equivalently Scott's) axioms, since Descartes lacks the dichotomy
axiom P1. The same countermodel as `descartes_not_implies_leibniz` works.
-/
theorem descartes_not_implies_maydole :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (Perfection : (ι → W → Prop) → W → Prop),
      DescartesAxioms W ι R E Perfection →
      MaydoleAxiomsGoedelised W ι R E Perfection) := by
  push_neg;
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact PUnit;
  exact Bool;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun φ _ => φ true PUnit.unit ∧ φ false PUnit.unit;
  · constructor;
    all_goals norm_num [ SupremelyPerfect, NecExistence ];
    · tauto;
    · unfold Essence; aesop;
  · rintro ⟨ ⟩;
    rename_i h1 h2 h3 h4 h5 h6 h7;
    specialize h2 PUnit.unit ( fun x _ => x = Bool.true ) ; simp +decide at h2

/-
**Descartes implies Malcolm**: Descartes' modal axioms (with the additional
assumptions of perfection dichotomy, closure, and necessity) entail Malcolm's
axioms when the God-predicate is taken to be `SupremelyPerfect Perfection`.
-/
theorem descartes_implies_malcolm
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
    (h_closure : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v) :
    MalcolmAxioms W ι R E (SupremelyPerfect Perfection) := by
  convert @maydole_implies_malcolm W ι R E Perfection _ using 1;
  exact ⟨ DA.R_refl, DA.R_symm, DA.R_trans, h_dichotomy, h_closure, DA.D1, h_nec_perf, DA.D2, DA.D3 ⟩

/-
**Descartes implies Hartshorne**: Descartes' modal axioms (with additional assumptions)
entail Hartshorne's axioms.
-/
theorem descartes_implies_hartshorne
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
    (h_closure : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v) :
    HartshorneAxioms W ι R E (SupremelyPerfect Perfection) := by
  constructor;
  · exact DA.R_refl;
  · exact DA.R_symm;
  · exact DA.R_trans;
  · intro w hw v hv;
    apply_rules [ descartes_T1, DA ];
  · exact DA.D3

/-
**Descartes (with full assumptions) implies Plantinga**: When enriched with the
dichotomy, closure, and necessity assumptions, Descartes' axioms entail Plantinga's.
-/
theorem descartes_implies_plantinga
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection)
    (h_dichotomy : ∀ w : W, ∀ φ : ι → W → Prop, ¬Perfection φ w ↔ Perfection (fun x v => ¬ φ x v) w)
    (h_closure : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      Perfection φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perfection ψ w)
    (h_nec_perf : ∀ w : W, ∀ φ : ι → W → Prop, Perfection φ w → ∀ v, R w v → Perfection φ v) :
    PlantingaAxioms W ι R E (SupremelyPerfect Perfection) := by
  -- Apply the implications from the previous steps to conclude the proof.
  apply scott_implies_plantinga;
  exact ⟨ DA.R_refl, DA.R_symm, DA.R_trans, h_dichotomy, h_closure, DA.D1, h_nec_perf, DA.D2 ⟩

/-! ### Descartes' Axioms from D1–D3 Alone (Without Extra Assumptions)

The following results show what can be derived from D1–D3 alone, without the
additional assumptions about perfection dichotomy, closure, and necessity.
-/

/--
**From D1–D3 alone, God possibly exists**: This is simply D3 restated.
-/
theorem descartes_possible_existence
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ SupremelyPerfect Perfection x v := by
  exact DA.D3

/--
**From D1–D3 alone, any supremely perfect entity has necessary existence in the
sense that all its essences are necessarily exemplified**: This is a direct
consequence of D1 and D2.
-/
theorem descartes_god_necessary_from_essence
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perfection : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perfection) :
    ∀ w : W, ∀ x : ι, SupremelyPerfect Perfection x w →
    ∀ φ : ι → W → Prop, Essence R E φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v := by
  intros w x hx φ hφ v hv;
  exact descartes_supremely_perfect_has_nec_existence DA w x hx φ hφ v hv