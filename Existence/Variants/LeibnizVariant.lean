/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# Leibniz's Ontological Argument

This file gives a Gödel-style rendering of Leibniz's argument that perfections are
compossible, from his 1676 note "Quod Ens Perfectissimum Existit". The axioms L1–L3
are three of Scott's axioms (one direction of A1, A2 and A3) with "perfection" for
"positive". They are not premises of Leibniz's note. The note's own two premises are
formalized in `LeibnizQuodEns.lean`, and they have the same frames.

## Historical Context

Leibniz identified a gap in Descartes' and Anselm's ontological arguments: they
assume without proof that a most perfect being (ens perfectissimum) is *possible* —
that the concept of a being possessing all perfections is logically consistent.
Leibniz's key contribution was filling this gap by proving the **compossibility** of
all perfections.

## Key Ideas

1. **Perfections** are simple, positive, absolute qualities that admit no analysis
   or definition. Their simplicity ensures that no perfection can entail the negation
   of another perfection.

2. **Compossibility Theorem** (Leibniz's main lemma): All perfections are mutually
   compossible — any two perfections can be co-instantiated in a single entity
   without contradiction.

3. **The Possibility of God**: From compossibility, it follows that a being with all
   perfections (the *ens perfectissimum*) is logically possible: ◇∃ᴱx. G(x).

4. **From Possibility to Necessity**: Combined with the ontological principle (that
   necessary existence is itself a perfection) and S5 modal logic, the mere
   possibility of God entails God's necessary existence: □∃ᴱx. G(x).

## Structure

The formalization proceeds in two stages:

- **Stage 1** (`LeibnizAxioms`): the core axiom system, with three axioms in
  Gödel's style. This suffices to prove
  the Compossibility Theorem and the possible existence of God.

- **Stage 2** (`LeibnizAxiomsExt`): An extended axiom system that adds the reverse
  direction of axiom L1 and the necessity of perfections. This enables the full
  ontological argument (necessary existence of God) and is shown to be equivalent
  to Scott's axiom system.

## Main Results

- **Compossibility**: Any two perfections can be co-instantiated (Leibniz's key lemma).
- **Possible Existence**: ◇∃ᴱx. G(x) — a God-like entity possibly exists.
- **Necessary Existence**: □∃ᴱx. G(x) — necessarily, a God-like entity exists
  (under the extended axioms).
- **Equivalence with Scott**: The extended Leibniz axioms are logically equivalent to
  Scott's axiom system.
- **Consistency**: Both axiom systems are satisfiable.

## References

- Leibniz, G. W. (1676). "Quod Ens Perfectissimum Existit."
- Adams, R. M. (1994). *Leibniz: Determinist, Theist, Idealist*. Chapter 5.
- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of the
  ontological argument." *Monatshefte für Mathematik* (for Scott's axioms).
-/

open Modal

/-! ## Definitions -/

/-- **Ens Perfectissimum (God-like entity, Leibniz)**:
    An entity x is God-like if it possesses all perfections. This is Leibniz's
    *ens perfectissimum* — the most perfect being, whose concept contains every
    perfection.

    Note: This is definitionally equal to `Godlike` from Scott's variant, but
    we introduce it separately with Leibnizian terminology. -/
def EnsPerfectissimum {W ι : Type} (Perf : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ, Perf φ w → φ x w

/-! ## Stage 1: Core Leibniz Axiom System -/

/-- **Leibniz's core axiom system** for perfections, embedded in S5 modal logic.

    This system captures Leibniz's original argument for the *possibility* of God.
    It uses only the forward direction of the non-conflict axiom (L1), which is
    strictly weaker than Scott's biconditional axiom A1.

    The three axioms are:
    - **L1** (Simplicity): A perfection's negation is not a perfection.
    - **L2** (Entailment closure): Properties necessarily entailed by perfections
      are perfections.
    - **L3** (God-likeness): Having all perfections is itself a perfection. -/
structure LeibnizAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom L1** (Simplicity / Non-conflict): If φ is a perfection, then its
      negation ¬φ is not a perfection. This captures Leibniz's central insight
      that simple positive qualities cannot logically conflict — since perfections
      are "simple" (admitting no further analysis), no perfection can entail the
      negation of another. -/
  L1 : ∀ w : W, ∀ φ : ι → W → Prop,
    Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w
  /-- **Axiom L2** (Entailment Closure): Perfections are closed under necessary
      entailment for existing entities. If φ is a perfection and φ necessarily
      entails ψ, then ψ is a perfection. -/
  L2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    Perf φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perf ψ w
  /-- **Axiom L3** (Perfection of God-likeness): Being an *ens perfectissimum*
      (possessing all perfections) is itself a perfection. -/
  L3 : ∀ w : W, Perf (EnsPerfectissimum Perf) w

/-! ## Stage 1: Theorems from Core Axioms -/

/-
**Compossibility Theorem** (Leibniz's key lemma): Any two perfections are
compossible — they can be co-instantiated by some entity in some accessible world.

*Proof*: Suppose for contradiction that perfections φ and ψ are not compossible.
Then □∀ᴱy(φ(y) → ¬ψ(y)), i.e., φ necessarily entails ¬ψ for existing entities.
By L2, ¬ψ is a perfection. But ψ is a perfection, so by L1, ¬ψ is not a
perfection. Contradiction.

This is Leibniz's central contribution: the proof that all perfections are
mutually compatible, filling the gap he identified in earlier ontological arguments.
-/
theorem Leibniz_Compossibility {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (LA : LeibnizAxioms W ι R E Perf) :
    ∀ w : W, ∀ φ ψ : ι → W → Prop,
    Perf φ w → Perf ψ w →
    ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v ∧ ψ x v := by
  revert LA;
  intro hL w;
  cases hL;
  rename_i R_refl R_symm R_trans L1 L2 L3;
  intro φ ψ hφ hψ;
  by_contra h;
  push_neg at h;
  have h_neg : Perf (fun x v => ¬ ψ x v) w := by
    exact L2 w φ (fun x v => ¬ ψ x v) hφ (fun v hv y hy hφy => h v hv y hy hφy);
  exact L1 w ψ hψ h_neg

/-
**Possible Exemplification**: Every perfection is possibly exemplified by some
existing entity. This follows immediately from the Compossibility Theorem applied
with φ = ψ.
-/
theorem Leibniz_PossibleExemplification {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxioms W ι R E Perf) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    Perf φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  intros w φ hφ
  have := Leibniz_Compossibility LA w φ φ hφ hφ;
  exact ⟨ this.choose, this.choose_spec.1, this.choose_spec.2.choose, this.choose_spec.2.choose_spec.1, this.choose_spec.2.choose_spec.2.1 ⟩

/-
**Possible Existence of God** (Leibniz's main theorem): A God-like entity
(ens perfectissimum) possibly exists: ◇∃ᴱx. G(x).

This is the result Leibniz was primarily concerned with — he sought to prove
that the concept of a most perfect being is logically consistent, filling the
gap he identified in Descartes' ontological argument.

*Proof*: By L3, being God-like is a perfection. By Possible Exemplification,
there exists an accessible world where a God-like entity exists.
-/
theorem Leibniz_PossibleExistence {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxioms W ι R E Perf) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ EnsPerfectissimum Perf x v := by
  intro w;
  convert @Leibniz_PossibleExemplification W ι R E Perf LA w ( EnsPerfectissimum Perf ) ( LA.L3 w )

/-
**Absurdity is not a perfection**: The absurd property (λx. ⊥) is not a perfection.
This follows from L1 and L2: if ⊥ were a perfection, then by L2, ⊤ would be a
perfection (since ⊥ entails ⊤ vacuously), and by L1, ¬⊤ = ⊥ would not be a
perfection — contradicting the assumption.
-/
theorem Leibniz_NegBot {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (LA : LeibnizAxioms W ι R E Perf) :
    ∀ w : W, ¬ Perf (fun (_ : ι) (_ : W) => False) w := by
  intro w hw;
  have := LA.L2 w ( fun _ _ => False ) ( fun _ _ => True ) hw;
  have := LA.L1 w ( fun _ _ => True ) ; simp_all +decide

/-
**Tautology is a perfection**: The tautological property (λx. ⊤) is a perfection.
Since the ens perfectissimum is a perfection (L3) and God-likeness entails ⊤,
by L2, ⊤ is a perfection.
-/
theorem Leibniz_PosTop {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (LA : LeibnizAxioms W ι R E Perf) :
    ∀ w : W, Perf (fun (_ : ι) (_ : W) => True) w := by
  obtain ⟨LA₁, LA₂, LA₃⟩ := LA;
  rename_i h₁ h₂ h₃;
  intros w;
  convert h₂ _ _ _ ( h₃ _ ) _;
  tauto

/-
**Consistency**: The core Leibniz axiom system (L1–L3) is satisfiable.
The model has one world and one individual; a perfection is a property of that individual.
-/
theorem LeibnizAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ LeibnizAxioms W ι R E Perf := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · intro w _ h h'
    exact h' h
  · intro w _ _ h hent
    exact hent w trivial () trivial h
  · intro w φ h
    exact h

/-! ## Stage 2: Extended Leibniz Axioms -/

/-- **Extended Leibniz axiom system**: Adds the reverse direction of L1 (completeness
    of perfections), the necessity of perfections, and the perfection of necessary
    existence. These additional axioms enable the full ontological argument
    (necessary existence of God).

    The extended system is logically equivalent to Scott's axiom system
    (see `LeibnizExt_iff_Scott` below). -/
structure LeibnizAxiomsExt (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) : Prop
    extends LeibnizAxioms W ι R E Perf where
  /-- **Axiom L1'** (Completeness): If φ is not a perfection, then ¬φ is a perfection.
      Together with L1, this yields: exactly one of φ and ¬φ is a perfection.
      This strengthens L1 from a one-directional to a biconditional characterization. -/
  L1' : ∀ w : W, ∀ φ : ι → W → Prop,
    ¬ Perf φ w → Perf (fun x v => ¬ φ x v) w
  /-- **Axiom L4** (Necessity of perfections): A perfection is necessarily a perfection.
      Perfections hold their status across all accessible worlds. -/
  L4 : ∀ w : W, ∀ φ : ι → W → Prop,
    Perf φ w → ∀ v, R w v → Perf φ v
  /-- **Axiom L5** (Perfection of necessary existence): Necessary existence is a
      perfection. This encodes the ontological principle that existence — indeed,
      *necessary* existence — is a perfection that the ens perfectissimum must have. -/
  L5 : ∀ w : W, Perf (NecExistence R E) w

/-! ## Stage 2: Equivalence with Scott's Axioms -/

/-
**Scott's axioms imply extended Leibniz axioms**: Given Scott's axiom system, one can
derive all of Leibniz's extended axioms. The definitions of "positive" and "perfection"
are identified, and `EnsPerfectissimum` coincides with `Godlike`.
-/
theorem Scott_implies_LeibnizExt {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    LeibnizAxiomsExt W ι R E P := by
  cases SA;
  rename_i h1 h2 h3 h4 h5 h6;
  refine' { .. };
  all_goals try assumption;
  · exact fun w φ h => by simpa [ h ] using h2 w φ;
  · exact fun w φ h => h2 w φ |>.1 h

/-
**Extended Leibniz axioms imply Scott's axioms**: The extended Leibniz system
(with L1, L1', L2, L3, L4, L5) is at least as strong as Scott's.
-/
theorem LeibnizExt_implies_Scott {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LE : LeibnizAxiomsExt W ι R E Perf) :
    ScottAxioms W ι R E Perf := by
  cases LE;
  rename_i h1 h2 h3;
  rename_i h;
  cases h;
  constructor;
  all_goals tauto

/--
**Equivalence**: The extended Leibniz axiom system is logically equivalent to Scott's
axiom system. This shows that Leibniz's argument, when fully developed with the
additional axioms needed for necessary existence, has exactly the same logical
content as Scott's variant.
-/
theorem LeibnizExt_iff_Scott {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop} :
    LeibnizAxiomsExt W ι R E P ↔ ScottAxioms W ι R E P :=
  ⟨fun h => LeibnizExt_implies_Scott h, fun h => Scott_implies_LeibnizExt h⟩

/-! ## Stage 2: Necessary Existence of God -/

/-
**God-likeness is an essence** (under extended axioms): Being an ens perfectissimum
is an essential property of any ens perfectissimum. This is the Leibniz analog
of Scott's Theorem T2.
-/
theorem Leibniz_Essence {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (LE : LeibnizAxiomsExt W ι R E Perf) :
    ∀ w : W, ∀ x : ι,
    EnsPerfectissimum Perf x w →
    Essence R E (EnsPerfectissimum Perf) x w := by
  have := @T2;
  exact this ( LeibnizExt_implies_Scott LE )

/-
**Necessary Existence of God** (Main Theorem, extended axioms):
□∃ᴱx. G(x) — necessarily, an ens perfectissimum exists.

This is the culmination of Leibniz's ontological argument. Under the extended
axioms, the compossibility of perfections leads not just to the *possibility* but
to the *necessity* of God's existence.

The proof follows the same structure as Scott's Theorem T3, which is possible
because the extended Leibniz axioms are equivalent to Scott's axioms.
-/
theorem Leibniz_NecessaryExistence {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LE : LeibnizAxiomsExt W ι R E Perf) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ EnsPerfectissimum Perf x v := by
  convert T3 _;
  exact LeibnizExt_implies_Scott LE

/-
**Modal Collapse** (under extended axioms): What is true is necessarily true.
This controversial consequence carries over from Scott's variant via the
equivalence of axiom systems.
-/
theorem Leibniz_ModalCollapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (LE : LeibnizAxiomsExt W ι R E Perf) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  convert ModalCollapse _;
  exact ι;
  apply E;
  exact Perf;
  exact LeibnizExt_implies_Scott LE

/-
**Consistency of extended axioms**: The extended Leibniz axiom system is satisfiable.
This follows from the consistency of Scott's axioms via the equivalence.
-/
theorem LeibnizAxiomsExt_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ LeibnizAxiomsExt W ι R E Perf := by
  obtain ⟨W, ι, R, E, P, hW, hι, h⟩ := ScottAxioms_consistent
  exact ⟨W, ι, R, E, P, hW, hι, Scott_implies_LeibnizExt h⟩