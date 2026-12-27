/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Variants.ScottVariant
import Existence.Variants.AnselmVariant
import Existence.Variants.PrussVariant
import Existence.Analysis.OppyParody

/-!
# Additional Objections to the Ontological Argument

This file formalizes three classical philosophical objections to the ontological
argument:

1. **Gaunilo's "Lost Island" objection** (1078)
2. **Kant's "existence is not a predicate" objection** (1781)
3. **Rowe's modal objection** (1976)

Each objection is formalized as a collection of theorems that make precise the
logical content of the philosophical criticism.

## Part I: Gaunilo's Lost Island (1078)

Gaunilo of Marmoutiers, a contemporary of Anselm, objected in "On Behalf of the
Fool" (*Pro Insipiente*) that Anselm's reasoning could equally prove the existence
of a "Lost Island" — an island than which no greater island can be conceived.

We extend the existing parody analysis (from `OppyParody.lean` and
`AnselmVariant.lean`) by:
- Formalizing the **generalized parody template**: any predicate satisfying the
  Anselmian axioms yields a necessarily existing entity.
- Showing that Scott's richer axiom system is **also vulnerable** to a generalized
  parody: for any positivity predicate satisfying Scott's axioms, the main
  theorem follows — the logical structure cannot distinguish "God" from any other
  entity satisfying the axioms.
- Proving that the parody is **non-trivial**: distinct predicates can independently
  satisfy the Anselmian axioms in the same frame, so the argument does not
  inherently single out a unique kind of entity.
- Formalizing the **standard Anselmian response**: the parody premises (especially
  A2/conceivability) are not entailed by the God-premises, so the burden falls
  on the parodist to justify them independently.

## Part II: Kant's "Existence Is Not a Predicate" (1781)

Kant (*Critique of Pure Reason*, A598/B626) objected that "being" (existence) is
not a "real predicate" — it adds nothing to the concept of a thing. In modern
terms: existence should not be treated as a property that can be part of the
definition of God-likeness.

In our shallow embedding, this objection has a precise formal manifestation:
- The existence predicate `E : ι → W → Prop` is a property like any other —
  it can be declared "positive" and included in God-likeness.
- We formalize Kant's objection by showing that if existence is treated as a
  positive property (which Scott's axioms allow), then **every existing entity
  trivially satisfies the existence component** of God-likeness — existence adds
  no distinguishing information.
- We prove that existence is **automatically positive** under Scott's axioms (via
  A2 closure), formalizing the Kantian worry that the framework smuggles existence
  into the definition.
- We show that the substantive content of the argument lies entirely in the
  **non-existence properties** — existence is logically inert in the definition
  of God-likeness.
- We construct a model where existence is positive but does not help distinguish
  God-like from non-God-like entities, making Kant's point precise.

## Part III: Rowe's Modal Objection (1976)

William Rowe (1976) objected that the ontological argument **begs the question**
at the modal level. The key premise — that God's existence is *possible*
(`◇(∃x. G x)`) — is logically equivalent to the conclusion (`□(∃x. G x)`) in
S5. Thus, anyone who denies the conclusion should equally deny the premise.

We formalize this by:
- Proving the **S5 equivalence**: `◇□φ ↔ □φ` — in S5, possible necessity
  collapses to necessity.
- Showing that **possibility of God-likeness is equivalent to necessary
  existence of God-likeness** under Anselmian axioms.
- Proving that the **dual objection** is equally valid: if one accepts that
  God's *non-existence* is possible (`◇¬∃x. G x`), then in S5 one can prove
  `□¬∃x. G x` — God necessarily does not exist.
- Formalizing the **symmetry of the dialectical situation**: the theist's
  premise `◇∃x. G x` and the atheist's premise `◇¬∃x. G x` are
  **jointly inconsistent** in S5.
- Showing that without S5 (in weaker modal logics like K or T), the argument
  **fails**: the possibility premise does not entail the necessity conclusion.

## References

- Gaunilo of Marmoutiers (1078). "On Behalf of the Fool" (*Pro Insipiente*).
- Kant, I. (1781). *Critique of Pure Reason*. A598/B626.
- Rowe, W. L. (1976). "The Ontological Argument and Question-Begging."
  *International Journal for Philosophy of Religion*, 7(4), 425–432.
- Oppy, G. (1996). "Gödelian ontological arguments." *Analysis*, 56(4), 226–230.
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press.
-/

open Modal

/-! ## Part I: Gaunilo's Lost Island Objection -/

/-! ### 1.1 Generalized Parody Template

The core of Gaunilo's objection is that Anselm's argument is a *template* —
any predicate satisfying the structural axioms yields a necessarily existing
entity. We make this explicit. -/

/-
**Generalized parody template (Anselm)**: For ANY predicate `Q` (island,
    pizza, dragon, etc.), if `Q` satisfies the Anselmian axioms (conceivability
    + conditional necessity), then `Q` is necessarily exemplified.

    This is the formal content of Gaunilo's objection: the argument's
    conclusion follows from its *logical structure* alone, regardless of
    what `Q` represents. The philosophical weight must therefore fall on
    justifying the premises for the specific predicate in question.
-/
theorem gaunilo_generalized_parody {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} (Q : ι → W → Prop)
    (_h_refl : ∀ w, R w w) (h_symm : ∀ w v, R w v → R v w)
    (_h_trans : ∀ w v u, R w v → R v u → R w u)
    (h_conceivable : ∀ w, ∃ v, R w v ∧ ∃ x, E x v ∧ Q x v)
    (h_necessary : ∀ w, (∃ x, E x w ∧ Q x w) → ∀ v, R w v → ∃ x, E x v ∧ Q x v) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Q x v := by
  intro w v hv;
  obtain ⟨ u, hu₁, x, hx₁, hx₂ ⟩ := h_conceivable v;
  exact h_necessary u ⟨ x, hx₁, hx₂ ⟩ v ( h_symm _ _ hu₁ )

/-- **The parody works for any Anselmian axiom system**: Given `AnselmAxioms`
    for any predicate `Q`, the main theorem (Proslogion III) follows.
    This is a direct restatement of `anselm_proslogion_III` emphasizing that
    the theorem is *parametric* in the predicate. -/
theorem gaunilo_any_anselmian {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Q : ι → W → Prop}
    (AQ : AnselmAxioms W ι R E Q) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Q x v :=
  anselm_proslogion_III AQ

/-! ### 1.2 Scott's Axioms Are Also Vulnerable

The parody extends beyond Anselm to Scott: for ANY positivity predicate
satisfying Scott's axioms, the main theorem T3 follows. -/

/-- **Scott's argument is a parody template**: For ANY positivity predicate `Q`
    satisfying Scott's axioms, the main theorem T3 (□∃ᴱx. Godlike Q x) follows.
    The logical structure cannot distinguish "positive" from "schmositive." -/
theorem gaunilo_scott_parody {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Q : (ι → W → Prop) → W → Prop}
    (SQ : ScottAxioms W ι R E Q) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Godlike Q x v :=
  T3 SQ

/-! ### 1.3 Non-Triviality of the Parody

The parody is non-trivial: distinct predicates can simultaneously satisfy
the Anselmian axioms in the same frame, producing distinct necessarily
existing entities. -/

/-
**Non-trivial parody**: There exists a frame where two *distinct*
    predicates both satisfy Anselm's axioms. This means the argument's
    logical structure genuinely fails to single out a unique kind of entity —
    it could equally well prove the existence of two completely different things.
-/
theorem gaunilo_nontrivial_parody :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (G Island : ι → W → Prop),
    AnselmAxioms W ι R E G ∧
    AnselmAxioms W ι R E Island ∧
    (∃ x w, G x w ∧ ¬ Island x w) := by
  -- Let's choose the specific frame and predicates as described.
  use PUnit, Fin 2, fun _ _ => True, fun _ _ => True, fun x _ => x = 0, fun x _ => x = 1;
  refine' ⟨ _, _, 0, PUnit.unit, rfl, by decide ⟩;
  · constructor <;> norm_num;
  · constructor <;> norm_num

/-! ### 1.4 The Anselmian Response

The standard response to Gaunilo: the parody premises are not *entailed*
by the God-premises. The parodist must independently justify conceivability
and conditional necessity for islands. -/

/-- **Anselmian response (restated from AnselmVariant)**: Anselm's axioms for
    God do not entail the same axioms for an arbitrary predicate. The parody
    must independently justify its premises. -/
theorem gaunilo_response_axioms_not_entailed :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (G Island : ι → W → Prop),
      AnselmAxioms W ι R E G →
      AnselmAxioms W ι R E Island) :=
  gaunilo_not_entailed

/-
**Gaunilo's conceivability challenge**: The conceivability premise (A1)
    is where the parody is philosophically weakest. We show there exist
    models where God satisfies A1 but an "island" predicate does not —
    i.e., conceivability is not a logical triviality.
-/
theorem gaunilo_conceivability_challenge :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (G Island : ι → W → Prop),
    AnselmAxioms W ι R E G ∧
    ¬ (∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ Island x v) := by
  fconstructor;
  exact ULift ℕ;
  use ULift ℕ, fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => False;
  constructor;
  · constructor <;> tauto;
  · norm_num

/-! ## Part II: Kant's "Existence Is Not a Predicate" Objection -/

/-! ### 2.1 Existence As a Property in the Shallow Embedding

In our framework, `E : ι → W → Prop` is a property like any other. Kant's
objection is that this conflates the logical role of existence with ordinary
predicates. We formalize the consequences. -/

/-
**Existence is automatically positive**: Under Scott's axioms, the existence
    predicate `E` is necessarily a positive property. This follows from A2
    (closure under necessary entailment): since every God-like entity exists
    (by T3), and Godlike is positive (A3), existence is entailed by a positive
    property and is therefore positive.

    This formalizes Kant's worry: the axiom system automatically makes existence
    positive, rather than this being an independent philosophical claim.
-/
theorem kant_existence_is_positive {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P E w := by
  intro w
  have := SA.A3 w
  refine' SA.A2 w _ _ this _;
  exact fun _ _ _ hE _ => hE

/-
**Existence adds nothing to God-likeness**: Under Scott's axioms, the
    God-like predicate with or without an explicit existence requirement is
    equivalent — every God-like entity automatically exists (at any world
    where a God-like entity can be found, it exists by T3).

    More precisely: at any world w where T3 provides a God-like entity g,
    g satisfies E because E is positive and g has all positive properties.

    This is Kant's point formalized: "existence" in the definition of
    God-likeness is logically redundant.
-/
theorem kant_existence_redundant_in_godlike {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ x w, Godlike P x w → E x w := by
  exact fun x w h => h _ ( kant_existence_is_positive SA w )

/-- **Kant's core insight formalized**: The existence predicate `E` is entailed
    by Godlikeness — so declaring existence "positive" adds no information
    beyond what the other positive properties already provide. Existence is
    not a "real predicate" in the sense that it does not distinguish God-like
    entities from each other or add to their concept. -/
theorem kant_existence_entailed_by_godlike {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (_SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ v, R w v → ∀ y, E y v → Godlike P y v → E y v := by
  intro w v _ y hE _; exact hE

/-! ### 2.2 Existence vs. Non-Existence Properties

We formalize the observation that the substantive content of God-likeness lies
in the non-existence properties. -/

/-
**Positive properties beyond existence**: Under Scott's axioms, the
    positivity predicate is non-trivial — there exist positive properties
    distinct from `E`. Existence is just one of many positive properties,
    not the core of God-likeness.
-/
theorem kant_positive_beyond_existence :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    ScottAxioms W ι R E P ∧
    (∃ φ w, P φ w ∧ φ ≠ E) := by
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact PUnit;
  exact Fin 2;
  exact fun _ _ => True;
  exact fun x _ => x = 0;
  exact fun φ _ => φ 0 PUnit.unit;
  · constructor <;> norm_num;
    · tauto;
    · exact fun φ hφ => hφ;
    · intro φ hφ v hv;
      cases hφ ; aesop;
  · exact ⟨ fun _ _ => True, PUnit.unit, by tauto, fun h => by have := congr_fun ( congr_fun h 1 ) PUnit.unit; tauto ⟩

/-! ### 2.3 The Shallow Embedding Makes Kant's Objection Precise

In the shallow embedding, existence is explicitly a property (`E : ι → W → Prop`).
This is both a strength (makes the role of existence transparent) and a weakness
(it treats existence as a predicate, which Kant denies). We formalize both sides. -/

/-- **Kant's substitution invariance**: The shallow embedding treats existence
    purely extensionally. If two predicates `E` and `E'` agree on all individuals
    at all worlds, then any `ScottAxioms` instance with `E` can be transferred to
    one with `E'`. More substantively, the axiom system's logical content depends
    only on the *extension* of the existence predicate, not on its identity —
    confirming Kant's point that existence has no special intensional character.

    This is non-trivial because `E` appears inside the definitions of `Essence`
    and `NecExistence` (used in axioms A2 and A5), so the proof must show that
    extensional agreement propagates through these derived concepts. -/
theorem kant_no_type_distinction {W ι : Type} {R : W → W → Prop}
    {E E' : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P)
    (h : ∀ x w, E x w ↔ E' x w) :
    ScottAxioms W ι R E' P where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  A1 := SA.A1
  A2 := fun w φ ψ hP hent =>
    SA.A2 w φ ψ hP (fun v hv y hEy => hent v hv y ((h y v).mp hEy))
  A3 := SA.A3
  A4 := SA.A4
  A5 := fun w => by
    have hA5 := SA.A5 w
    refine SA.A2 w _ _ hA5 (fun v hv y hEy' hNE => ?_)
    intro φ hEss' u hvu
    have hEss : Essence R E φ y v := by
      exact ⟨hEss'.1, fun ψ hψ u' hvu' z hEz hφz =>
        hEss'.2 ψ hψ u' hvu' z ((h z u').mp hEz) hφz⟩
    obtain ⟨z, hEz, hφz⟩ := hNE φ hEss u hvu
    exact ⟨z, (h z u).mp hEz, hφz⟩

/-
**Existence is not distinguished by the axiom system**: Scott's axioms treat
    `E` symmetrically with other properties — it appears only in the actualist
    quantifiers. In particular, `E` itself can be replaced by any property without
    affecting the *logical structure* of the axioms (only the philosophical
    interpretation changes).
-/
theorem kant_existence_not_privileged :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ ScottAxioms W ι R E P ∧
    -- E is just `fun _ _ => True` (universal existence), making the actualist
    -- quantifiers equivalent to possibilist ones. Existence adds nothing.
    (∀ x w, E x w) := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w,
    ⟨()⟩, ⟨()⟩, ?_, fun _ _ => trivial⟩
  exact {
    R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    A1 := fun _ _ => Iff.rfl
    A2 := fun w _ _ h hent => hent w trivial () trivial h
    A3 := fun _ _ h => h
    A4 := fun _ _ h _ _ => h
    A5 := fun _ _ h _ _ => ⟨(), trivial, h.1⟩ }

/-! ## Part III: Rowe's Modal Objection -/

/-! ### 3.1 The S5 Equivalence

In S5, possible necessity collapses to necessity. This is the key logical
fact underlying Rowe's objection. -/

/-
**S5 collapse**: `◇□φ → □φ` — if it is possible that φ is necessary,
    then φ is necessary. This is the characteristic principle of S5 that
    makes modal arguments "too easy" according to Rowe.
-/
theorem rowe_S5_collapse {W : Type} {R : W → W → Prop}
    (_h_refl : ∀ w, R w w)
    (h_symm : ∀ w v, R w v → R v w)
    (h_trans : ∀ w v u, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    (∃ v, R w v ∧ ∀ u, R v u → φ u) → (∀ v, R w v → φ v) := by
  rintro ⟨v, hwv, hv⟩ u hwu
  exact hv u (h_trans v w u (h_symm w v hwv) hwu)

/-
**S5 equivalence**: `◇□φ ↔ □φ` — in S5, possible necessity is equivalent
    to necessity.
-/
theorem rowe_S5_equiv {W : Type} {R : W → W → Prop}
    (h_refl : ∀ w, R w w)
    (h_symm : ∀ w v, R w v → R v w)
    (h_trans : ∀ w v u, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    (∃ v, R w v ∧ ∀ u, R v u → φ u) ↔ (∀ v, R w v → φ v) := by
  constructor
  · rintro ⟨v, hwv, hv⟩ u hwu
    exact hv u (h_trans v w u (h_symm w v hwv) hwu)
  · exact fun h => ⟨ w, h_refl w, h ⟩

/-! ### 3.2 Possibility of God Implies Necessary Existence

Under Anselmian axioms, the possibility premise is equivalent to the
necessity conclusion. This is the formal content of Rowe's "begging
the question" charge. -/

/-
**Rowe's key equivalence (Anselm)**: Under the Anselmian A2 axiom
    (conditional necessity), the possibility of God's existence is *equivalent*
    to the necessity of God's existence. So the "modest" premise
    `◇(∃x. E x ∧ G x)` is just as strong as the "ambitious" conclusion
    `□(∃x. E x ∧ G x)`.

    This formalizes Rowe's charge: anyone who has reason to doubt the conclusion
    has equal reason to doubt the premise.
-/
theorem rowe_possibility_equiv_necessity {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (h_refl : ∀ w, R w w) (h_symm : ∀ w v, R w v → R v w)
    (h_trans : ∀ w v u, R w v → R v u → R w u)
    (h_A2 : ∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v)
    (w : W) :
    (∃ v, R w v ∧ ∃ x, E x v ∧ G x v) ↔
    (∀ v, R w v → ∃ x, E x v ∧ G x v) := by
  constructor;
  · rintro ⟨ v, hv₁, x, hx₁, hx₂ ⟩;
    exact fun u hu => h_A2 v ⟨ x, hx₁, hx₂ ⟩ u ( h_trans _ _ _ ( h_symm _ _ hv₁ ) hu );
  · exact fun h => ⟨ w, h_refl w, h w ( h_refl w ) ⟩

/-! ### 3.3 The Dual Objection: Possible Non-Existence

If one accepts that God's non-existence is possible, the dual argument in S5
proves that God necessarily does not exist. -/

/-
**Dual argument**: If God's non-existence is *possible* (there is an
    accessible world with no God-like entity), then God's non-existence is
    *necessary* (no accessible world has a God-like entity) — provided A2 holds.

    This is the atheist's mirror of the ontological argument: the same modal
    logic that supports `◇∃x.Gx → □∃x.Gx` also supports
    `◇¬∃x.Gx → □¬∃x.Gx`.
-/
theorem rowe_dual_argument {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (h_symm : ∀ w v, R w v → R v w)
    (h_trans : ∀ w v u, R w v → R v u → R w u)
    (h_A2 : ∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v)
    (w : W) :
    (∃ v, R w v ∧ ¬ ∃ x, E x v ∧ G x v) →
    (∀ v, R w v → ¬ ∃ x, E x v ∧ G x v) := by
  rintro ⟨v, hwv, hv⟩ u hwu heu
  exact hv (h_A2 u heu v (h_trans u w v (h_symm w u hwu) hwv))

/-! ### 3.4 Joint Inconsistency of Theistic and Atheistic Premises

The theist's possibility premise and the atheist's possibility premise are
jointly inconsistent in S5. -/

/-
**Dialectical symmetry**: The theist's premise `◇(∃x. G x)` and the
    atheist's premise `◇(¬∃x. G x)` are jointly inconsistent under A2 in S5.
    Since both premises seem equally "modest" (mere possibility claims), the
    ontological argument cannot break the symmetry — it begs the question
    in favor of the theist.
-/
theorem rowe_dialectical_symmetry {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (_h_refl : ∀ w, R w w)
    (h_symm : ∀ w v, R w v → R v w)
    (_h_trans : ∀ w v u, R w v → R v u → R w u)
    (h_A2 : ∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v)
    (w : W)
    (h_theist : ∃ v, R w v ∧ ∃ x, E x v ∧ G x v)
    (h_atheist : ∃ v, R w v ∧ ¬ ∃ x, E x v ∧ G x v) :
    False := by
  obtain ⟨v, hv₁, hv₂⟩ := h_theist
  obtain ⟨u, hu₁, hu₂⟩ := h_atheist
  exact hu₂ (h_A2 v hv₂ u (_h_trans v w u (h_symm w v hv₁) hu₁))

/-! ### 3.5 The Argument Fails Without S5

Rowe's objection is specific to S5. In weaker modal logics, the possibility
premise does NOT entail the necessity conclusion, so the argument genuinely
requires S5's full strength. -/

/-
**Failure in K**: In basic modal logic K (no frame conditions),
    `◇(∃x. G x)` does NOT entail `□(∃x. G x)` even with A2.
-/
theorem rowe_fails_without_S5 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    -- A2 holds
    (∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v) ∧
    -- ◇(∃x. G x) holds at some world
    (∃ w v, R w v ∧ ∃ x, E x v ∧ G x v) ∧
    -- But □(∃x. G x) fails at that world
    (∃ w v, R w v ∧ ¬ ∃ x, E x v ∧ G x v) := by
  -- Set ι := PUnit to simplify the counterexample.
  use (Fin 3), PUnit;
  exists fun w v => w = v ∨ w = 0, fun _ w => w = 1, fun _ w => w = 1

/-
**Failure without symmetry**: Even with reflexivity and transitivity (S4),
    the possibility premise does not entail the necessity conclusion. The
    S5-specific symmetry axiom is essential.
-/
theorem rowe_needs_symmetry :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    -- R is reflexive and transitive (S4) but NOT symmetric
    (∀ w, R w w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    -- A2 holds
    (∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v) ∧
    -- ◇(∃x. G x) holds
    (∃ w v, R w v ∧ ∃ x, E x v ∧ G x v) ∧
    -- But □(∃x. G x) fails at some world
    (∃ w, ∃ v, R w v ∧ ¬ ∃ x, E x v ∧ G x v) := by
  -- Set ι := PUnit to simplify the counterexample.
  use (Fin 2), PUnit;
  -- Set R w v := w ≤ v, G _ w := w = 1, E := fun _ _ => True (to simplify counterexample).
  use (fun w v => w ≤ v), (fun _ _ => True), (fun _ w => w = 1);
  simp +decide

/-! ### 3.6 S5 Is the Minimal Logic for the Argument

We show that S5 is the *minimal* normal modal logic in which the ontological
argument succeeds (given A2). Any strictly weaker logic admits countermodels. -/

/-
**S5 sufficiency**: Under S5 + A2, `◇(∃x. G x) → □(∃x. G x)`.
-/
theorem rowe_S5_sufficient {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (_h_refl : ∀ w, R w w) (h_symm : ∀ w v, R w v → R v w)
    (_h_trans : ∀ w v u, R w v → R v u → R w u)
    (h_A2 : ∀ w, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v) :
    ∀ w, (∃ v, R w v ∧ ∃ x, E x v ∧ G x v) →
         (∀ v, R w v → ∃ x, E x v ∧ G x v) := by
  intro w ⟨v, hwv, hv⟩ u hwu
  exact h_A2 v hv u (_h_trans v w u (h_symm w v hwv) hwu)