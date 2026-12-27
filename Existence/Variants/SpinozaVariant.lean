/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.DescartesVariant
import Existence.Infrastructure.HistoricalUtils

/-!
# Spinoza's Ontological Argument (1677)

This file formalizes Baruch Spinoza's ontological argument for the existence of God,
as presented in:

  Spinoza, B. (1677). *Ethics*, Part I, Propositions 7 and 11.

## Historical Context

Spinoza's argument is deeply embedded in his metaphysical system. Unlike the other
ontological arguments formalized in this project, Spinoza's system involves a
distinctive ontology of *substance*, *attributes*, and *modes*. The key definitions
are:

- **Substance** (Def. 3): that which is in itself and is conceived through itself.
- **Attribute** (Def. 4): what the intellect perceives as constituting the essence
  of substance.
- **God** (Def. 6): a being consisting of infinitely many attributes, each of which
  expresses eternal and infinite essence.
- **Causa sui** (Def. 1): that whose essence involves existence.

Spinoza's Proposition 11 offers multiple proofs. The most formalizable is:

> (S1) Substance cannot be produced by anything else (Prop. 6).
> (S2) Therefore, substance is self-caused: its essence involves existence (Prop. 7).
> (S3) God is a substance with all attributes (Def. 6).
> (S4) Therefore, God necessarily exists (Prop. 11).

## Formalization Strategy

We follow Sub-strategy B from the plan — a richer axiomatization that introduces:
- `Attribute : (ι → W → Prop) → W → Prop` — a predicate on properties
- `SpinozaSubstance` — defined in terms of existence and attribute possession
- `SpinozaGod` — identified with substance (possessing all attributes)

The axiom system captures Spinoza's key propositions (Props. 5, 7) as axioms,
from which Proposition 11 (necessary existence of God) and Proposition 14
(uniqueness of substance) are derived.

## Main Results

- **Proposition 11** (`spinoza_prop11`): `□(∃ᴱx. SpinozaGod Attribute x)` —
  God necessarily exists.
- **Proposition 14** (`spinoza_prop14`): At most one substance exists per world
  (substance monism).
- **God is self-caused** (`spinoza_god_self_caused`): God is a necessary being
  (causa sui).
- **Consistency** (`SpinozaAxioms_consistent`): The axiom system is satisfiable.
- **No Modal Collapse** (`spinoza_no_modal_collapse`): Unlike Scott's system,
  Spinoza's axioms do not entail modal collapse.
- **Scott → Spinoza** (`scott_implies_spinoza`): Scott's axioms entail Spinoza's
  (setting Attribute := P). This makes Spinoza's system strictly weaker than Scott's.
- **Spinoza ↛ Scott** (`spinoza_not_implies_scott`): Spinoza's axioms do not
  entail Scott's (since Scott entails modal collapse but Spinoza does not).

## References

- Spinoza, B. (1677). *Ethics*. Part I: "Concerning God."
- Garrett, D. (1979). "Spinoza's 'Ontological' Argument." *The Philosophical Review*,
  88(2), 198–223.
- Benzmüller, C. & Paulson, L. C. (2014). "Quantified multimodal logics in simple
  type theory." *Logica Universalis*, 7(1), 7–20.
-/

open Modal

/-! ## Definitions -/

/-- **SpinozaSubstance**: An entity x is a substance at world w if it exists at w
    and possesses all attributes. This captures Spinoza's Def. 3: substance is
    "that which is in itself and is conceived through itself," formalized as an
    entity possessing every attribute (since attributes constitute the essence of
    substance).

    Note: This is a strong definition — it identifies substance with maximal
    attribute possession, which aligns with Spinoza's monistic conclusion that
    there is only one substance (God). -/
def SpinozaSubstance {W ι : Type} (E : ι → W → Prop)
    (Attribute : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => E x w ∧ ∀ φ, Attribute φ w → φ x w

/-- **SpinozaGod**: An entity x is God at world w if it is a substance at w.
    This directly captures Spinoza's Def. 6: "By God I understand a being
    absolutely infinite, i.e., a substance consisting of an infinity of
    attributes, each of which expresses an eternal and infinite essence."

    In our formalization, since `SpinozaSubstance` already requires possession of
    all attributes, `SpinozaGod = SpinozaSubstance`. This reflects Spinoza's
    monistic identification of God with the unique substance. -/
def SpinozaGod {W ι : Type} (E : ι → W → Prop)
    (Attribute : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  SpinozaSubstance E Attribute

/-! ## Spinoza's Axiom System -/

/-- **Spinoza's axiom system** for the ontological argument in *Ethics*, Part I.

    The system consists of S5 frame conditions together with axioms capturing
    Spinoza's key propositions about substance, attributes, and God.

    **Philosophical note:** Spinoza's Props. 5–7 are actually theorems in his
    system, derived from more primitive definitions and axioms. We axiomatize
    them directly for formalization purposes, noting that the philosophical
    work lies in accepting these principles. -/
structure SpinozaAxioms (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (Attribute : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom S_attr_nonempty**: There exists at least one attribute.
      This ensures the system is non-degenerate. Spinoza assumes God has
      "infinitely many" attributes; we require at least one. -/
  S_attr_nonempty : ∀ w : W, ∃ φ, Attribute φ w
  /-- **Axiom S_prop5** (Prop. 5): Two distinct substances cannot share an
      attribute. "In Nature, there cannot be two or more substances of the same
      nature, i.e., with the same attribute." In our formalization, where
      substance means possessing *all* attributes, this says any two
      substances at a world are identical. -/
  S_prop5 : ∀ w : W, ∀ x y : ι, SpinozaSubstance E Attribute x w →
    SpinozaSubstance E Attribute y w → x = y
  /-- **Axiom S_prop7** (Prop. 7): "It pertains to the nature of a substance to
      exist." Substance is necessarily substance: if a substance exists at one
      world, it is a substance at all accessible worlds. This combines Spinoza's
      Props. 6–7: substance cannot be produced by another thing (ontological
      independence) and its essence involves existence (causa sui).

      This is stronger than just necessary existence — it says that the substance
      retains all its attributes across worlds. -/
  S_prop7 : ∀ w : W, ∀ x : ι, SpinozaSubstance E Attribute x w →
    ∀ v, R w v → SpinozaSubstance E Attribute x v
  /-- **Axiom S_possible_substance**: It is possible for a substance to exist.
      This is the existential premise — analogous to the "possibility of God"
      premise in other ontological arguments. Spinoza argues for this via the
      impossibility of external causation, but we axiomatize it directly. -/
  S_possible_substance : ∀ w : W, ∃ v, R w v ∧ ∃ x, SpinozaSubstance E Attribute x v

/-! ## Core Theorems -/

/-- **Spinoza's Proposition 7** (derived form): A substance at world w is a
    necessary being — it exists at all accessible worlds. -/
theorem spinoza_substance_is_necessary {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (x : ι) (w : W) (hS : SpinozaSubstance E Attribute x w) :
    NecessaryBeing R E x w := by
  intro v hv
  exact (SA.S_prop7 w x hS v hv).1

/-- A substance at world w remains a substance at all accessible worlds. -/
theorem spinoza_substance_necessary {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (x : ι) (w : W) (hS : SpinozaSubstance E Attribute x w) :
    ∀ v, R w v → SpinozaSubstance E Attribute x v :=
  SA.S_prop7 w x hS

/-
**Spinoza's Proposition 11**: God necessarily exists.
    `□(∃ᴱx. SpinozaGod E Attribute x)`

    Proof: By S_possible_substance, there exists a world v₀ accessible from w
    where a substance x exists. By S_prop7, x remains a substance at all worlds
    accessible from v₀. For any world v accessible from w, by S5 (symmetry +
    transitivity), v is accessible from v₀, so x is a substance at v.
-/
theorem spinoza_prop11 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (w : W) :
    ∀ v, R w v → ∃ x, E x v ∧ SpinozaGod E Attribute x v := by
  cases' SA with hR_refl hR_symm hR_trans S_attr_nonempty S_prop5 S_prop7 S_possible_substance;
  intro v hv
  obtain ⟨v₀, hv₀w, x₀, hx₀⟩ := S_possible_substance w;
  exact ⟨ x₀, by have := S_prop7 v₀ x₀ hx₀ v ( hR_trans _ _ _ ( hR_symm _ _ hv₀w ) hv ) ; exact this.1, by have := S_prop7 v₀ x₀ hx₀ v ( hR_trans _ _ _ ( hR_symm _ _ hv₀w ) hv ) ; exact this ⟩

/-- **Spinoza's Proposition 14**: There is at most one substance at each world
    (substance monism). This follows directly from S_prop5. -/
theorem spinoza_prop14 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (w : W) (x y : ι)
    (hx : SpinozaSubstance E Attribute x w) (hy : SpinozaSubstance E Attribute y w) :
    x = y :=
  SA.S_prop5 w x y hx hy

/-- **God is self-caused**: Any entity that is God (= substance) at world w is a
    necessary being (causa sui). -/
theorem spinoza_god_self_caused {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (x : ι) (w : W) (hG : SpinozaGod E Attribute x w) :
    SelfCaused R E x w :=
  spinoza_substance_is_necessary SA x w hG

/-- **God is ontologically independent**: Any entity that is God at world w
    exists and is a necessary being. -/
theorem spinoza_god_independent {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (x : ι) (w : W) (hG : SpinozaGod E Attribute x w) :
    OntologicallyIndependent R E x w :=
  ⟨hG.1, spinoza_substance_is_necessary SA x w hG⟩

/-- At each world, there exists exactly one God (combining existence from Prop. 11
    and uniqueness from Prop. 14). -/
theorem spinoza_unique_god {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute)
    (v : W) (x y : ι)
    (hx : SpinozaGod E Attribute x v) (hy : SpinozaGod E Attribute y v) :
    x = y :=
  SA.S_prop5 v x y hx hy

/-! ## Consistency -/

/-
**Consistency of Spinoza's axioms**: There exists a model satisfying all of
    Spinoza's axioms. We construct a single-world model with one entity that
    possesses all attributes that hold for it.
-/
theorem SpinozaAxioms_consistent :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Attribute : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E Attribute := by
  use Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ _ => φ () ();
  constructor <;> simp
  · exact ⟨ fun _ _ => True, trivial ⟩
  ·
    tauto
  · exact ⟨ 1, 1, by unfold SpinozaSubstance; simp ⟩

/-! ## No Modal Collapse

Unlike Scott's system, Spinoza's axioms do not entail modal collapse (φ → □φ).
This is because Spinoza's axioms only constrain the existence and attribute
structure of *substance*, not the truth values of arbitrary propositions. -/

/-
**No Modal Collapse**: There exists a model of Spinoza's axioms where some
    proposition holds at one world but not another.
-/
theorem spinoza_no_modal_collapse :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Attribute : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E Attribute ∧
      ∃ (φ : W → Prop) (w : W), φ w ∧ ∃ v, R w v ∧ ¬ φ v := by
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact ULift Bool;
  exact PUnit;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun φ w => φ PUnit.unit w;
  · constructor <;> simp
    · exact ⟨ ⟨ fun _ _ => True, trivial ⟩, ⟨ fun _ _ => True, trivial ⟩ ⟩
    · unfold SpinozaSubstance; aesop
    · unfold SpinozaSubstance; aesop
  · exists fun w => w = 0, 0, rfl, 1

/-! ## Relationship with Scott's Axioms

Spinoza's axiom system is strictly weaker than Scott's. Scott's axioms entail
Spinoza's (by setting Attribute := P), but not vice versa (since Spinoza's
axioms do not entail modal collapse while Scott's do). -/

/-
**Scott → Spinoza**: Scott's axioms entail Spinoza's axioms when we identify
    attributes with positive properties (Attribute := P). Under this identification,
    substance = existing Godlike entity, and Spinoza's axioms follow from:
    - S_prop5: Monotheism (any two Godlike entities are identical)
    - S_prop7: modal collapse ensures substance persists trivially
    - S_possible_substance: T3 gives existence of Godlike entities
    - S_attr_nonempty: positive properties exist (e.g., fun _ _ => True)
-/
theorem scott_implies_spinoza {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    SpinozaAxioms W ι R E P := by
  refine' ⟨ SA.R_refl, SA.R_symm, SA.R_trans, _, _, _, _ ⟩;
  · exact fun w => by have := SA.A3 w; tauto;
  ·
    intro w x y hx hy;
    -- By definition of SpinozaSubstance, we know that x and y are Godlike.
    have hx_godlike : Godlike P x w := by
      exact hx.2
    have hy_godlike : Godlike P y w := by
      exact hy.2;
    by_cases h : P (fun z _ => z = x) w
    · exact (hy_godlike _ h).symm
    · exact absurd rfl (hx_godlike _ ((SA.A1 w (fun z _ => z = x)).mp h))
  · intro w x hx v hv; have := ModalCollapse SA; simp only [SpinozaSubstance] at *;
    specialize this ( fun w => E x w ∧ ∀ φ : ι → W → Prop, P φ w → φ x w ) w ⟨ hx.1, hx.2 ⟩ v hv ; aesop;
  · exact fun w => Coro SA w

/-
**Spinoza ↛ Scott**: Spinoza's axioms do not entail Scott's axioms. This
    follows from the fact that Scott's axioms entail modal collapse
    (`ModalCollapse`) while Spinoza's axioms do not (`spinoza_no_modal_collapse`).

    Concretely, we exhibit a model satisfying Spinoza's axioms where no choice
    of positive property predicate P satisfies Scott's axioms.
-/
theorem spinoza_not_implies_scott :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Attribute : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E Attribute ∧
      ¬ ∃ P, ScottAxioms W ι R E P := by
  obtain ⟨ W, ι, R, E, Attribute, h₁, h₂ ⟩ := spinoza_no_modal_collapse;
  refine' ⟨ W, ι, R, E, Attribute, h₁, _ ⟩;
  rintro ⟨ P, hP ⟩;
  obtain ⟨ φ, w, hw, v, hv, hv' ⟩ := h₂;
  exact hv' ( ModalCollapse hP φ w hw v hv )

/-! ## Relationship with Other Variants

Although Spinoza's axioms use different primitives, the conclusion — necessary
existence of God — is the same as in the other ontological arguments. We
establish connections where possible. -/

/-- **Spinoza → Malcolm conclusion**: Spinoza's axioms entail the conclusion of
    Malcolm's argument: God necessarily exists at all accessible worlds. -/
theorem spinoza_implies_malcolm_conclusion {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) (w : W) :
    ∀ v, R w v → ∃ x, E x v ∧ SpinozaGod E Attribute x v :=
  spinoza_prop11 SA w

/-- **Spinoza → Hartshorne conclusion**: Under Spinoza's axioms, if God possibly
    exists, then God necessarily exists. (Under Spinoza's axioms, God's possible
    existence is an axiom, so this is immediate.) -/
theorem spinoza_implies_hartshorne_style {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) (w : W)
    (_hPoss : ∃ v, R w v ∧ ∃ x, SpinozaGod E Attribute x v) :
    ∀ v, R w v → ∃ x, E x v ∧ SpinozaGod E Attribute x v :=
  spinoza_prop11 SA w

/-- **God at actual world**: Under Spinoza's axioms, God exists at the actual world
    (by reflexivity of S5). -/
theorem spinoza_god_actual {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) (w : W) :
    ∃ x, E x w ∧ SpinozaGod E Attribute x w :=
  spinoza_prop11 SA w w (SA.R_refl w)