/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# Sobel's and Hájek's Objections to the Ontological Argument

This file formalizes the objections of Sobel (1987, 2004) and Hájek (2002)
to Gödel's/Scott's ontological argument. These are among the most important
philosophical critiques of the formal argument.

## Sobel's Objection: Modal Triviality

Sobel (1987, 2004) observed that **modal collapse** (`φ → □φ`, proved in
`ScottVariant.lean`) makes the entire modal framework trivial. Under Scott's
axioms:

1. **Necessity collapses**: `□φ ↔ φ` — a proposition is necessary iff it is true.
2. **Possibility collapses**: `◇φ ↔ φ` — a proposition is possible iff it is true.
3. **No contingency**: There are no contingent truths — every truth is necessary,
   and every falsehood is impossible.

This means the modal logic collapses to classical propositional logic, and the
"necessarily exists" conclusion `□(∃ᴱx. G x)` says no more than `∃ᴱx. G x`.
The modal operators become redundant.

## Hájek's Objection: The Argument Proves Too Much

Hájek (2002) argued that the ontological argument "proves too much" in
several senses:

1. **All properties of God are necessary**: Any property that a God-like entity
   happens to have becomes a necessary property of every God-like entity.
   This means God could not have been different in *any* respect.

2. **Necessary exemplification of all positive properties**: Every positive
   property is necessarily exemplified — not just necessary existence and
   God-likeness, but *every* positive property individually.

3. **Necessary truth of all truths**: Via modal collapse, every true
   proposition (not just those about God) becomes necessarily true.
   The argument's power is excessive: it "proves" that the actual world is
   the only possible world (up to modal equivalence).

4. **Property rigidity**: God-like entities are "modally rigid" — they have
   exactly the same properties in every world. This eliminates divine freedom,
   since God could not have chosen to act differently.

## Main Results

- `sobel_box_iff` : □φ ↔ φ — necessity is equivalent to truth
- `sobel_dia_iff` : ◇φ ↔ φ — possibility is equivalent to truth
- `sobel_no_contingency` : ¬(φ w ∧ ∃ v, R w v ∧ ¬φ v) — no contingent truths
- `sobel_modal_trivial` : □φ w ↔ ◇φ w — necessity and possibility coincide
- `hajek_god_properties_necessary` : God-like properties persist across worlds
- `hajek_all_positive_necessary` : Every positive property is necessarily exemplified
- `hajek_proves_too_much` : Any true proposition is necessary (reformulation)
- `hajek_property_rigidity` : God-like entities are modally rigid
- `hajek_no_divine_freedom` : God-like entities have no contingent properties

## References

- Sobel, J. H. (1987). "Gödel's ontological proof." In *On Being and Saying:
  Essays for Richard Cartwright*, ed. J. J. Thomson. MIT Press.
- Sobel, J. H. (2004). *Logic and Theism*. Cambridge University Press, Ch. 4.
- Hájek, P. (2002). "A new small emendation of Gödel's ontological proof."
  *Studia Logica*, 71, 149–164.
-/

open Modal

/-! ## Part I: Sobel's Objection — Modal Triviality -/

/-! ### Necessity Collapse

Under Scott's axioms, `□φ` holds if and only if `φ` holds. The forward
direction (`□φ → φ`) is just the T axiom (reflexivity of accessibility).
The backward direction (`φ → □φ`) is modal collapse. Together, the box
operator becomes a no-op. -/

/-
**Sobel's necessity collapse**: □φ ↔ φ.

    Under Scott's axioms, necessity is equivalent to truth. The forward
    direction is the T axiom; the backward direction is modal collapse.
    This means `□(∃ᴱx. G x)` (the main theorem T3) says nothing more
    than `∃ᴱx. G x`.
-/
theorem sobel_box_iff {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (φ : W → Prop) (w : W) :
    (∀ v, R w v → φ v) ↔ φ w := by
  constructor
  · exact fun h => h w (SA.R_refl w)
  · exact fun a v a_1 => ModalCollapse SA φ w a v a_1

/-
**Sobel's possibility collapse**: ◇φ ↔ φ.

    Under Scott's axioms, possibility is equivalent to truth. The forward
    direction uses the fact that any possibly-true proposition is actually true
    (via modal collapse applied contrapositively). The backward direction uses
    reflexivity.

    Combined with `sobel_box_iff`, this shows that the modal operators are
    entirely redundant.
-/
theorem sobel_dia_iff {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (φ : W → Prop) (w : W) :
    (∃ v, R w v ∧ φ v) ↔ φ w := by
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    exact ModalCollapse SA φ v hv₂ w (SA.R_symm w v hv₁)
  · exact fun h => ⟨w, SA.R_refl w, h⟩

/-
**Sobel's no-contingency theorem**: There are no contingent truths.

    A contingent truth is a proposition that is true but not necessary — i.e.,
    true at the actual world but false at some accessible world. Under Scott's
    axioms, no such proposition exists: if φ is true at w, it is true at all
    accessible worlds (by modal collapse).
-/
theorem sobel_no_contingency {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (φ : W → Prop) (w : W) :
    ¬ (φ w ∧ ∃ v, R w v ∧ ¬ φ v) := by
  rintro ⟨hφ, v, hRwv, hNotφ⟩
  exact hNotφ (ModalCollapse SA φ w hφ v hRwv)

/-
**Modal triviality**: □φ ↔ ◇φ — necessity and possibility coincide.

    In normal modal logic, □φ → ◇φ always holds (in reflexive frames), and
    the converse (◇φ → □φ) characterizes the trivial frame. Under Scott's
    axioms, the frame is effectively trivial: possibility equals necessity.
-/
theorem sobel_modal_trivial {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (φ : W → Prop) (w : W) :
    (∀ v, R w v → φ v) ↔ (∃ v, R w v ∧ φ v) := by
  rw [sobel_box_iff SA, sobel_dia_iff SA]

/-
**Sobel's T3 deflation**: The main theorem T3 (□∃ᴱx. G x) reduces to the
    non-modal assertion that a God-like entity actually exists (at any given world).

    This formalizes Sobel's central critique: the impressive-sounding "necessarily,
    a God-like entity exists" collapses to the mundane "a God-like entity exists,"
    stripping the argument of its modal force.
-/
theorem sobel_T3_deflated {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) :
    (∃ x, E x w ∧ Godlike P x w) :=
  T3 SA w w (SA.R_refl w)

/-! ## Part II: Hájek's Objection — The Argument Proves Too Much -/

/-! ### All Properties of God Are Necessary

Hájek observed that modal collapse, combined with the existence of a God-like
entity, forces every property of God to be a *necessary* property. God could
not have been different in any respect. -/

/-
**Hájek: God's properties are necessary.** If a God-like entity g has
    property φ at world w, then g has φ at every accessible world.

    This follows immediately from modal collapse applied to `φ g`. The
    philosophical import is devastating: it means God has no contingent
    properties. Every feature of God — even seemingly contingent ones like
    "created the universe at time t" — would be necessary.
-/
theorem hajek_god_properties_necessary {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (g : ι) (w : W)
    (_hG : Godlike P g w) (φ : ι → W → Prop) :
    φ g w → ∀ v, R w v → φ g v :=
  ModalCollapse SA (fun u => φ g u) w

/-
**Hájek: All positive properties are necessarily exemplified.** Not just
    God-likeness and necessary existence, but *every* positive property is
    necessarily instantiated by some existing entity.

    This shows the argument proves far more than intended: it doesn't just
    establish God's necessary existence, but the necessary exemplification of
    every positive property individually.
-/
theorem hajek_all_positive_necessary {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop, P φ w →
    ∀ v, R w v → ∃ x, E x v ∧ φ x v := by
  intro w φ hPφ v hv
  obtain ⟨x, hEx, hGx⟩ := T3 SA w v hv
  exact ⟨x, hEx, hGx φ (SA.A4 w φ hPφ v hv)⟩

/-- **Hájek: The argument proves too much.** Every true proposition (about
    anything, not just God) is necessarily true. This is a restatement of
    modal collapse in Hájek's framing: the argument's axioms have the
    unintended consequence of making *all* of reality necessary, not just
    God's existence.

    Hájek emphasized that this makes the axiom system implausible: we surely
    want to maintain that some truths are contingent (e.g., "it rained
    yesterday"), yet the axioms force every truth to be necessary. -/
theorem hajek_proves_too_much {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (φ : W → Prop) (w : W) :
    φ w → ∀ v, R w v → φ v :=
  ModalCollapse SA φ w

/-! ### Property Rigidity

Hájek noted that God-like entities are "modally rigid" — they have exactly the
same properties in every world where they exist. This eliminates any notion of
divine freedom or contingent divine action. -/

/-
**Hájek: Property rigidity of God-like entities.** If g is God-like at
    world w, then g has exactly the same properties at every accessible world v.

    The proof uses modal collapse: if φ(g,w) holds, then φ(g,v) for all
    accessible v (and conversely by symmetry). This means the "possible world"
    framework adds no information about God — God is the same in every world.
-/
theorem hajek_property_rigidity {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (g : ι) (w v : W) (hRwv : R w v)
    (_hG : Godlike P g w) (φ : ι → W → Prop) :
    φ g w ↔ φ g v := by
  constructor
  · exact fun h => ModalCollapse SA (fun u => φ g u) w h v hRwv
  · exact fun h => ModalCollapse SA (fun u => φ g u) v h w (SA.R_symm w v hRwv)

/-
**Hájek: No divine freedom.** A God-like entity has no contingent properties —
    every property it has, it has necessarily, and every property it lacks, it
    lacks necessarily.

    This is the formal expression of Hájek's critique that the argument proves
    "too much": not only does God necessarily exist, but God necessarily has
    every property it actually has. There is no possible world where God exists
    but acts differently.
-/
theorem hajek_no_divine_freedom {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (g : ι) (w : W)
    (_hG : Godlike P g w) (φ : ι → W → Prop) :
    (φ g w → ∀ v, R w v → φ g v) ∧ (¬ φ g w → ∀ v, R w v → ¬ φ g v) :=
  ⟨ModalCollapse SA (fun u => φ g u) w, ModalCollapse SA (fun u => ¬ φ g u) w⟩

/-! ### Hájek: God-like Entities Are Identical Across Worlds

A further consequence: if God-like entities exist in two different worlds, they
must share all properties (combining monotheism with modal collapse). -/

/-
**Cross-world identity of God-like entities.** If g is God-like at w and g'
    is God-like at an accessible world v, then g and g' have exactly the same
    properties at every world.

    This combines Monotheism (God-like entities at the same world share
    properties) with modal collapse (properties at one world transfer to all
    worlds). The result is a very strong form of theological uniqueness.
-/
theorem hajek_cross_world_identity {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (g g' : ι) (w v : W) (hRwv : R w v)
    (hG : Godlike P g w) (hG' : Godlike P g' v) (φ : ι → W → Prop) :
    φ g w ↔ φ g' w := by
  -- Transfer God-likeness of g to v via modal collapse
  have hGv : Godlike P g v :=
    (hajek_property_rigidity SA g w v hRwv hG (Godlike P)).mp hG
  -- Transfer God-likeness of g' to w via modal collapse (reverse direction)
  have hG'w : Godlike P g' w :=
    ModalCollapse SA (fun u => Godlike P g' u) v hG' w (SA.R_symm w v hRwv)
  -- Now both g and g' are God-like at w, so Monotheism applies
  exact Monotheism SA g g' w hG hG'w φ

/-! ## Part III: Connections and Consequences -/

/-
**Sobel–Hájek combined critique**: Under Scott's axioms, the set of
    propositions true at any world is the *same* at every accessible world.
    This means the S5 frame effectively has only one "truth value assignment"
    — all worlds are propositionally identical.

    Formally: for any worlds w, v with R w v, and any proposition φ,
    φ w ↔ φ v.
-/
theorem sobel_hajek_worlds_identical {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (φ : W → Prop) (w v : W) (hRwv : R w v) :
    φ w ↔ φ v := by
  constructor
  · exact fun h => ModalCollapse SA φ w h v hRwv
  · exact fun h => ModalCollapse SA φ v h w (SA.R_symm w v hRwv)

/-
**The argument's conclusion is trivially equivalent to its consequence.**
    The "deep" theorem T3 (□∃ᴱx. G x) is equivalent to the "shallow" claim
    (∃ᴱx. G x) under the axioms — the □ adds nothing. This is arguably the
    most damaging formal consequence for the philosophical argument, since the
    entire point of the ontological argument is to establish *necessary*
    existence, which is supposed to be stronger than mere existence.
-/
theorem T3_iff_exists {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) :
    (∀ v, R w v → ∃ x, E x v ∧ Godlike P x v) ↔
    (∃ x, E x w ∧ Godlike P x w) :=
  sobel_box_iff SA (fun v => ∃ x, E x v ∧ Godlike P x v) w
