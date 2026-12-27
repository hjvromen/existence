/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# Plantinga's Modal Ontological Argument (1974)

This file formalizes Alvin Plantinga's modal version of the ontological argument for
the existence of God, as presented in:

  Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press.

## Key Concepts

Plantinga's argument is built on two central notions:

1. **Maximal Excellence**: An entity is maximally excellent in a world if it has
   certain great-making properties (omnipotence, omniscience, moral perfection) in
   that world. We leave this as an abstract predicate, following the standard
   logical reconstruction.

2. **Maximal Greatness**: An entity is maximally great if it *exists* and is maximally
   excellent in *every* possible world. This is the modal strengthening: a maximally
   great being couldn't fail to exist or be excellent — it must exist and be
   excellent *necessarily*.

## The Argument

The argument proceeds as follows in S5 modal logic:

1. **Axiom (Possibility Premise)**: It is possible that a maximally great being
   exists: `◇∃x. MaxGreat(x)`.
2. **From S5**: If ◇∃x. MaxGreat(x), then in some accessible world w₀, there
   exists an entity x₀ that exists and is maximally excellent in all worlds
   accessible from w₀.
3. **From S5 (equivalence relation)**: Every world is accessible from w₀, so x₀
   exists and is maximally excellent everywhere.
4. **Conclusion**: `□∃ᴱx. MaxExcellent(x)` — Necessarily, a maximally excellent
   being exists.

## Main Results

- **Theorem T1** (`plantinga_T1`): `□∃ᴱx. MaxExcellent(x)` — Necessarily, a
  maximally excellent being exists.
- **Theorem T2** (`plantinga_T2`): `□∃ᴱx. MaxGreat(x)` — Necessarily, a maximally
  great being exists.
- **Uniqueness** (`plantinga_uniqueness`): If maximal excellence determines identity,
  then at most one maximally great being exists in each world.
- **Consistency** (`PlantingaAxioms_consistent`): Plantinga's axioms are satisfiable.
- **No Modal Collapse** (`plantinga_no_modal_collapse`): Plantinga's axioms do not
  entail modal collapse, unlike Scott's variant.

## Comparison with Other Variants

Plantinga's argument is structurally simpler than the Gödelian variants:
- It does not use the notion of *positive properties* or *essence*.
- It does not quantify over properties at all — only over individuals.
- The key premise is a single possibility claim rather than a system of axioms about
  positivity.
- It avoids modal collapse because the axioms are much weaker.

The trade-off is that the possibility premise `◇∃x. MaxGreat(x)` is philosophically
substantive — it essentially encodes the conclusion in S5, since ◇□φ → □φ in S5.

## References

- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press, Ch. X.
- Plantinga, A. (1974). "The Ontological Argument from *The Nature of Necessity*."
  Reprinted in *The Analytic Theist: An Alvin Plantinga Reader*, ed. J. Sennett
  (Grand Rapids: Eerdmans, 1998), 50–71.
-/

open Modal

/-! ## Definitions -/

-- **Maximal excellence** is an abstract predicate representing the conjunction of
-- great-making properties (omnipotence, omniscience, moral perfection) that an
-- entity possesses in a given world. Left abstract following standard logical
-- reconstructions of Plantinga's argument.
-- MaxExcellent is a parameter, not defined here.

/-- **Maximal greatness**: An entity is maximally great at world w if it exists and
    is maximally excellent in every accessible world. This captures Plantinga's key
    insight that a truly great being couldn't merely *happen* to be excellent — it
    must *necessarily exist* and be excellent in every possible world.

    In free logic terms, maximal greatness entails necessary existence: the entity
    satisfies the existence predicate E in every accessible world, in addition to
    being maximally excellent there. -/
def MaxGreat {W : Type} (R : W → W → Prop) {ι : Type}
    (E : ι → W → Prop) (MaxExcellent : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ v, R w v → E x v ∧ MaxExcellent x v

/-! ## Plantinga's Axiom System -/

/-- **Plantinga's axiom system** for the modal ontological argument.

    The system consists of:
    - S5 frame conditions (reflexivity, symmetry, transitivity of accessibility)
    - An existence predicate E for free logic (actualist quantification)
    - The **possibility premise**: a maximally great being possibly exists

    This is deliberately minimal — the entire argument rests on a single
    substantive axiom (the possibility premise) together with S5. -/
structure PlantingaAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (MaxExcellent : ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Possibility Premise**: It is possible that a maximally great being exists.
      That is, there exists some accessible world where a maximally great entity
      exists (in the actualist sense). This is the single substantive axiom of
      Plantinga's argument. -/
  possibility : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ MaxGreat R E MaxExcellent x v

/-- **Plantinga's system with a unique maximally excellent being.** Maximal
    excellence includes omnipotence, so at most one existing individual can have
    it at a world. This is the version used in the frame classification. -/
structure PlantingaUniqueAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (MaxExcellent : ι → W → Prop) : Prop
    extends PlantingaAxioms W ι R E MaxExcellent where
  /-- At most one existing individual is maximally excellent. -/
  ME_unique : ∀ (w : W) (x y : ι), E x w → E y w →
    MaxExcellent x w → MaxExcellent y w → x = y

/-! ## Main Theorems -/

/-
**Theorem T1**: Necessarily, a maximally excellent being exists.

From the possibility premise and S5, we derive that in every accessible world,
there is an entity that is maximally excellent. The proof proceeds by:
1. Applying the possibility premise to get a world w₀ with a maximally great entity x₀.
2. Using S5 (symmetry + transitivity) to show every world v accessible from w is
   also accessible from w₀.
3. Concluding that x₀ exists and is maximally excellent at v by maximal greatness.
-/
theorem plantinga_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {MaxExcellent : ι → W → Prop} (PA : PlantingaAxioms W ι R E MaxExcellent) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ MaxExcellent x v := by
  intros w v hv;
  obtain ⟨ w₀, hw₀₁, x₀, hx₀₁, hx₀₂ ⟩ := PA.possibility w;
  exact ⟨ x₀, hx₀₂ v ( PA.R_trans _ _ _ ( PA.R_symm _ _ hw₀₁ ) hv ) |>.1, hx₀₂ v ( PA.R_trans _ _ _ ( PA.R_symm _ _ hw₀₁ ) hv ) |>.2 ⟩

/-
**Theorem T2**: Necessarily, a maximally great being exists.

This is the stronger version: not only does a maximally excellent being exist in
every world, but a maximally *great* being does — one that exists and is excellent
in all accessible worlds. The proof shows that the same witness x₀ from the
possibility premise is maximally great everywhere, because maximal greatness is
"world-independent" in S5 (the set of accessible worlds from any world is the same
equivalence class).
-/
theorem plantinga_T2 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {MaxExcellent : ι → W → Prop} (PA : PlantingaAxioms W ι R E MaxExcellent) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ MaxGreat R E MaxExcellent x v := by
  intro w v hv;
  obtain ⟨ v₁, hv₁, x, hx₁, hx₂ ⟩ := PA.possibility w;
  use x;
  -- From L in S5 (sym+trans), R v₁ v.
  have hv₁v : R v₁ v := by
    exact PA.R_trans _ _ _ ( PA.R_symm _ _ hv₁ ) hv;
  exact ⟨ hx₂ v hv₁v |>.1, fun u hu => hx₂ u ( PA.R_trans _ _ _ hv₁v hu ) ⟩

/-
**Uniqueness**: If maximal excellence determines identity (i.e., any two maximally
excellent entities in the same world are identical), then there is at most one
maximally great being in each world.
-/
theorem plantinga_uniqueness {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {MaxExcellent : ι → W → Prop} (PA : PlantingaAxioms W ι R E MaxExcellent)
    (h_unique : ∀ w : W, ∀ x y : ι, MaxExcellent x w → MaxExcellent y w → x = y) :
    ∀ w : W, ∀ x y : ι,
    MaxGreat R E MaxExcellent x w → MaxGreat R E MaxExcellent y w → x = y := by
  intros w x y hx hy;
  apply h_unique w x y;
  · exact hx w ( PA.R_refl w ) |>.2;
  · exact hy w ( PA.R_refl w ) |>.2

/-! ## Consistency -/

/-
**Consistency**: Plantinga's axioms are satisfiable.

We construct a simple model with one world and one entity that is maximally excellent
everywhere. This demonstrates that the axiom system is non-trivially consistent.
-/
theorem PlantingaAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PlantingaAxioms W ι R E ME := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun _ _ => True, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_⟩
  intro w
  refine ⟨w, trivial, (), trivial, ?_⟩
  intro u _
  exact ⟨trivial, trivial⟩

/-! ## No Modal Collapse

A key advantage of Plantinga's argument over Scott's variant: the axioms do NOT
entail modal collapse (the thesis that every truth is a necessary truth).
We demonstrate this by constructing a countermodel where the axioms hold but
some contingent proposition exists. -/

/-
**No Modal Collapse**: Plantinga's axioms do not entail modal collapse.

We construct a model with two worlds where a maximally great being exists, but
a contingent proposition holds in one world and not the other.
-/
theorem plantinga_no_modal_collapse :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  push_neg;
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact Bool;
  exact PUnit;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun _ _ => True;
  · constructor <;> tauto;
  · exact ⟨ fun w => w = Bool.true, Bool.true, rfl, Bool.false, trivial, by decide ⟩

/-! ## Connection to Scott's Variant

We show that Scott's axioms imply Plantinga's possibility premise when the
maximal excellence predicate is taken to be God-likeness. This demonstrates
that Plantinga's argument is strictly weaker than the Gödelian variants. -/

/-
**Scott implies Plantinga**: If we take `MaxExcellent = Godlike P` (having all
positive properties), then Scott's axioms imply Plantinga's possibility premise.
This follows directly from Scott's T3 (necessary existence of a God-like entity)
and the fact that God-like entities have necessary existence, ensuring they exist
in all accessible worlds.
-/
theorem scott_implies_plantinga {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    PlantingaAxioms W ι R E (Godlike P) := by
  use SA.R_refl, SA.R_symm, SA.R_trans;
  intro w
  obtain ⟨v, hv⟩ := T3 SA w w (SA.R_refl w);
  use w, SA.R_refl w, v, hv.left, fun u hu => by
    have := ModalCollapse SA ( fun w => E v w ) w hv.1 u hu; ( have := ModalCollapse SA ( fun w => Godlike P v w ) w hv.2 u hu; aesop; )
