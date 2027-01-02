/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# Additional Results from Scott's Axiom System

This file formalizes further consequences of Scott's axiom system, among them
results from Benzmüller & Scott (2025).

Most core theorems (T1–T3, Modal Collapse, Monotheism, PosTop, NegBot, Consistency)
are already proved in `ScottVariant.lean`. This file contains the remaining results:

## Main Results

- **Ultrafilter**: The collection of positive properties forms an ultrafilter (closed
  under supersets, finite intersections, and exactly one of φ or ¬φ is positive).
- **No Evil**: Necessarily, no entity possesses all non-positive properties.
- **Flipping**: Flipping a positive property yields a non-positive property, and vice versa.
-/

open Modal

/-! ## Ultrafilter Properties

The positive properties form a modal ultrafilter: they satisfy closure properties
analogous to an ultrafilter on a Boolean algebra. -/

/--
**Ultra property**: For every property φ, exactly one of φ and ¬φ is positive.
This follows directly from axiom A1.
-/
theorem ultra {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    (P φ w ∧ ¬ P (fun x v => ¬ φ x v) w) ∨
    (¬ P φ w ∧ P (fun x v => ¬ φ x v) w) := by
  intro w φ
  by_cases h : P φ w
  · left
    -- From A1: P(∼φ) → ¬P(φ). Contrapositive: P(φ) → ¬P(∼φ).
    exact ⟨h, fun h' => absurd h ((SA.A1 w φ).mpr h')⟩
  · right; exact ⟨h, (SA.A1 w φ).mp h⟩

/--
**Superset closure**: If φ is positive and φ necessarily entails ψ (for existing entities),
then ψ is positive. This is just axiom A2, restated for clarity.
-/
theorem superset_closure {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w :=
  SA.A2

/--
**Non-triviality**: The absurd property is not positive (i.e., ⊥ is not in the filter).
This is `NegBot` from `ScottVariant.lean`, re-exported for convenience.
-/
theorem non_triviality {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ¬ P (fun (_ : ι) (_ : W) => False) w :=
  NegBot SA

/-
**Intersection closure**: If φ and ψ are both positive, then their conjunction
(φ ∧ ψ) is positive (at least modally: if both are necessarily exemplified,
their conjunction is too).

More precisely: if P(φ) and P(ψ), then P(φ ∧ₘ ψ) where (φ ∧ₘ ψ)(x,w) = φ(x,w) ∧ ψ(x,w).
-/
theorem intersection_closure {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → P ψ w → P (fun x v => φ x v ∧ ψ x v) w := by
  intro w φ ψ hφ hψ;
  convert T1 SA w ( fun x v => φ x v ∧ ψ x v ) using 1;
  constructor <;> intro h;
  · exact fun _ => T1 SA w _ h;
  · have := SA.A2 w ( fun x v => Godlike P x v ) ( fun x v => φ x v ∧ ψ x v );
    apply this;
    · exact SA.A3 w;
    · exact fun v hv y hy hy' => ⟨ hy' φ ( SA.A4 w φ hφ v hv ), hy' ψ ( SA.A4 w ψ hψ v hv ) ⟩

/-! ## No Evil -/

/-
**No Evil**: Necessarily, no entity possesses all non-positive properties.

If an entity had every non-positive property, it would have the absurd property
(which is non-positive by `PosTop`), yielding a contradiction.
-/
theorem NoEvil {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ v, R w v →
    ¬ ∃ x, E x v ∧ ∀ φ : ι → W → Prop, ¬ P φ v → φ x v := by
  intro w v hv;
  rintro ⟨ x, hx₁, hx₂ ⟩;
  convert T1 SA v ( fun _ _ => False ) _;
  · aesop;
  · specialize hx₂ ( fun _ _ => False ) ; aesop

/-! ## Flipping -/

/-
**Flipping**: Double negation of a property preserves positivity.
If P(φ), then P(¬¬φ). (In classical logic, ¬¬φ is equivalent to φ.)
-/
theorem double_neg_pos {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (_SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → P (fun x v => ¬¬ φ x v) w := by
  intro w φ h
  have : (fun x v => ¬¬ φ x v) = φ := by ext x v; exact not_not
  rw [this]; exact h