/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Infrastructure.ModalLogic

/-!
# Gödel's Original Ontological Argument (1970) — Inconsistency

This file formalizes Gödel's original ontological argument as it appears in his 1970
manuscript, and proves that his axioms are **inconsistent**.

The inconsistency arises because Gödel's definition of essence does not require that
an essential property actually applies to the entity. This allows the "empty property"
`λx. ⊥` (which is false for all entities) to be an essence of every entity, leading
to a contradiction via the necessary existence axiom.

This inconsistency was discovered automatically by the theorem prover Leo-II
(Benzmüller & Woltzenlogel Paleo, "The inconsistency in Gödel's ontological argument:
a success story for AI in metaphysics", IJCAI 2016), and is discussed in Section 4.2 of
Benzmüller & Scott (2025).

## Scott's Fix

Scott's variant (formalized in `ScottVariant.lean`) fixes this by adding the conjunct
`φ x` to the definition of essence, requiring that essential properties actually apply
to the entity.
-/

open Modal

/-- Gödel's definition of essence (1970): φ is an essential property of x if
    every property ψ that x has is necessarily entailed by φ.

    **Note**: Unlike Scott's variant, this does NOT require `φ x`. This omission
    is what causes the inconsistency. -/
def GoedelEssence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (φ : ι → W → Prop) (x : ι) : W → Prop :=
  fun w => ∀ ψ : ι → W → Prop, ψ x w →
    ∀ v, R w v → ∀ y, E y v → φ y v → ψ y v

/-- Gödel's definition of necessary existence using Gödel's essence. -/
def GoedelNecExistence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ : ι → W → Prop, GoedelEssence R E φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v

/-- Gödel's axiom system from his 1970 manuscript. -/
structure GoedelAxioms (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- Axiom Ax2a: Either a property or its negation is positive (exclusive or). -/
  Ax2a : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
  /-- Axiom Ax4: Positive properties are closed under necessary entailment. -/
  Ax4 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  /-- Axiom Ax3: Necessary existence is a positive property. -/
  Ax3 : ∀ w : W, P (GoedelNecExistence R E) w

/-! ## The Inconsistency -/

/-- The empty essence lemma: Under Gödel's definition, the absurd property `λx.⊥`
    is an essence of every entity. This is because the condition `φ y v → ψ y v`
    is vacuously true when `φ = λx.⊥` (the premise is always false). -/
theorem empty_essence_lemma {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (x : ι) (w : W) :
    GoedelEssence R E (fun (_ : ι) (_ : W) => False) x w :=
  fun _ _ _ _ _ _ h => absurd h id

/-
From the empty essence lemma and reflexivity, necessary existence is absurd:
    no entity can have necessary existence.
-/
theorem NecEx_absurd {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (R_refl : ∀ w : W, R w w) (x : ι) (w : W) :
    GoedelNecExistence R E x w → False := by
  intro h;
  exact absurd ( h _ ( empty_essence_lemma R E _ _ ) _ ( R_refl _ ) ) ( by rintro ⟨_, _, h⟩; exact h )

/-
Gödel's axioms from his 1970 manuscript are **inconsistent**:
    we can derive `False` from them (given at least one world).

    The proof proceeds as follows:
    1. By the empty essence lemma, `λx.⊥` is an essence of every entity.
    2. By reflexivity and the definition of necessary existence, `NE x w → False`.
    3. By Ax3 (P NE) and Ax4 with the above, `P (λx.⊥)` holds.
    4. By Ax4 again (from `⊥ → ψ` vacuously), `P (λx.⊤)` holds.
    5. By Ax2a, `P (λx.⊤) → ¬P (λx.⊥)`, contradicting step 3.
-/
theorem Goedel_inconsistent {W : Type} {ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (GA : GoedelAxioms W ι R E P) (w : W) : False := by
  cases GA;
  rename_i h₁ h₂ h₃ h₄;
  have := h₃ w ( GoedelNecExistence R E ) ( fun _ _ => False ) ( h₄ w ) ?_;
  · -- We have `P (fun _ _ => False) w`. Using Ax4 with vacuous entailment,
    -- derive `P (fun _ _ => True) w`, then use Ax2a for contradiction.
    have hPbot := this
    have hPtop : P (fun (_ : ι) (_ : W) => True) w :=
      h₃ w (fun _ _ => False) (fun _ _ => True) hPbot (fun _ _ _ _ h => absurd h id)
    have hNotPbot : ¬ P (fun (_ : ι) (_ : W) => False) w := by
      rw [h₂ w (fun _ _ => False)]
      simp only [not_false_eq_true]
      exact hPtop
    exact hNotPbot hPbot
  · exact fun v _ y _ a_2 => NecEx_absurd (fun w => h₁ w) y v a_2
