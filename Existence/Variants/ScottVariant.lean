/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Infrastructure.ModalLogic

/-!
# Scott's Variant of Gödel's Ontological Argument

This file formalizes Scott's variant of Gödel's ontological argument for the
existence of God, following Section 5 of Benzmüller & Scott (2025).

Scott's variant fixes an inconsistency in Gödel's original 1970 manuscript by
requiring that essential properties actually apply to the entity in question.

## Main Result

**Theorem T3**: `□(∃ᴱ x. G x)` — Necessarily, a God-like entity exists.
-/

open Modal

/-! ## Definitions -/

/-- Definition of God-like: An entity x is God-like if it possesses all positive properties. -/
def Godlike {W ι : Type} (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ, P φ w → φ x w

/-- Definition of Essence: φ is an essential property of x if φ applies to x and
    every property ψ that x has is necessarily entailed by φ (for all existing entities). -/
def Essence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (φ : ι → W → Prop) (x : ι) : W → Prop :=
  fun w => φ x w ∧ ∀ ψ : ι → W → Prop, ψ x w →
    ∀ v, R w v → ∀ y, E y v → φ y v → ψ y v

/-- Definition of Necessary Existence: x has necessary existence if all essences of x
    are necessarily exemplified. -/
def NecExistence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ : ι → W → Prop, Essence R E φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v

/-! ## Scott's Axiom System -/

/-- Scott's axiom system bundles all the axioms and S5 properties together. -/
structure ScottAxioms (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- Axiom A1: A property is non-positive iff its negation is positive. -/
  A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
  /-- Axiom A2: Positive properties are closed under necessary entailment. -/
  A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  /-- Axiom A3: Being God-like is a positive property. -/
  A3 : ∀ w : W, P (Godlike P) w
  /-- Axiom A4: Positive properties are necessarily positive. -/
  A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v
  /-- Axiom A5: Necessary existence is a positive property. -/
  A5 : ∀ w : W, P (NecExistence R E) w

/-! ## Theorems -/

/-
Theorem T1: Positive properties are possibly exemplified.
-/
theorem T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  intro w φ hPφ
  by_contra h
  push_neg at h
  have hent : ∀ v, R w v → ∀ y, E y v → φ y v → (fun x v => ¬ φ x v) y v := by
    intro v hv y hy hφ
    exact h v hv y hy
  exact absurd hPφ ((SA.A1 w φ).mpr (SA.A2 w φ _ hPφ hent))

/-
Corollary: A God-like entity possibly exists.
-/
theorem Coro {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v := by
  have := SA.A3;
  have := @T1;
  exact fun w => this SA w _ ( by solve_by_elim )

/-
Theorem T2: Being God-like is an essence of any God-like entity.
-/
theorem T2 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ x : ι,
    Godlike P x w → Essence R E (Godlike P) x w := by
  intros w x hx
  unfold Essence;
  refine' ⟨ hx, _ ⟩;
  -- Assume that ψ x w holds.
  intro ψ hψ v hv y hy hGodly
  by_contra h_contra;
  -- By A1, since ψ x w holds, ¬P (fun x v => ¬ψ x v) w.
  have h_not_P : ¬P (fun x v => ¬ψ x v) w := by
    exact fun h => hψ |> fun hψ => by have := hx _ h; aesop;
  have h_P : P ψ v := by
    exact SA.A4 _ _ ( by have := SA.A1 w ψ; tauto ) _ hv;
  exact h_contra ( hGodly ψ h_P )

/-
Theorem T3 (Main Theorem): Necessarily, a God-like entity exists.

This is the culmination of the ontological argument: from the axioms, we derive
that in every accessible world, there exists a God-like entity.
-/
theorem T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Godlike P x v := by
  -- Assume w is any world.
  intro w;
  -- By Coro SA, at w there exists v₀ with R w v₀ and x₀ with E x₀ v₀ ∧ Godlike P x₀ v₀.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, R w v₀ ∧ ∃ x₀, E x₀ v₀ ∧ Godlike P x₀ v₀ := by
    exact Coro SA w;
  -- By T2 SA, Godlike P x₀ v₀ → Essence R E (Godlike P) x₀ v₀.
  obtain ⟨x₀, hx₀⟩ := hv₀.right
  have h_essence : Essence R E (Godlike P) x₀ v₀ := by
    exact T2 SA v₀ x₀ hx₀.2;
  -- Since x₀ is God-like at v₀, it has all positive properties. By SA.A5, NecExistence R E is positive. So NecExistence R E x₀ v₀, meaning: for all essential properties φ of x₀, □(∃ᴱ y. φ y) holds at v₀.
  have h_nec_ex : NecExistence R E x₀ v₀ := by
    have h_nec_ex : P (NecExistence R E) v₀ := by
      exact SA.A5 v₀;
    exact hx₀.2 _ h_nec_ex;
  -- For any v with R w v we need ∃ x, E x v ∧ Godlike P x v. From R w v₀ and R w v we get R v₀ v by symmetry and transitivity.
  intro v hv
  have hv₀v : R v₀ v := by
    exact SA.R_trans _ _ _ ( SA.R_symm _ _ hv₀.1 ) hv;
  exact h_nec_ex _ h_essence _ hv₀v

/-! ## Additional Results -/

/-
Modal Collapse: What is true is necessarily true.
This is a known (controversial) consequence of the axioms.
-/
theorem ModalCollapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  intro φ w hw hv
  by_contra h_contra;
  -- By T3 SA, at v there exists x with E x v and Godlike P x v.
  obtain ⟨x, hx⟩ : ∃ x, E x w ∧ Godlike P x w := by
    exact T3 SA w w ( SA.R_refl w );
  -- Now consider the property ψ = fun (z : ι) (u : W) => φ u (which doesn't depend on z).
  set ψ : ι → W → Prop := fun _ u => φ u;
  -- By the essence property of Godlike P for x, any property ψ that x has is entailed by Godlike P for existing entities.
  have h_essence : ∀ v, R w v → ∀ y, E y v → Godlike P y v → ψ y v := by
    exact fun v hv y hy hy' => by have := T2 SA w x hx.2; have := this.2 ( fun z u => φ u ) ( by aesop ) v hv y hy; aesop;
  -- By T3 SA, at hv there exists x with E x hv and Godlike P x hv.
  obtain ⟨y, hy⟩ : ∃ y, E y hv ∧ Godlike P y hv := by
    exact T3 SA w hv ( by tauto );
  exact h_contra fun _ => h_essence hv ‹_› y hy.1 hy.2

/-
Negative property examples: The absurd property is not positive.
-/
theorem NegBot {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ¬ P (fun (_ : ι) (_ : W) => False) w := by
  -- By contradiction. Suppose P (fun _ _ => False) w. By T1, there exists v with R w v and x with E x v ∧ False. But False is impossible, contradiction.
  intros w h
  by_contra h_contra;
  exact T1 SA w _ h |> fun ⟨ v, hv₁, x, hx₁, hx₂ ⟩ => by tauto;

/-
Positive property examples: The tautological property is positive.
-/
theorem PosTop {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (fun (_ : ι) (_ : W) => True) w := by
  intro w
  by_contra h_contra
  have h_neg : ¬ P (fun _ _ => True) w := by
    assumption
  have h_pos : P (fun _ _ => False) w := by
    have := SA.A1 w ( fun _ _ => True ) ; aesop;
  exact NegBot SA w h_pos

/-
Monotheism: Any two God-like entities (in the same world) have exactly
    the same properties.
-/
theorem Monotheism {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ (x y : ι) (w : W),
    Godlike P x w → Godlike P y w →
    ∀ φ : ι → W → Prop, (φ x w ↔ φ y w) := by
  -- For the forward direction (φ x w → φ y w): If P φ w, then φ y w by Godlike y. If ¬P φ w, then by A1, P (¬φ) w, so ¬φ x w (by Godlike x). But we assumed φ x w, contradiction. So P φ w must hold and φ y w follows.
  intros x y w hx hy φ
  by_cases hP : P φ w
  · exact ⟨fun h => hy φ hP, fun h => hx φ hP⟩
  ·
    constructor <;> intro h <;> have := SA.A1 w φ <;> simp_all +decide [ Godlike ];
    · exact absurd h (hx _ hP);
    · exact absurd ( hy _ hP ) ( by tauto )

/-! ## Consistency

We construct a model satisfying all of Scott's axioms to demonstrate consistency.
The model has one world and one entity, and a property is positive iff the entity has it. -/

/-
Consistency: Scott's axioms are satisfiable, in a model with one world and one
individual, in which positivity is truth of that individual. The proof is constructive.
-/
theorem ScottAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ ScottAxioms W ι R E P := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro w _ _ h hent
    exact hent w trivial () trivial h
  · intro w φ h
    exact h
  · intro w _ h v _
    cases v
    cases w
    exact h
  · intro w
    show NecExistence (fun _ _ => True) (fun _ _ => True) () w
    intro _ hφ v _
    cases v
    cases w
    obtain ⟨h1, _⟩ := hφ
    exact ⟨(), trivial, h1⟩