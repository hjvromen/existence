/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Variants.ScottVariant

/-!
# Modal Cosmological Arguments

This file formalizes modal cosmological arguments for the existence of a
necessary being, following the approaches of Koons (1997) and Pruss (2006).
While ontological arguments derive God's existence from the concept of God,
cosmological arguments derive the existence of a necessary being from the
existence of contingent facts and the Principle of Sufficient Reason (PSR).

## Motivation

The ontological arguments formalized elsewhere in this project (Scott, Gödel,
Plantinga, etc.) proceed "from above" — they begin with a concept (God-likeness,
maximal greatness) and derive existence. Cosmological arguments proceed "from
below" — they begin with the observable fact that contingent things exist and
argue that their existence requires a necessary ground.

The modal versions of the cosmological argument share significant logical
infrastructure with the ontological argument:
- Both use modal logic (Koons needs only T; this file assumes S5 throughout)
- Both conclude that a necessary being exists
- Both face objections about the strength of their premises

## Overview

### Part I: Definitions and Framework
- `ContingentlyTrue`: A proposition that is true but not necessarily true.
- `NecessarilyTrue`: A proposition that is true and necessarily true.
- `BCCF`: The Big Contingent Conjunctive Fact — the conjunction of all
  contingent truths at a given world.

### Part II: Pruss's Cosmological Argument (2006)
Pruss argues that the BCCF must have an explanation, and that this explanation
must be a necessary truth (since a contingent explanation would be part of the
BCCF, leading to circularity).

### Part III: Koons's Cosmological Argument (1997)
Koons argues from a causal version of PSR: every contingent being has a cause.
We formalize the axioms, and show that they are consistent. We do not formalize his
step to a necessary being: under the axiom `cause_necessitates`, a necessary cause
makes its effect necessary, so it cannot be assumed that a contingent being has a
necessary cause.

### Part IV: Connection to the Ontological Argument
We show that Scott's ontological argument entails the cosmological conclusion,
and exhibit models where the cosmological conclusion holds but the ontological
conclusion (existence of a God-like being with all positive properties) fails.

### Part V: Objections and Limitations
We formalize the Humean objection (denying PSR), the composition fallacy
objection, and S5 modal properties of contingency and necessity.

## References

- Koons, R. C. (1997). "A New Look at the Cosmological Argument."
  *American Philosophical Quarterly*, 34(2), 193–211.
- Pruss, A. R. (2006). *The Principle of Sufficient Reason: A Reassessment.*
  Cambridge University Press. Chapter 5.
- Pruss, A. R. (2009). "The Leibnizian Cosmological Argument." In
  *The Blackwell Companion to Natural Theology*, ed. Craig & Moreland, 24–100.
- Hume, D. (1779). *Dialogues Concerning Natural Religion*, Part IX.
-/

open Modal

/-! ## Part I: Definitions and Framework -/

/-- A proposition is **contingently true** at world `w` if it holds at `w` but
    fails at some accessible world. This captures the idea that the fact is
    true but could have been otherwise. -/
def ContingentlyTrue {W : Type} (R : W → W → Prop) (φ : W → Prop) (w : W) : Prop :=
  φ w ∧ ∃ v, R w v ∧ ¬φ v

/-- A proposition is **necessarily true** at world `w` if it holds at `w` and
    at all accessible worlds. -/
def NecessarilyTrue {W : Type} (R : W → W → Prop) (φ : W → Prop) (w : W) : Prop :=
  φ w ∧ ∀ v, R w v → φ v

/-- A proposition is **contingent** at world `w` if it is possibly true and
    possibly false — neither necessary nor impossible. -/
def Contingent {W : Type} (R : W → W → Prop) (φ : W → Prop) (w : W) : Prop :=
  (∃ v, R w v ∧ φ v) ∧ (∃ v, R w v ∧ ¬φ v)

/-- A **necessary being** exists at world `w` if there is an entity whose
    existence is necessary (it exists at all accessible worlds). -/
def NecessaryBeingExists {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) (w : W) : Prop :=
  ∃ x : ι, E x w ∧ ∀ v, R w v → E x v

/-- The **Big Contingent Conjunctive Fact** (BCCF) at world `w₀`. This is the
    proposition that holds at a world `v` iff every contingently true proposition
    at `w₀` also holds at `v`. In other words, it is the conjunction of all
    contingent truths at `w₀`.

    Key property: BCCF w₀ always holds at w₀ itself (trivially), and if any
    contingent truth exists at w₀, then BCCF w₀ is itself contingent. -/
def BCCF {W : Type} (R : W → W → Prop) (w₀ : W) : W → Prop :=
  fun v => ∀ φ : W → Prop, ContingentlyTrue R φ w₀ → φ v

/-! ## Part II: Pruss's BCCF Argument (2006)

The core of Pruss's cosmological argument:
1. The BCCF is contingently true.
2. By PSR, the BCCF has an explanation.
3. The explanation cannot be contingent (it would be part of the BCCF,
   and a part cannot explain the whole).
4. Therefore, a necessary truth explains the BCCF.

The explanation relation is treated abstractly — we assume only factivity
(explanations are true) and a non-circularity principle (no contingent
truth at w₀ explains the BCCF at w₀, because it would be a "part"
explaining the "whole"). -/

/-- **Pruss's cosmological axioms.** These capture the Principle of Sufficient
    Reason together with S5 modal logic and the assumption that contingent
    truths exist. The explanation relation `Expl` is abstract. -/
structure PrussCosmologicalAxioms (W : Type) (R : W → W → Prop)
    (Expl : (W → Prop) → (W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u, R w v → R v u → R w u
  /-- **PSR (Principle of Sufficient Reason)**: Every contingently true
      proposition has an explanation. -/
  PSR : ∀ w, ∀ φ : W → Prop, ContingentlyTrue R φ w →
    ∃ ψ : W → Prop, Expl ψ φ w
  /-- **Factivity**: If ψ explains φ at w, then ψ is true at w. -/
  expl_factive : ∀ w, ∀ φ ψ : W → Prop, Expl ψ φ w → ψ w
  /-- **Contingent truths exist**: At every world, there is at least one
      contingently true proposition. This is a minimal empirical premise. -/
  contingent_exists : ∀ w, ∃ φ : W → Prop, ContingentlyTrue R φ w
  /-- **No part-whole explanation**: A contingently true proposition at `w`
      cannot explain the BCCF at `w`. This captures Pruss's key principle:
      since every contingent truth is a "conjunct" of the BCCF, no conjunct
      can serve as the explanation of the whole conjunction (on pain of
      circularity). -/
  no_part_explains_whole : ∀ w, ∀ ψ : W → Prop,
    ContingentlyTrue R ψ w → ¬Expl ψ (BCCF R w) w

/-! ### Lemmas about BCCF -/

/-
The BCCF always holds at its own world: every contingently true proposition
    at `w₀` holds at `w₀` by definition.
-/
theorem bccf_holds_at_own_world {W : Type} {R : W → W → Prop}
    (w₀ : W) : BCCF R w₀ w₀ := by
  exact fun φ hφ => hφ.1

/-
If any contingent truth exists at `w₀`, then the BCCF at `w₀` is itself
    contingently true. This is because the contingent truth fails at some
    accessible world, and hence so does the BCCF.
-/
theorem bccf_is_contingent {W : Type} {R : W → W → Prop}
    (_R_refl : ∀ w, R w w)
    (w₀ : W) (φ : W → Prop) (hφ : ContingentlyTrue R φ w₀) :
    ContingentlyTrue R (BCCF R w₀) w₀ := by
  exact ⟨ bccf_holds_at_own_world w₀, by obtain ⟨ v, hv₁, hv₂ ⟩ := hφ.2; exact ⟨ v, hv₁, fun h => hv₂ <| h _ hφ ⟩ ⟩

/-
Every contingently true proposition at `w₀` is entailed by the BCCF at `w₀`.
    That is, BCCF R w₀ v → φ v for any contingent truth φ.
-/
theorem bccf_entails_contingent_truths {W : Type} {R : W → W → Prop}
    (w₀ : W) (φ : W → Prop) (hφ : ContingentlyTrue R φ w₀) :
    ∀ v, BCCF R w₀ v → φ v := by
  exact fun v hv => hv φ hφ

/-
If ψ is contingently true at w₀, then ψ is entailed by the BCCF at w₀
    (since ψ is one of the contingent truths that BCCF conjoins).
-/
theorem contingent_entailed_by_bccf {W : Type} {R : W → W → Prop}
    (w₀ : W) (ψ : W → Prop)
    (hψ_contingent : ContingentlyTrue R ψ w₀) :
    ∀ v, BCCF R w₀ v → ψ v := by
  exact fun v a => bccf_entails_contingent_truths w₀ ψ hψ_contingent v a

/-! ### Main Theorems -/

/-
**Pruss's Key Lemma**: The explanation of the BCCF cannot be contingent.

    *Proof*: Suppose ψ explains the BCCF at w₀ and ψ is contingent at w₀.
    Since ψ is contingently true, by `no_part_explains_whole`, ψ cannot
    explain the BCCF. Contradiction.
-/
theorem bccf_explanation_not_contingent
    {W : Type} {R : W → W → Prop}
    {Expl : (W → Prop) → (W → Prop) → W → Prop}
    (PCA : PrussCosmologicalAxioms W R Expl) :
    ∀ w₀ : W, ∀ ψ : W → Prop,
    Expl ψ (BCCF R w₀) w₀ →
    ¬ContingentlyTrue R ψ w₀ := by
  intros w₀ ψ hψ hψ_contingent;
  exact PCA.no_part_explains_whole w₀ ψ hψ_contingent hψ

/-
**Pruss's Cosmological Theorem**: A necessary truth explains the BCCF.

    *Proof*: By `contingent_exists`, a contingent truth exists at w₀, so the
    BCCF is contingently true (by `bccf_is_contingent`). By PSR, the BCCF
    has an explanation ψ. By `bccf_explanation_not_contingent`, ψ is not
    contingent at w₀. Since ψ is true at w₀ (factivity) and not contingent,
    ψ is necessarily true.
-/
theorem pruss_cosmological_necessary_explanation
    {W : Type} {R : W → W → Prop}
    {Expl : (W → Prop) → (W → Prop) → W → Prop}
    (PCA : PrussCosmologicalAxioms W R Expl) :
    ∀ w₀ : W, ∃ ψ : W → Prop,
    NecessarilyTrue R ψ w₀ ∧ Expl ψ (BCCF R w₀) w₀ := by
  intro w₀
  obtain ⟨ψ, hψ⟩ := PCA.PSR w₀ (BCCF R w₀) (by
  exact bccf_is_contingent PCA.R_refl w₀ _ ( PCA.contingent_exists w₀ |> Classical.choose_spec ));
  have hψ_not_contingent : ¬ ContingentlyTrue R ψ w₀ := by
    exact bccf_explanation_not_contingent PCA w₀ ψ hψ;
  exact ⟨ ψ, ⟨ PCA.expl_factive _ _ _ hψ, fun v hv => by_contradiction fun h => hψ_not_contingent ⟨ PCA.expl_factive _ _ _ hψ, v, hv, h ⟩ ⟩, hψ ⟩

/-
**Necessary truth persists**: In S5, if a necessary truth holds at w₀, it
    holds at all accessible worlds (S4 property).
-/
theorem necessary_truth_persists {W : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u, R w v → R v u → R w u)
    (w₀ : W) (φ : W → Prop) :
    NecessarilyTrue R φ w₀ → ∀ v, R w₀ v → NecessarilyTrue R φ v := by
  exact fun h v hv => ⟨ h.2 v hv, fun u hu => h.2 u ( R_trans _ _ _ hv hu ) ⟩

/-! ## Part III: Koons's Cosmological Argument (1997)

Koons presents a causal version of the cosmological argument. Instead of
explanations of propositions, he works with causes of states of affairs
(modeled as entities). The key insight is that the aggregate of all contingent
beings must have a cause, and this cause must have a necessary component. -/

/-- **Koons's cosmological axioms.** These use a causal relation between entities
    rather than an explanation relation between propositions. -/
structure KoonsCosmologicalAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (Causes : ι → ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u, R w v → R v u → R w u
  /-- **Causal PSR**: Every contingent being has a cause. An entity `x` is
      contingent if it exists at `w` but not at some accessible world. -/
  causal_PSR : ∀ w, ∀ x : ι, E x w → (∃ v, R w v ∧ ¬E x v) →
    ∃ y : ι, E y w ∧ Causes y x w
  /-- **Causes are factive**: If y causes x at w, both exist at w. -/
  cause_factive : ∀ w, ∀ x y : ι, Causes y x w → E y w ∧ E x w
  /-- **Causes necessitate effects**: If y causes x, then necessarily,
      if y exists then x exists. -/
  cause_necessitates : ∀ w, ∀ x y : ι, Causes y x w →
    ∀ v, R w v → E y v → E x v
  /-- **Contingent beings exist**: At every world, there is a contingent being. -/
  contingent_being_exists : ∀ w, ∃ x : ι, E x w ∧ ∃ v, R w v ∧ ¬E x v
  /-- **No contingent self-causation**: A contingent being does not cause itself. -/
  no_contingent_self_cause : ∀ w, ∀ x : ι,
    E x w → (∃ v, R w v ∧ ¬E x v) → ¬Causes x x w

/-
**A necessary cause is a necessary being**: Under Koons's axioms, if a being has a
    cause that exists at every accessible world, then a necessary being exists. By
    `cause_necessitates`, the effect then exists at these worlds as well.
-/
theorem koons_conditional_necessary_being
    {W : Type} {ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Causes : ι → ι → W → Prop}
    (KCA : KoonsCosmologicalAxioms W ι R E Causes)
    (w : W) (x : ι) (_hx : E x w)
    (y : ι) (_hy_causes : Causes y x w) (hy_nec : ∀ v, R w v → E y v) :
    NecessaryBeingExists R E w := by
  exact ⟨ y, hy_nec w ( KCA.R_refl w ), hy_nec ⟩

/-! ## Part IV: Connection to the Ontological Argument

We establish the relationship between the cosmological and ontological arguments.
Scott's ontological argument proves a stronger conclusion (a God-like entity with
all positive properties exists necessarily), which entails the cosmological
conclusion (a necessary being exists). -/

/-
**Scott's ontological argument entails the cosmological conclusion.**
    If Scott's axioms hold, then a necessary being exists at every world.
-/
theorem scott_entails_necessary_being
    {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ w : W, NecessaryBeingExists R E w := by
  intro w
  obtain ⟨x, hx⟩ := T3 SA w w (SA.R_refl w);
  exact ⟨ x, hx.1, fun v hv => by have := ModalCollapse SA ( fun y => E x y ) w hx.1 v hv; tauto ⟩

/-
**The cosmological conclusion is strictly weaker than the ontological one.**
    There exists a model where a necessary being exists but no entity has all
    positive properties (i.e., no God-like entity exists).
-/
theorem cosmological_strictly_weaker_than_ontological :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    (∀ w : W, NecessaryBeingExists R E w) ∧
    ¬(∀ w : W, ∃ x : ι, E x w ∧ Godlike P x w) := by
  use PUnit;
  -- Let's choose any ι and define the necessary being.
  use PUnit, fun _ _ => True, fun _ _ => True, fun φ _ => ¬(φ () ());
  unfold NecessaryBeingExists Godlike; simp +decide ;
  exists fun _ _ => False

/-
**Necessary being does not entail God-likeness**: A necessary being need not
    possess all positive properties.
-/
theorem necessary_being_not_godlike :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    (∃ w : W, ∃ x : ι, E x w ∧ (∀ v, R w v → E x v) ∧ ¬Godlike P x w) := by
  use PUnit;
  use PUnit;
  use fun _ _ => True, fun _ _ => True, fun φ _ => ¬ φ PUnit.unit PUnit.unit, PUnit.unit, PUnit.unit; simp +decide [ Godlike ] ;
  exact ⟨ fun _ _ => False, by simp +decide ⟩

/-! ## Part V: Objections and Limitations -/

/-
**Hume's Objection formalized**: The PSR is deniable — there exist S5 models
    with contingent truths where no explanation exists for some contingent truth.
    This shows PSR is a substantive metaphysical premise, not a logical truth.
-/
theorem hume_psr_deniable :
    ∃ (W : Type) (R : W → W → Prop) (Expl : (W → Prop) → (W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    (∃ w, ∃ φ : W → Prop, ContingentlyTrue R φ w) ∧
    (∃ w, ∃ φ : W → Prop, ContingentlyTrue R φ w ∧
      ¬∃ ψ : W → Prop, Expl ψ φ w) := by
  use Bool, fun _ _ => True, fun _ _ _ => False; simp +decide [ ContingentlyTrue ] ;
  exact Or.inr ⟨ fun b => b = true, rfl, by decide ⟩

/-
**Composition Fallacy Objection formalized**: Even if every individual
    contingent truth has an explanation, the BCCF may fail to have one.
    "Every part has an explanation" does not entail "the whole has an explanation."
    We exhibit a model where individual PSR holds but BCCF has no explanation
    by a necessary truth.
-/
theorem composition_fallacy :
    ∃ (W : Type) (R : W → W → Prop) (Expl : (W → Prop) → (W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    -- Every contingent truth has an explanation
    (∀ w, ∀ φ : W → Prop, ContingentlyTrue R φ w →
      ∃ ψ : W → Prop, Expl ψ φ w) ∧
    -- But the BCCF does not have a necessary explanation
    (∃ w, ContingentlyTrue R (BCCF R w) w ∧
      ¬∃ ψ : W → Prop, NecessarilyTrue R ψ w ∧ Expl ψ (BCCF R w) w) := by
  use Bool, fun _ _ => True;
  refine' ⟨ _, _, _, _, _, _ ⟩ <;> norm_num;
  refine' fun ψ φ w => ψ = φ ∧ ContingentlyTrue ( fun _ _ => True ) ψ w;
  · aesop;
  · unfold ContingentlyTrue NecessarilyTrue BCCF; simp +decide ;
    unfold ContingentlyTrue; aesop;

/-! ## Part VI: Consistency -/

/-
**Consistency of Pruss's cosmological axioms**: The axiom system is
    satisfiable. We construct a model with two worlds where one proposition
    is contingent and is explained by a necessary truth.

    *Model*: W = Bool, R universal, contingent truth φ = (· = true),
    necessary explanation ψ = ⊤. The BCCF at `true` holds at `v` iff
    all contingent truths at `true` hold at `v`. At `false`, some contingent
    truths fail, so BCCF is contingent. The necessary truth ⊤ explains the BCCF
    (its explanation is stipulated by the abstract relation).
-/
theorem PrussCosmologicalAxioms_consistent :
    ∃ (W : Type) (R : W → W → Prop)
      (Expl : (W → Prop) → (W → Prop) → W → Prop),
    PrussCosmologicalAxioms W R Expl := by
  fconstructor;
  exact Fin 2;
  refine' ⟨ _, _, _ ⟩;
  exact fun _ _ => True;
  exact fun ψ φ w => φ w ∧ ∀ v, ψ v;
  constructor <;> norm_num;
  · constructor <;> intro φ hφ <;> cases hφ <;> aesop;
  · tauto;
  · constructor <;> [ refine' ⟨ fun x => x = 0, _, _ ⟩ <;> simp +decide ; refine' ⟨ fun x => x = 1, _, _ ⟩ <;> simp +decide ];
  · unfold ContingentlyTrue BCCF; aesop;

/-
**Consistency of Koons's cosmological axioms**: The axiom system is
    satisfiable, in a model with two worlds. At each world there are two contingent
    individuals, which exist at that world only and cause each other.
-/
theorem KoonsCosmologicalAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Causes : ι → ι → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ KoonsCosmologicalAxioms W ι R E Causes := by
  refine ⟨Bool, Bool × Bool, fun _ _ => True, fun x w => x.1 = w,
    fun y x w => y.1 = w ∧ x.1 = w ∧ y.2 ≠ x.2, ⟨true⟩, ⟨(true, true)⟩, ?_⟩
  exact {
    R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    causal_PSR := fun _ x hx _ => ⟨(x.1, !x.2), hx, hx, hx, by simp⟩
    cause_factive := fun _ _ _ h => ⟨h.1, h.2.1⟩
    cause_necessitates := fun _ _ _ h _ _ hy => h.2.1.trans (h.1.symm.trans hy)
    contingent_being_exists := fun w => ⟨(w, true), rfl, !w, trivial, by simp⟩
    no_contingent_self_cause := fun _ _ _ _ h => h.2.2 rfl }

/-! ## Part VII: Necessary Truth and Modal Properties -/

/-
In S5, every necessary truth at one world is necessary at all accessible
    worlds: □φ → □□φ.
-/
theorem necessary_truth_s5_stable {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v, R w v → R v w)
    (R_trans : ∀ w v u, R w v → R v u → R w u)
    (w₀ : W) (φ : W → Prop) :
    NecessarilyTrue R φ w₀ → ∀ v, R w₀ v → NecessarilyTrue R φ v := by
  exact fun a v a_1 => necessary_truth_persists R_trans w₀ φ a v (R_symm v w₀ (R_symm w₀ v a_1))

/-
In S5, contingency is itself a contingent matter: if φ is contingently true
    at w, then φ is possible at all accessible worlds.
-/
theorem contingency_possible_everywhere {W : Type} {R : W → W → Prop}
    (_R_refl : ∀ w, R w w)
    (R_symm : ∀ w v, R w v → R v w)
    (_R_trans : ∀ w v u, R w v → R v u → R w u)
    (w₀ : W) (φ : W → Prop) :
    ContingentlyTrue R φ w₀ → ∀ v, R w₀ v → ∃ u, R v u ∧ φ u := by
  intro ⟨hw, v, hv, _⟩ u hu
  exact ⟨w₀, R_symm _ _ hu, hw⟩

/-
The PSR is equivalent to: no contingent truth is a brute fact. A brute fact
    is a contingent truth with no explanation.
-/
theorem psr_equiv_no_brute_facts {W : Type} {R : W → W → Prop}
    {Expl : (W → Prop) → (W → Prop) → W → Prop} :
    (∀ w, ∀ φ : W → Prop, ContingentlyTrue R φ w →
      ∃ ψ : W → Prop, Expl ψ φ w) ↔
    (∀ w, ¬∃ φ : W → Prop, ContingentlyTrue R φ w ∧
      ¬∃ ψ : W → Prop, Expl ψ φ w) := by
  aesop
