/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# Shared Utilities for Historical Ontological Argument Variants

This file provides shared modal-logic primitives, definitions, and utility lemmas
used across multiple historical variant formalizations (Malcolm, Hartshorne, Maydole,
Descartes, Spinoza).

## Import Note

**This file is imported by `Main.lean` and `HistoricalComparison.lean`, but not by
the individual historical variant files (e.g., `MalcolmVariant.lean`,
`HartshorneVariant.lean`, etc.).** This is a deliberate design decision: each variant
file is fully self-contained so it can be read and studied independently. The actual
code overlap is minimal (~20 lines of S5 utility lemmas across ~1,900 lines of
variant code). This file serves as a central reference and documentation hub for
the shared vocabulary, not as an import dependency for variant files.

See `DEVELOPMENT_HISTORY.md` (§ Architectural Decisions) and `RESEARCH_NOTE.md`
(§ 1.7) for the full rationale behind this design choice.

## Contents

1. **NecessaryBeing** — an entity that exists in all accessible worlds.
2. **S5 utility lemmas** — standard modal principles (`◇□φ → □φ`, `◇φ → □◇φ`, etc.)
   that are used in multiple variant proofs.
3. **Shared predicates** — `SupremeBeing` (an entity with all positive/perfection
   properties that exists necessarily), `OntologicallyIndependent` (for Spinoza's
   substance theory).
4. **Standard template documentation** — the canonical structure for variant files.

## Standard Template for Variant Files

Each historical variant file should follow this structure:

```
1. Module docstring (historical context, key ideas, main results, references)
2. Axiom structure (extending S5 properties via R_refl, R_symm, R_trans fields)
3. Core definitions (variant-specific predicates)
4. Main theorems (T1, T2, … with docstrings explaining the proof strategy)
5. Consistency proof (explicit model construction)
6. Independence / modal-strength results (where applicable)
7. Comparison lemmas linking to Scott / Plantinga / other variants
```

## References

- Benzmüller, C. & Paulson, L. C. (2014). "Quantified multimodal logics in simple
  type theory." *Logica Universalis*, 7(1), 7–20.
- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of the
  ontological argument." *Monatshefte für Mathematik*.
-/

open Modal

/-! ## Necessary Being -/

/-- **NecessaryBeing**: An entity x is a necessary being at world w if it exists in
    every world accessible from w. This captures the modal notion that a necessary
    being's existence is not contingent — it exists in all possible worlds.

    This notion is central to Malcolm (1960), Hartshorne (1962), and implicitly to
    all variants that conclude `□(∃ᴱx. G x)`. -/
def NecessaryBeing {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ v, R w v → E x v

/-- **ContingentBeing**: An entity x is a contingent being at world w if it exists
    at w but fails to exist in some accessible world. Contingent beings are those
    whose existence is neither necessary nor impossible. -/
def ContingentBeing {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => E x w ∧ ∃ v, R w v ∧ ¬ E x v

/-- **ImpossibleBeing**: An entity x is an impossible being at world w if it fails
    to exist in every world accessible from w. -/
def ImpossibleBeing {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ v, R w v → ¬ E x v

/-! ## S5 Utility Lemmas

These standard modal-logic lemmas are used in multiple variant proofs. They are
proved here once and imported by variant files as needed. -/

/-- In S5, `◇□φ → □φ`: if it is possible that φ is necessary, then φ is necessary.
    This is the key principle underlying Hartshorne's and Malcolm's arguments. -/
theorem S5_possible_necessary_implies_necessary {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    {φ : W → Prop} {w : W}
    (h : ∃ v, R w v ∧ ∀ u, R v u → φ u) :
    ∀ v, R w v → φ v := by
  obtain ⟨v₀, hv₀R, hv₀box⟩ := h
  intro v hv
  exact hv₀box v (R_trans v₀ w v (R_symm w v₀ hv₀R) hv)

/-- In S5, `◇φ → □◇φ`: if φ is possible, then it is necessarily possible.
    This is S5's characteristic axiom (axiom 5). -/
theorem S5_possible_implies_necessarily_possible {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    {φ : W → Prop} {w : W}
    (h : ∃ v, R w v ∧ φ v) :
    ∀ u, R w u → ∃ v, R u v ∧ φ v := by
  obtain ⟨v, hvR, hvφ⟩ := h
  intro u hu
  exact ⟨v, R_trans u w v (R_symm w u hu) hvR, hvφ⟩

/-- In S5, `□φ → □□φ`: necessity iterates (axiom 4). -/
theorem S5_necessary_iterates {W : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    {φ : W → Prop} {w : W}
    (h : ∀ v, R w v → φ v) :
    ∀ v, R w v → ∀ u, R v u → φ u := by
  intro v hv u hu
  exact h u (R_trans w v u hv hu)

/-- In S5, `□φ → φ`: necessity implies truth (axiom T/M). -/
theorem S5_necessary_implies_true {W : Type} {R : W → W → Prop}
    (R_refl : ∀ w : W, R w w)
    {φ : W → Prop} {w : W}
    (h : ∀ v, R w v → φ v) :
    φ w := h w (R_refl w)

/-- In S5, `φ → □◇φ`: truth implies necessary possibility (axiom B). -/
theorem S5_true_implies_necessarily_possible {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    {φ : W → Prop} {w : W}
    (h : φ w) :
    ∀ v, R w v → ∃ u, R v u ∧ φ u := by
  intro v hv
  exact ⟨w, R_symm w v hv, h⟩

/-! ## Trichotomy of Beings

In S5, every entity falls into exactly one of three categories: necessary,
contingent, or impossible. -/

/-- Every existing entity is either a necessary being or a contingent being. -/
theorem necessary_or_contingent {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (x : ι) (w : W) (hE : E x w) :
    NecessaryBeing R E x w ∨ ContingentBeing R E x w := by
  by_cases h : ∀ v, R w v → E x v
  · exact Or.inl h
  · push_neg at h
    exact Or.inr ⟨hE, h⟩

/-- A necessary being is not contingent. -/
theorem necessary_not_contingent {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (x : ι) (w : W) :
    NecessaryBeing R E x w → ¬ ContingentBeing R E x w := by
  intro h ⟨_, v, hv, hnv⟩
  exact hnv (h v hv)

/-- A necessary being is not impossible (given reflexivity). -/
theorem necessary_not_impossible {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (R_refl : ∀ w : W, R w w)
    (x : ι) (w : W) :
    NecessaryBeing R E x w → ¬ ImpossibleBeing R E x w := by
  intro h hi
  exact hi w (R_refl w) (h w (R_refl w))

/-! ## Supreme Being -/

/-- **SupremeBeing**: An entity x is a supreme being at world w if it is God-like
    (possesses all positive properties) and is a necessary being (exists in all
    accessible worlds). This combines the two key conclusions of the ontological
    arguments. -/
def SupremeBeing {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => Godlike P x w ∧ NecessaryBeing R E x w

/-
Under Scott's axioms, every God-like entity that exists is a supreme being
    (possesses all positive properties and exists necessarily).
-/
theorem godlike_is_supreme {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (x : ι) (w : W) (_hE : E x w) (hG : Godlike P x w) :
    SupremeBeing R E P x w := by
  refine ⟨hG, fun v hv => ?_⟩
  -- NecExistence is a positive property, so God-like entities have it
  have hNE := hG (NecExistence R E) (SA.A5 w)
  -- God-likeness is an essence of God-like entities (T2)
  have hEss : Essence R E (Godlike P) x w := T2 SA w x hG
  -- NecExistence says: for any essence φ, φ is necessarily exemplified
  -- The Essence definition includes E x w (via Godlike → all positive props → E)
  -- Actually, Essence includes φ x w, so Godlike P x w, which means x has all
  -- positive properties. NecExistence gives ∃ y, E y v ∧ Godlike P y v.
  -- But we need E x v specifically. We use that Essence entails all properties
  -- of x are entailed by Godlike, and the exemplifier must share those properties.
  -- The key insight: from Essence, any y that is Godlike at v has all properties
  -- that x has. In particular, the property (fun z _ => z = x) — but this only
  -- works if we can show identity propagation.
  -- Simpler: from NecExistence and the essence, we get ∃ y with Godlike P y v.
  -- From the essence definition, Godlike P y v implies all properties of x hold
  -- for y. The property (E · w) applied: E x w holds, essence says if E y v and
  -- Godlike P y v then E x w... that's not quite right.
  -- Let's use the property (fun z _ => E z v) — but that doesn't directly work.
  -- Actually: use the property "fun z w' => z = x" — x has this property at w.
  -- By essence, ∀ v, R w v → ∀ y, E y v → Godlike P y v → y = x.
  -- So the exemplifier y at v must equal x, hence E x v.
  obtain ⟨ y, hy ⟩ := hNE ( Godlike P ) hEss v hv;
  -- By the definition of Essence, since x is God-like at w and y is God-like at v, and R w v, we have that x = y.
  have hxy : x = y := by
    have hEss' := hEss.2 ( fun z _ => z = x ) ; simp_all +decide [ Essence ] ;
    exact Eq.symm ( hEss' v hv y hy.1 hy.2 );
  bound

/-! ## Ontological Independence (for Spinoza) -/

/-- **OntologicallyIndependent**: An entity x is ontologically independent at world w
    if it exists at w and its existence does not causally depend on any other entity.
    This is a simplified formalization of Spinoza's notion that substance "is in
    itself and conceived through itself" (Ethics, Part I, Def. 3).

    We formalize ontological independence as necessary existence: an entity that
    exists in all accessible worlds depends on nothing external for its existence. -/
def OntologicallyIndependent {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => E x w ∧ NecessaryBeing R E x w

/-- **SelfCaused** (Causa Sui): An entity x is self-caused at world w if its essence
    involves existence — i.e., it is a necessary being. In Spinoza's framework,
    "by cause of itself I understand that whose essence involves existence" (Ethics,
    Part I, Def. 1).

    We formalize this as: x is self-caused iff x is a necessary being. -/
def SelfCaused {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  NecessaryBeing R E

/-- Self-caused entities are necessary beings (by definition). -/
theorem self_caused_iff_necessary {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (x : ι) (w : W) :
    SelfCaused R E x w ↔ NecessaryBeing R E x w := by
  rfl

/-- Ontologically independent entities are self-caused. -/
theorem independent_implies_self_caused {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} (x : ι) (w : W) :
    OntologicallyIndependent R E x w → SelfCaused R E x w := by
  intro ⟨_, h⟩
  exact h

/-! ## Utility: God-like Existence Propagation

A common pattern in multiple variant proofs: from the existence of a God-like entity
in one world, derive existence in all accessible worlds (under appropriate axioms). -/

/-- If Scott's axioms hold, then a God-like entity exists at every world. This is
    essentially T3, restated as a standalone utility lemma. -/
theorem godlike_existence_propagates {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ w v : W, R w v → ∃ x, E x v ∧ Godlike P x v := by
  exact fun w v hv => T3 SA w v hv
