/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.GoedelVariant
import Existence.Analysis.ModalStrength

/-!
# Formalizing the Benzmüller–Scott Paper: Sections 3, 7, and 8

This file formalizes the remaining sections of:

  Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of
  the ontological argument." *Monatshefte für Mathematik*.

The earlier project files cover Sections 4–6 in depth. This file addresses:

- **Section 3**: The detailed comparison of Gödel's original axiom numbering
  (Ax1–Ax5) with Scott's renumbering (A1–A5), including formal equivalence proofs.
- **Section 7**: Kanckos and Lethen's analysis of axiom dependencies, the
  "flattening" result (positivity is world-independent under A4+S5), and
  minimal axiom requirements for the main theorems.
- **Section 8**: Conclusions about automated reasoning methodology (documented
  in comments; not formalizable as theorems).

## Section 3: Axiom System Comparison

Gödel's 1970 manuscript uses the numbering Ax1–Ax5 (with Ax2* as a variant).
Scott's notes renumber these as A1–A5. The correspondence is:

| Gödel (Ax) | Scott (A) | Content |
|------------|-----------|---------|
| Ax1 | A4 | P(φ) → □P(φ) — positive properties are necessarily positive |
| Ax2 | A2 | Entailment closure — P closed under □-entailment |
| Ax2* (Ax2a) | A1 | P(¬φ) ↔ ¬P(φ) — negation dichotomy |
| Ax3 | A5 | P(NE) — necessary existence is positive |
| Ax4 | A3 | P(G) — being God-like is positive |

We formalize both systems and prove their equivalence (when using the same
definitions of Essence and NE — Scott's fixed versions).

## Section 7: Kanckos and Lethen's Analysis

Key results from Kanckos, A. and Lethen, T. (2019):

1. **Axiom dependency analysis**: Precise characterization of which axioms each
   theorem requires (extending the modal strength analysis in `ModalStrength.lean`).
2. **Flattening**: Under A1 + A4 + S5, positivity is world-independent —
   P(φ, w) ↔ P(φ, v) for all accessible w, v. This means the modal structure
   is irrelevant to which properties are positive.
3. **Modal collapse decomposition**: Modal collapse follows from T3 + A1 + A4
   alone, without directly invoking A2, A3, or A5.
4. **T2 independence from A3/A5**: T2 (God-likeness is an essence) does not
   require A3 or A5 — only A1 and A4 suffice.

## Section 8: Automated Reasoning Methodology

Section 8 of the paper discusses conclusions about the use of automated theorem
provers (LEO-II, Satallax, Nitpick) in philosophical logic. The key insights are:

- Automated tools discovered Gödel's inconsistency (via the empty essence lemma)
  before human analysis identified it.
- Countermodel generators (Nitpick) efficiently find independence results.
- The shallow embedding methodology enables direct use of existing automation.

These methodological conclusions are not formalizable as theorems but are
documented here for completeness.

## References

- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of
  the ontological argument." *Monatshefte für Mathematik*.
- Kanckos, A. & Lethen, T. (2021; online 2019). "The development of Gödel's
  ontological proof." *The Review of Symbolic Logic*, 14(4), 1011–1029.
- Anderson, C. A. (1990). "Some emendations of Gödel's ontological proof."
  *Faith and Philosophy*, 7(3), 291–303.
-/

open Modal

/-! ## Section 3: Gödel's Axiom Numbering (Ax1–Ax5)

Gödel's 1970 manuscript uses a different numbering from Scott's. We define the
full Gödel axiom system with all five axioms, using Scott's fixed definitions
for Essence and NecExistence (to avoid the inconsistency from Gödel's original
essence definition, which is analyzed separately in `GoedelVariant.lean`). -/

/-- **Gödel's axiom system (Ax-numbering)** with Scott's fixed definitions.

    This captures Gödel's original axiom numbering from his 1970 notes:
    - Ax1: Positive properties are necessarily positive
    - Ax2: Positive properties are closed under necessary entailment
    - Ax2a: A property is non-positive iff its negation is positive
    - Ax3: Necessary existence is positive
    - Ax4: Being God-like is positive

    The definitions of Essence and NecExistence use Scott's fixes (requiring
    `φ x` in the essence condition). For the inconsistent original definitions,
    see `GoedelVariant.lean`. -/
structure GoedelAxNumbering (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Ax1** (= Scott's A4): Positive properties are necessarily positive. -/
  Ax1 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v
  /-- **Ax2** (= Scott's A2): Positive properties are closed under necessary
      entailment for existing entities. -/
  Ax2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  /-- **Ax2a** (= Scott's A1): A property is non-positive iff its negation is positive. -/
  Ax2a : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
  /-- **Ax3** (= Scott's A5): Necessary existence is a positive property. -/
  Ax3 : ∀ w : W, P (NecExistence R E) w
  /-- **Ax4** (= Scott's A3): Being God-like is a positive property. -/
  Ax4 : ∀ w : W, P (Godlike P) w

/-! ### Equivalence: Gödel's Ax-numbering ↔ Scott's A-numbering

The two axiom systems are identical in content — they differ only in the order
and naming of axioms. We prove formal conversion functions in both directions. -/

/-- **Gödel → Scott**: Convert from Gödel's Ax-numbering to Scott's A-numbering.
    The axiom correspondence is: Ax2a → A1, Ax2 → A2, Ax4 → A3, Ax1 → A4, Ax3 → A5. -/
def goedelAxToScott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (GA : GoedelAxNumbering W ι R E P) : ScottAxioms W ι R E P where
  R_refl := GA.R_refl
  R_symm := GA.R_symm
  R_trans := GA.R_trans
  A1 := GA.Ax2a   -- Ax2a → A1
  A2 := GA.Ax2    -- Ax2  → A2
  A3 := GA.Ax4    -- Ax4  → A3
  A4 := GA.Ax1    -- Ax1  → A4
  A5 := GA.Ax3    -- Ax3  → A5

/-- **Scott → Gödel**: Convert from Scott's A-numbering to Gödel's Ax-numbering.
    The axiom correspondence is: A4 → Ax1, A2 → Ax2, A1 → Ax2a, A5 → Ax3, A3 → Ax4. -/
def scottToGoedelAx {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) : GoedelAxNumbering W ι R E P where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  Ax1 := SA.A4    -- A4 → Ax1
  Ax2 := SA.A2    -- A2 → Ax2
  Ax2a := SA.A1   -- A1 → Ax2a
  Ax3 := SA.A5    -- A5 → Ax3
  Ax4 := SA.A3    -- A3 → Ax4

/-- The two axiom systems are logically equivalent. -/
theorem goedelAx_iff_scott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} :
    GoedelAxNumbering W ι R E P ↔ ScottAxioms W ι R E P :=
  ⟨goedelAxToScott, scottToGoedelAx⟩

/-- All theorems proved from Scott's axioms transfer directly to Gödel's Ax-numbering.
    For example, T3 (necessary existence of God-like entities): -/
theorem GoedelAx_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (GA : GoedelAxNumbering W ι R E P) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  T3 (goedelAxToScott GA)

/-- Modal collapse also transfers: -/
theorem GoedelAx_ModalCollapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (GA : GoedelAxNumbering W ι R E P) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v :=
  ModalCollapse (goedelAxToScott GA)

/-! ### Individual Axiom Correspondence

For reference and clarity, we state the individual axiom correspondences as
separate theorems. These are definitionally true but make the mapping explicit. -/

/-- Ax1 (Gödel) = A4 (Scott): necessary positivity. -/
theorem Ax1_eq_A4 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v :=
  SA.A4

/-- Ax2 (Gödel) = A2 (Scott): entailment closure. -/
theorem Ax2_eq_A2 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w :=
  SA.A2

/-- Ax2a (Gödel) = A1 (Scott): negation dichotomy. -/
theorem Ax2a_eq_A1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :=
  SA.A1

/-- Ax3 (Gödel) = A5 (Scott): necessary existence is positive. -/
theorem Ax3_eq_A5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (NecExistence R E) w :=
  SA.A5

/-- Ax4 (Gödel) = A3 (Scott): God-like is positive. -/
theorem Ax4_eq_A3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (Godlike P) w :=
  SA.A3

/-! ## Section 7: Kanckos and Lethen's Analysis

### 7.1 The Flattening Result

A central insight of Kanckos and Lethen is that under axioms A1 and A4 with S5,
positivity becomes **world-independent**. Since A4 says P(φ) → □P(φ) (positive
properties are necessarily positive), and A1 gives ¬P(φ) → P(¬φ) → □P(¬φ) → ¬P(φ)
necessarily, the "positive or not" status of any property is the same at all
(accessible) worlds. This allows "flattening" the modal structure: P can be
treated as a non-modal predicate. -/

/-
**Non-positivity is necessary**: Under A1 and A4, if a property is not positive
    at a world, it is not positive at any accessible world.
    Proof: ¬P(φ,w) → P(¬φ,w) by A1. Then □P(¬φ) by A4. Then ¬P(φ,v) by A1 at v.
-/
theorem nonpositivity_necessary {W ι : Type} {R : W → W → Prop} {_E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v) :
    ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w → ∀ v, R w v → ¬ P φ v := by
  intro w φ h v hv
  exact (A1 v φ).mpr (A4 w _ ((A1 w φ).mp h) v hv)

/-
**Flattening theorem (Kanckos–Lethen)**: Under A1 + A4 + S5, positivity is
    world-independent. P(φ, w) holds if and only if P(φ, v) holds for any two
    worlds w and v in the same equivalence class (which is all worlds in S5).

    This is a key structural insight: the modal logic adds no information about
    *which* properties are positive — that is determined once and for all.
-/
theorem positivity_world_independent {W ι : Type} {R : W → W → Prop}
    {_E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (_A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v)
    (R_symm : ∀ w v : W, R w v → R v w) :
    ∀ w v : W, R w v → ∀ φ : ι → W → Prop, (P φ w ↔ P φ v) := by
  intro w v hv φ
  exact ⟨fun h => A4 w φ h v hv, fun h => A4 v φ h w (R_symm w v hv)⟩

/-! ### 7.2 Axiom Dependency Analysis

We provide a precise characterization of which axioms each main theorem requires.
This extends the modal-logic analysis in `ModalStrength.lean` with an axiom-level
analysis. The key observation (due to Kanckos and Lethen) is that T2 does NOT
require axioms A3 or A5.

#### Summary Table

| Theorem | Axioms Required | Notes |
|---------|----------------|-------|
| T1 (possible exemplification) | A1, A2 | No A3, A4, A5; no frame conditions |
| T2 (Godlike is essence) | A1, A4 | No A2, A3, A5; no frame conditions |
| NegBot (⊥ not positive) | A1, A2 | No A3, A4, A5; no frame conditions |
| PosTop (⊤ is positive) | A2, A3 | No A1, A4, A5; no frame conditions |
| Coro (◇∃ᴱx.G(x)) | A1, A2, A3 | No A4, A5; no frame conditions |
| Monotheism | A1 | No A2, A3, A4, A5; no frame conditions |
| Modal Collapse | A1, A4, + T3 | Can use T3 as hypothesis; see below |
| T3 (□∃ᴱx.G(x)) | A1–A5 | Full axiom system; requires S5 |

The proofs of T1, T2, NegBot, PosTop, Coro in minimal axiom contexts are
already in `ModalStrength.lean` (as `scott_T1_in_K`, `scott_T2_in_K`, etc.).
Below we prove additional minimal-axiom results. -/

/-
**Monotheism from A1 alone**: If two entities are both God-like at the same
    world, they have exactly the same properties. This requires only A1
    (the negation dichotomy) — no other axioms are needed.

    The proof works because God-likeness means "having all positive properties,"
    and A1 ensures that for any property, either it or its negation is positive.
    So both God-like entities must agree on every property.
-/
theorem monotheism_from_A1 {W ι : Type} {_R : W → W → Prop} {_E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) :
    ∀ (x y : ι) (w : W),
    Godlike P x w → Godlike P y w →
    ∀ φ : ι → W → Prop, (φ x w ↔ φ y w) := by
  intros x y w hx hy φ;
  by_cases h : P ( fun z v => z = y ∧ v = w ) w <;> simp_all +decide [ Godlike ];
  · have ⟨rfl, _⟩ := hx _ h; exact Iff.rfl
  · exact absurd rfl (hy _ h rfl)

/-! ### 7.3 Modal Collapse Decomposition

A key insight from the axiom dependency analysis is that modal collapse can be
decomposed: it follows from T3 (necessary existence of God-like entities) combined
with just A1 and A4. The axioms A2, A3, and A5 are only needed insofar as they
contribute to proving T3.

This means that if one found an alternative justification for T3 (e.g., from
different axioms), modal collapse would follow without A2, A3, A5. -/

/-
**Modal collapse from T3 + A1 + A4**: Given that a God-like entity necessarily
    exists (T3), modal collapse follows using only axioms A1 and A4.

    *Proof*: Let φ be true at world w. We want φ true at any accessible v.
    1. By T3, there exists a God-like entity g at w. Since φ(w) holds,
       the property ψ = (fun z u => φ u) satisfies ψ(g,w).
    2. Since g is God-like and ψ(g,w) holds, by A1 we derive P(ψ,w).
       (If ¬P(ψ), then P(¬ψ) by A1, then ¬ψ(g,w) by God-likeness, contradiction.)
    3. By A4, P(ψ,v) holds at v.
    4. By T3, there exists a God-like entity g' at v. Since P(ψ,v) holds,
       ψ(g',v) = φ(v) holds by God-likeness.
-/
theorem modal_collapse_from_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v)
    (hT3 : ∀ w : W, ∃ x, E x w ∧ Godlike P x w) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  intro φ w hw
  obtain ⟨g, hg⟩ := hT3 w;
  intro v hv
  obtain ⟨g', hg'⟩ := hT3 v
  have hψ : P (fun x v => φ v) w := by
    contrapose! A1;
    exact ⟨ w, fun x v => φ v, Or.inl ⟨ A1, fun h => by have := hg.2 ( fun x v => ¬φ v ) h; aesop ⟩ ⟩;
  specialize A1 v ( fun x v => φ v ) ; aesop

/-! ### 7.4 Redundancy and Non-Redundancy of Axioms

We formalize several results about whether axioms are derivable from the others.
The independence results in `IndependenceResults.lean` show:
- A1 is independent of {A2, A3, A4, A5}
- A4 is independent of {A1, A2, A3}

Here we add additional observations about axiom interactions. -/

/-
**A2 derives from A1 + A4 + T3** (conditional): If T3 holds (God-like entities
    necessarily exist), then entailment closure (A2) follows from A1, A4, and T3.

    This is because a God-like entity has all positive properties, and by
    monotheism (from A1), properties that are necessarily entailed by a positive
    property must also hold for all God-like entities, and hence be positive.

    More precisely: if P(φ) and □∀ᴱx(φ(x)→ψ(x)), then at any world w, a God-like
    entity g has φ(g,w), hence ψ(g,w). By monotheism, any property of g is
    positive (using A1's backward direction).
-/
theorem A2_from_A1_A4_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (_A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v)
    (R_refl : ∀ w : W, R w w)
    (hT3 : ∀ w : W, ∃ x, E x w ∧ Godlike P x w) :
    ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w := by
  intro w φ ψ h1 h2
  obtain ⟨x, hx1, hx2⟩ := hT3 w
  have h3 : φ x w := by
    exact hx2 _ h1
  have _h4 : ψ x w := by
    exact h2 _ ( R_refl _ ) _ hx1 h3
  have h5 : P ψ w := by
    contrapose! A1;
    use w, fun y v => ¬ψ y v;
    contrapose! A1; have := hx2 ( fun y v => ¬ψ y v ) ; aesop;
  exact h5

/-! ### 7.5 Godlike Backward Direction from A1

An important lemma that underpins several Kanckos–Lethen observations: under A1,
a God-like entity has a property if and only if that property is positive. The
forward direction (P(φ) → φ(g)) is the definition of God-like. The backward
direction (φ(g) → P(φ)) uses A1. -/

/-
**Godlike backward**: Under A1, if g is God-like at w and φ(g,w) holds,
    then P(φ,w) holds.

    *Proof*: Suppose φ(g,w) but ¬P(φ,w). By A1, P(¬φ,w). Since g is God-like,
    (¬φ)(g,w) holds, i.e., ¬φ(g,w). Contradiction with φ(g,w).
-/
theorem godlike_backward {W ι : Type} {_R : W → W → Prop} {_E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (x : ι) (w : W) (hG : Godlike P x w) :
    ∀ φ : ι → W → Prop, φ x w → P φ w := by
  contrapose! hG;
  unfold Godlike; aesop;

/-
**Godlike biconditional**: Under A1, God-likeness is equivalent to Anderson's
    biconditional God-likeness. A God-like entity has exactly the positive properties.
    This connects Scott's and Anderson's definitions under the full A1 axiom.
-/
theorem godlike_iff_positive {W ι : Type} {_R : W → W → Prop} {_E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (x : ι) (w : W) (hG : Godlike P x w) :
    ∀ φ : ι → W → Prop, (P φ w ↔ φ x w) := by
  have h_contra : ∀ ψ : ι → W → Prop, ¬P ψ w → ¬ψ x w := by
    exact fun ψ hψ => by specialize A1 w ψ; specialize hG ( fun x v => ¬ψ x v ) ; aesop;
  exact fun φ => ⟨ fun h => hG φ h, fun h => Classical.not_not.1 fun h' => h_contra φ h' h ⟩

/-! ### 7.6 Constant Domain Analysis

Under the **constant domain assumption** (all entities exist at all worlds),
the essence and necessary existence conditions simplify. We show that several
properties become easier to establish in this setting.

The constant domain assumption corresponds to `∀ x w, E x w`, which eliminates
the distinction between possibilist and actualist quantifiers. -/

/-
Under constant domains, the essence condition simplifies: the `E y v` guard
    is always true, so essence reduces to "φ entails every property of x."
-/
theorem essence_constant_domain {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} (hE : ∀ x : ι, ∀ w : W, E x w)
    (φ : ι → W → Prop) (x : ι) (w : W) :
    Essence R E φ x w ↔
    (φ x w ∧ ∀ ψ : ι → W → Prop, ψ x w →
      ∀ v, R w v → ∀ y, φ y v → ψ y v) := by
  unfold Essence; aesop;

/-
Under constant domains, necessary existence simplifies: every essence is
    necessarily exemplified (with the E guard trivially satisfied).
-/
theorem necexistence_constant_domain {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} (hE : ∀ x : ι, ∀ w : W, E x w)
    (x : ι) (w : W) :
    NecExistence R E x w ↔
    (∀ φ : ι → W → Prop, Essence R E φ x w →
      ∀ v, R w v → ∃ y, φ y v) := by
  constructor <;> intro h <;> unfold NecExistence at * <;> aesop

/-! ### 7.7 Consistency of Gödel's Ax-Numbering

The consistency of Gödel's Ax-numbering (with Scott's fixed definitions) follows
immediately from the equivalence with Scott's axioms, whose consistency is already
established. -/

/-- **Consistency**: Gödel's Ax-numbered axiom system is satisfiable. -/
theorem GoedelAxNumbering_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ GoedelAxNumbering W ι R E P := by
  obtain ⟨W, ι, R, E, P, hW, hι, hSA⟩ := ScottAxioms_consistent
  exact ⟨W, ι, R, E, P, hW, hι, scottToGoedelAx hSA⟩

/-! ## Section 8: Automated Reasoning Methodology (Documentation)

Section 8 of Benzmüller & Scott (2025) discusses the role of automated reasoning
tools in philosophical logic. The key points, while not formalizable as theorems,
are documented here:

### 8.1 Discovery via Automation

- The inconsistency of Gödel's original axioms (Section 4.2 / `GoedelVariant.lean`)
  was first discovered by the higher-order automated theorem prover LEO-II.
- The countermodels for independence results (Section 7 / `IndependenceResults.lean`)
  were found by Nitpick, a countermodel generator.
- These discoveries preceded human analysis in some cases, demonstrating the value
  of automated tools for philosophical logic.

### 8.2 Verification vs. Discovery

- Automated provers excel at *verification* (confirming that a proof exists) and
  *refutation* (finding countermodels).
- Human insight remains essential for *formulation* (choosing the right definitions
  and axioms) and *interpretation* (understanding what the formal results mean
  philosophically).
- The present Lean 4 formalization provides both: automated tactics handle the
  mechanical proof steps, while the overall structure reflects human understanding.

### 8.3 Methodology: Shallow Embedding

- The shallow embedding approach (modal propositions as `W → Prop`) enables
  direct use of Lean's tactic automation without defining a separate object logic.
- This follows the Benzmüller–Paulson methodology successfully applied in
  Isabelle/HOL (see `ModalLogic.lean` for the embedding).
- Trade-off: meta-theoretic results (completeness, decidability) cannot be stated
  in the shallow embedding; a deep embedding would be needed for those.

### 8.4 Reproducibility

This formalization demonstrates that the entire ontological argument analysis —
including all four variants, independence results, ultrafilter connections,
constructive analysis, and modal strength classification — can be machine-verified
in a single, coherent Lean 4 project. Every theorem is fully proved, and the proofs use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/
