/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Analysis.UltrafilterResults

/-!
# Category-Theoretic Perspective on Positive Properties

This file explores the category-theoretic and order-theoretic structure underlying
Scott's ontological argument, extending the ultrafilter results from
`UltrafilterResults.lean`.

The ultrafilter result (`positiveFilter_eq_principal`) hints at deeper connections
to Stone duality and Boolean algebra theory. We make these connections explicit.

## Main Results

### Boolean Algebra Homomorphism Structure
Under Scott's axioms, the positivity predicate P, restricted to world-independent
("lifted") properties, acts as a **Boolean algebra homomorphism** from `Set ι`
(the powerset Boolean algebra of individuals) to `Prop`:

- **`positive_preserves_compl`**: P(Sᶜ) ↔ ¬P(S)
- **`positive_preserves_sup`**: P(S ∪ T) ↔ P(S) ∨ P(T)
- **`positive_preserves_inf`**: P(S ∩ T) ↔ P(S) ∧ P(T)
- **`positive_preserves_top`**: P(Set.univ) holds
- **`positive_preserves_bot`**: ¬P(∅)

### Representability (Yoneda-Style)
- **`positive_representable`**: In the presence of a God-like entity g, P is
  representable: P(S) ↔ g ∈ S. This is a Yoneda-style result — the positivity
  "functor" is represented by the God-like entity.

### Galois Connection (Formal Concept Analysis)
- **`propsOf_indivsOf_gc`**: The maps `propsOf` (all sets containing an individual)
  and `indivsOf` (intersection of a family of sets) satisfy the Galois connection
  property: `F ⊆ propsOf x ↔ x ∈ indivsOf F`.
- **`godlike_in_kernel`**: The God-like entity belongs to the kernel (intersection)
  of all positive sets.
- **`positive_sets_eq_propsOf`**: The positive sets equal the properties of God:
  `positiveSets P w = propsOf g`.

### Stone Duality Interpretation
- **`positive_ultrafilter_is_eval`**: The positive ultrafilter equals evaluation
  at g, connecting to Stone duality where ultrafilters = points of the Stone space.
- **`stone_point_characterization`**: S is in the positive ultrafilter ↔ g ∈ S.
- **`stone_point_unique`**: The Stone point (God-like entity) is unique up to
  property-indiscernibility — the Stone-dual formulation of monotheism.

## Mathematical Interpretation

In Stone duality, ultrafilters on a Boolean algebra B correspond bijectively to
points of the Stone space Spec(B). For B = 𝒫(ι) (the powerset Boolean algebra),
the Stone space is the Stone–Čech compactification βι, whose points are exactly
the ultrafilters on ι.

The result `positiveFilter_eq_principal` shows the positive ultrafilter is
**principal** at the God-like entity g. In Stone duality terms:

- P corresponds to a **principal point** of βι (not a "point at infinity").
- g is the **unique representative** of P.
- The evaluation map `ev_g : 𝒫(ι) → Prop, S ↦ (g ∈ S)` is a Boolean algebra
  homomorphism equal to P.

This gives a precise characterization: **God is the unique individual that
represents the positivity functor**, in exact analogy with the Yoneda lemma.
-/

open Modal

/-! ## Boolean Algebra Homomorphism Properties

We show that P, viewed as a map from `Set ι` (via `liftSet`) to `Prop`,
preserves the Boolean algebra operations. -/

/-- P preserves complementation: P(Sᶜ) ↔ ¬P(S). This is axiom A1 restricted
    to world-independent properties. -/
theorem positive_preserves_compl {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ S : Set ι, Sᶜ ∈ positiveSets P w ↔ ¬ (S ∈ positiveSets P w) := by
  intro S
  apply Iff.intro
  · intro hS hS'
    exact absurd (SA.A1 w (liftSet S)) (by unfold positiveSets at *; aesop)
  · exact fun h => Or.resolve_left (positiveSets_ultra SA w S) h

/-- P preserves finite infimum: P(S ∩ T) ↔ P(S) ∧ P(T). -/
theorem positive_preserves_inf {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ S T : Set ι, S ∩ T ∈ positiveSets P w ↔ (S ∈ positiveSets P w ∧ T ∈ positiveSets P w) := by
  intro S T
  constructor
  · exact fun h => ⟨positiveSets_superset SA w h Set.inter_subset_left,
      positiveSets_superset SA w h Set.inter_subset_right⟩
  · exact fun h => positiveSets_inter SA w h.1 h.2

/-- P preserves finite supremum: P(S ∪ T) ↔ P(S) ∨ P(T). -/
theorem positive_preserves_sup {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ S T : Set ι, S ∪ T ∈ positiveSets P w ↔ (S ∈ positiveSets P w ∨ T ∈ positiveSets P w) := by
  intro S T
  constructor
  · have := positive_preserves_compl SA w
    have := positive_preserves_inf SA w
    contrapose! this
    use Sᶜ, Tᶜ; simp_all +decide
    simp_all +decide [← Set.compl_union, positiveSets]
  · rintro (h | h)
    · exact positiveSets_superset SA w h Set.subset_union_left
    · exact positiveSets_superset SA w h Set.subset_union_right

/-- P preserves top: Set.univ is positive. (Re-export of `positiveSets_univ`.) -/
theorem positive_preserves_top {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    Set.univ ∈ positiveSets P w :=
  positiveSets_univ SA w

/-- P preserves bot: ∅ is not positive. (Re-export of `positiveSets_not_empty`.) -/
theorem positive_preserves_bot {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∅ ∉ positiveSets P w :=
  positiveSets_not_empty SA w

/-- **P is a complete Boolean algebra homomorphism**: The positivity predicate
    preserves all Boolean operations. Combined statement. -/
theorem positive_is_boolean_hom {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    -- Preserves top
    (Set.univ ∈ positiveSets P w) ∧
    -- Preserves bot
    (∅ ∉ positiveSets P w) ∧
    -- Preserves complement
    (∀ S : Set ι, Sᶜ ∈ positiveSets P w ↔ ¬ (S ∈ positiveSets P w)) ∧
    -- Preserves inf
    (∀ S T : Set ι, S ∩ T ∈ positiveSets P w ↔
      (S ∈ positiveSets P w ∧ T ∈ positiveSets P w)) ∧
    -- Preserves sup
    (∀ S T : Set ι, S ∪ T ∈ positiveSets P w ↔
      (S ∈ positiveSets P w ∨ T ∈ positiveSets P w)) :=
  ⟨positive_preserves_top SA w, positive_preserves_bot SA w,
   positive_preserves_compl SA w, positive_preserves_inf SA w,
   positive_preserves_sup SA w⟩

/-! ## Representability (Yoneda-Style)

The positivity predicate P is "representable" by the God-like entity g:
P(S) ↔ g ∈ S. This is analogous to the Yoneda lemma in category theory,
where a representable presheaf is determined by evaluation at its representing
object. -/

/-- **Representability**: In the presence of a God-like entity, P is representable.
    P(S) ↔ g ∈ S. God is the "representing object" for the positivity functor. -/
theorem positive_representable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    ∀ S : Set ι, S ∈ positiveSets P w ↔ g ∈ S :=
  fun S => ⟨godlike_mem_of_positive SA w g hg S, positive_of_godlike_mem SA w g hg S⟩

/-- The representing object is unique (up to property-indiscernibility):
    if both g and g' represent P, then they have exactly the same set-membership.
    This is the category-theoretic "uniqueness of representing objects." -/
theorem representing_object_unique {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g g' : ι) (hg : Godlike P g w) (hg' : Godlike P g' w) :
    ∀ S : Set ι, g ∈ S ↔ g' ∈ S := by
  intro S
  rw [← positive_representable SA w g hg, ← positive_representable SA w g' hg']

/-! ## Galois Connection (Formal Concept Analysis)

The membership relation `∈ : ι → Set ι → Prop` induces a Galois connection
between individuals and families of sets:

- `propsOf x` = the set of all sets containing x (the principal filter at x)
- `indivsOf F` = the set of all individuals in every set in F (the kernel)

In formal concept analysis, this is the "derivation operator" induced by the
context (ι, Set ι, ∈). The closed sets on the property side are exactly the
principal filters, and the God-like entity defines the unique fixed point
corresponding to the positive properties. -/

/-- The set of all sets containing a given individual (principal filter at x). -/
def propsOf {ι : Type} (x : ι) : Set (Set ι) :=
  {S : Set ι | x ∈ S}

/-- The set of all individuals belonging to every set in a family (kernel). -/
def indivsOf {ι : Type} (F : Set (Set ι)) : Set ι :=
  {x : ι | ∀ S ∈ F, x ∈ S}

/-- `propsOf` and `indivsOf` satisfy the Galois connection property:
    `F ⊆ propsOf x ↔ x ∈ indivsOf F`. -/
theorem propsOf_indivsOf_gc {ι : Type} :
    ∀ (F : Set (Set ι)) (x : ι), F ⊆ propsOf x ↔ x ∈ indivsOf F :=
  fun _ _ => Eq.to_iff rfl

/-- **God-like entity in kernel**: If g is God-like, then g belongs to the
    kernel of all positive sets — God has every positive property. -/
theorem godlike_in_kernel {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    g ∈ indivsOf (positiveSets P w) :=
  fun S hS => godlike_mem_of_positive SA w g hg S hS

/-- **Positive sets as properties of God**: If g is God-like, then the positive
    sets equal the properties of g: `positiveSets P w = propsOf g`. -/
theorem positive_sets_eq_propsOf {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    positiveSets P w = propsOf g :=
  Set.ext fun S => (positive_representable SA w g hg S)

/-- **Closure operator characterization**: The positive sets are a "closed"
    element of the Galois connection — every individual in the kernel of the
    positive sets has every positive property. This means the positive properties
    are exactly the properties shared by all individuals that have every positive
    property. -/
theorem positive_sets_galois_closed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (_SA : ScottAxioms W ι R E P)
    (_w : W) (_g : ι) (_hg : Godlike P _g _w) :
    ∀ x ∈ indivsOf (positiveSets P _w),
    positiveSets P _w ⊆ propsOf x :=
  fun _ hx S hS => hx S hS

/-! ## Stone Duality Interpretation

In Stone duality, an ultrafilter on a Boolean algebra corresponds to a point
of the Stone space. The positive ultrafilter being principal means it corresponds
to an "internal" point (from ι itself), not a point at infinity. -/

/-- **Evaluation characterization**: The positive ultrafilter equals the
    "evaluation at g" ultrafilter. In Stone duality, this means the point of
    the Stone space corresponding to P is the canonical image of g under
    the embedding ι ↪ βι (Stone–Čech compactification). -/
theorem positive_ultrafilter_is_eval {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    (positiveUltrafilter SA w : Filter ι) = Filter.principal {g} := by
  convert positiveFilter_eq_principal SA w g hg using 1

/-- **Stone space characterization**: The positive ultrafilter, viewed as a
    point of the Stone space of 𝒫(ι), is the evaluation functional at g.
    This means: a set S is in the ultrafilter ↔ g ∈ S. -/
theorem stone_point_characterization {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    ∀ S : Set ι, S ∈ (positiveUltrafilter SA w : Filter ι) ↔ g ∈ S := by
  intro S
  convert Set.ext_iff.mp (positive_sets_eq_propsOf SA w g hg) S using 1

/-- **Uniqueness of the Stone point**: The God-like entity is the unique
    individual whose principal ultrafilter equals the positive ultrafilter.
    This is the Stone-dual formulation of monotheism. -/
theorem stone_point_unique {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g g' : ι) (hg : Godlike P g w) (hg' : Godlike P g' w) :
    ∀ φ : ι → W → Prop, (φ g w ↔ φ g' w) :=
  fun φ => Monotheism SA g g' w hg hg' φ
