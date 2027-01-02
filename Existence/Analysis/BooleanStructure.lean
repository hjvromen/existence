/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Analysis.UltrafilterResults

/-!
# The Boolean Structure of the Positive Sets

This file continues `UltrafilterResults.lean`. Under Scott's axioms the positive sets of
individuals at a world form an ultrafilter, and in the presence of a God-like individual
`g` this ultrafilter is the principal one at `g`. The results here spell this out in
elementary terms. No category theory is used: the words "representable" and "Stone
point" in some names only point to the analogy, and the statements are about sets.

## Main Results

- `positive_preserves_compl`, `positive_preserves_inf`, `positive_preserves_sup`,
  `positive_preserves_top`, `positive_preserves_bot`, `positive_is_boolean_hom`:
  positivity of sets commutes with complement, finite intersection and finite union.
- `positive_representable`: if `g` is God-like, a set is positive iff it contains `g`.
  `representing_object_unique`: two such individuals are in the same sets.
- `propsOf_indivsOf_gc`, `godlike_in_kernel`, `positive_sets_eq_propsOf`,
  `positive_sets_galois_closed`: the positive sets are the sets that contain `g`.
- `positive_ultrafilter_is_eval`, `stone_point_characterization`, `stone_point_unique`:
  the same facts for the Mathlib `Ultrafilter` of `UltrafilterResults.lean`.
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

/-- **P is a Boolean algebra homomorphism**: The positivity predicate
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

/-! ## Positivity Is Membership of the God-like Individual

If `g` is God-like, then P(S) ↔ g ∈ S. -/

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

/-! ## The Ultrafilter Is Principal

An ultrafilter on `Set ι` is a point of the Stone space of that Boolean algebra. The
positive ultrafilter is principal, so it is one of the points that come from `ι`. -/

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
