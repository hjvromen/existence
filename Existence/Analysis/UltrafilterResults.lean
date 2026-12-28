/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Analysis.AdditionalResults

/-!
# Ultrafilter Structure of Positive Properties

This file makes explicit the connection between the positive properties in Scott's
ontological argument and the mathematical theory of ultrafilters.

## Main Results

Under Scott's axioms, at each world w, the positive properties induce an
**ultrafilter on the type of individuals** ι. Specifically, the collection of
sets `{S : Set ι | P(λx _.  x ∈ S, w)}` forms a Mathlib `Ultrafilter ι`.

This formalizes and extends the observation (already implicit in the `ultra`,
`superset_closure`, `intersection_closure`, and `non_triviality` theorems of
`AdditionalResults.lean`) that positive properties satisfy the ultrafilter axioms.

### Individual Results

- **`positiveFilter`**: Constructs a `Filter ι` from the positive properties at a
  fixed world.
- **`positiveUltrafilter`**: Promotes this to an `Ultrafilter ι`, using the ultra
  property (exactly one of φ or ¬φ is positive).
- **`positiveFilter_principal`**: In the presence of a God-like entity g, the
  induced ultrafilter is the principal ultrafilter at g.

## Mathematical Interpretation

The positive properties form an ultrafilter on the Boolean algebra of
"world-independent" properties of individuals. This ultrafilter is:
- **Proper** (non-trivial): the empty set is not positive (NegBot).
- **Closed under finite intersection**: if φ and ψ are positive, so is φ ∧ ψ.
- **Upward closed**: if φ is positive and φ entails ψ, then ψ is positive.
- **Ultra**: for every φ, exactly one of φ and ¬φ is positive.

In models with a God-like entity (which T3 guarantees at every world), this
ultrafilter is the **principal ultrafilter** at the God-like entity — the
collection of all sets containing that entity. This is a strong form of
monotheism: the positive properties are exactly those properties possessed
by God.
-/

open Modal

/-! ## Lifting Sets to Modal Properties -/

/-- Lift a set of individuals to a world-independent modal property. -/
def liftSet {W ι : Type} (S : Set ι) : ι → W → Prop :=
  fun x _ => S x

/-- Unlift a world-independent modal property to a set at a given world. -/
def unliftProp {W ι : Type} (φ : ι → W → Prop) (w : W) : Set ι :=
  {x | φ x w}

/-! ## Filter Construction -/

/-- The collection of sets whose lifted properties are positive. -/
def positiveSets {W ι : Type} (P : (ι → W → Prop) → W → Prop) (w : W) : Set (Set ι) :=
  {S : Set ι | P (liftSet S) w}

/-
Under Scott's axioms, the universal set is positive (from PosTop).
-/
theorem positiveSets_univ {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    Set.univ ∈ positiveSets P w := by
  convert PosTop SA w

/-
Under Scott's axioms, positive sets are closed under supersets.
-/
theorem positiveSets_superset {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ {S T : Set ι}, S ∈ positiveSets P w → S ⊆ T → T ∈ positiveSets P w := by
  intros S T hS hST
  have hP_T : P (fun x v => x ∈ T) w := by
    convert superset_closure SA w _ _ hS _;
    exact fun v hv y hy hyS => hST hyS
  exact hP_T

/-
Under Scott's axioms, positive sets are closed under finite intersection.
-/
theorem positiveSets_inter {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ {S T : Set ι}, S ∈ positiveSets P w → T ∈ positiveSets P w →
    S ∩ T ∈ positiveSets P w := by
  -- By definition of positiveSets, we need to show that P(liftSet (S ∩ T), w) holds.
  intro S T hS hT
  have h_inter : P (fun x v => liftSet S x v ∧ liftSet T x v) w := by
    exact intersection_closure SA w (liftSet S) (liftSet T) hS hT;
  convert h_inter using 1

/-
Under Scott's axioms, the empty set is not positive (from NegBot).
-/
theorem positiveSets_not_empty {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∅ ∉ positiveSets P w := by
  convert NegBot SA;
  constructor;
  · exact fun a w => NegBot SA w;
  · intro h;
    convert h w using 1

/-
Under Scott's axioms, for every set, either it or its complement is positive.
-/
theorem positiveSets_ultra {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ S : Set ι, S ∈ positiveSets P w ∨ Sᶜ ∈ positiveSets P w := by
  cases' SA with R_refl R_symm R_trans A1 A2 A3 A4 A5;
  contrapose! A1;
  use w, fun x v => x ∈ A1.choose;
  exact Or.inl ⟨ A1.choose_spec.1, A1.choose_spec.2 ⟩

/-
Under Scott's axioms, the complement is not positive iff the set is positive.
-/
theorem positiveSets_compl_not_mem_iff {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    ∀ S : Set ι, Sᶜ ∉ positiveSets P w ↔ S ∈ positiveSets P w := by
  intro S
  have h_ultra : S ∈ positiveSets P w ∨ Sᶜ ∈ positiveSets P w := by
    exact positiveSets_ultra SA w S;
  cases h_ultra <;> simp_all +decide [ positiveSets ];
  · have := SA.A1 w ( liftSet S ) ; simp_all +decide [ liftSet ] ;
    convert this using 1;
  · cases SA ; aesop

/-! ## Mathlib Filter and Ultrafilter -/

/-- **The positive property filter**: Under Scott's axioms, the positive properties
    at world w define a `Filter` on the type of individuals ι. -/
noncomputable def positiveFilter {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    Filter ι :=
  { sets := positiveSets P w
    univ_sets := positiveSets_univ SA w
    sets_of_superset := fun hS hST => positiveSets_superset SA w hS hST
    inter_sets := fun hS hT => positiveSets_inter SA w hS hT }

/-- **The positive property ultrafilter**: Under Scott's axioms, the positive
    properties at world w define an `Ultrafilter` on the type of individuals ι.

    This uses `Ultrafilter.ofComplNotMemIff` from Mathlib, which constructs an
    ultrafilter from a filter satisfying the complement characterization. -/
noncomputable def positiveUltrafilter {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) (w : W) :
    Ultrafilter ι :=
  Ultrafilter.ofComplNotMemIff (positiveFilter SA w) (positiveSets_compl_not_mem_iff SA w)

/-! ## Principal Ultrafilter Characterization -/

/-
If a God-like entity g exists at world w, then every positive set contains g.
    This is the forward direction of the God-like biconditional/implication.
-/
theorem godlike_mem_of_positive {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (_SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    ∀ S : Set ι, S ∈ positiveSets P w → g ∈ S := by
  intro S hS; specialize hg ( liftSet S ) ; unfold positiveSets at hS; unfold liftSet at *; aesop;

/-
If a God-like entity g exists at world w, then any set containing g is positive.
-/
theorem positive_of_godlike_mem {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    ∀ S : Set ι, g ∈ S → S ∈ positiveSets P w := by
  intro S hgS
  cases positiveSets_ultra SA w S with
  | inl h => exact h
  | inr h => exact absurd (godlike_mem_of_positive SA w g hg Sᶜ h) (fun h' => h' hgS)

/-
**Principal ultrafilter characterization**: In the presence of a God-like entity g,
    the positive ultrafilter equals the principal ultrafilter at g.

    This means: S is positive at w ↔ g ∈ S. The positive properties are exactly
    those properties possessed by God.
-/
theorem positiveFilter_eq_principal {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P)
    (w : W) (g : ι) (hg : Godlike P g w) :
    (positiveFilter SA w) = Filter.principal {g} := by
  rw [← compl_compl ({g} : Set ι)]
  ext;
  apply Iff.intro;
  · exact fun h => by simpa using godlike_mem_of_positive SA w g hg _ h;
  · -- If $g \in S$, then by the definition of Godlike, $S$ is positive.
    intro hS
    apply positive_of_godlike_mem SA w g hg;
    aesop

/-! ## Rigidity and Modal Collapse -/

/-- **Rigidity is equivalent to modal collapse** (Benzmüller): suppose that there is an
    ultrafilter of sets of individuals at each world, and that a property is positive at a
    world iff the set of individuals that have it there belongs to the ultrafilter. Then
    positivity is rigid (`A4`) iff there is modal collapse. From left to right, the proof
    uses the constant property `fun _ => p`. -/
theorem rigid_iff_collapse_of_ultrafilter {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (U : W → Ultrafilter ι)
    (hP : ∀ φ w, P φ w ↔ {x | φ x w} ∈ U w) :
    (∀ w φ, P φ w → ∀ v, R w v → P φ v) ↔
      ∀ (p : W → Prop) w, p w → ∀ v, R w v → p v := by
  refine ⟨fun A4 p w hw v hv => ?_, fun h w φ hφ v hv => h (P φ) w hφ v hv⟩
  have h1 : P (fun _ => p) w := (hP _ w).mpr (Filter.univ_mem' fun _ => hw)
  obtain ⟨_, hx⟩ := (U v).nonempty_of_mem ((hP _ v).mp (A4 w _ h1 v hv))
  exact hx
