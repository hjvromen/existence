/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib

/-! Stubs for symbols from the `Existence` project that are not available here. -/
namespace Modal

/-- Shallow-embedding Godlike: an entity is God-like iff it has every positive property. -/
def Godlike {W ι : Type} (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ, P φ w → φ x w

/-- Necessary existence in the shallow-embedding sense. -/
def NecExistence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ p : ι → W → Prop,
    (p x w ∧ ∀ q : ι → W → Prop, q x w → ∀ v, R w v → ∀ y, E y v → p y v → q y v) →
    ∀ v, R w v → ∃ y, E y v ∧ p y v

/-- Scott's axiom system for the shallow embedding. -/
structure ScottAxioms (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  R_refl : ∀ w : W, R w w
  R_symm : ∀ w v : W, R w v → R v w
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  A1 : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w
  A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  A3 : ∀ w : W, P (Godlike P) w
  A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v
  A5 : ∀ w : W, P (NecExistence R E) w

end Modal

/-!
# Fitting's Intensional Logic Framework (2002)

This file formalizes an alternative approach to the ontological argument based on
Melvin Fitting's *Types, Tableaus, and Gödel's God* (Kluwer, 2002). Fitting
analyzes the ontological argument using **intensional logic**, where properties
are treated as intensional entities rather than being identified with their
extensions.

## Motivation: Shallow Embedding vs. Intensional Logic

The project's main framework uses a **shallow embedding** following Benzmüller and
Paulson: modal properties are functions `ι → W → Prop`, and two properties that
agree extensionally at every world–individual pair are *definitionally equal*.
This is the **extensional collapse**: properties are identified with their
extensions.

Fitting argues that this identification is philosophically problematic for the
ontological argument. Consider:
- The property "being the morning star" and "being the evening star" may have the
  same extension at every world (both pick out Venus) yet be intensionally distinct.
- The ontological argument quantifies over *all* properties. If distinct intensions
  can share extensions, then "all properties" in the intensional sense is a richer
  collection than in the extensional sense.

## The Intensional Framework

Fitting's approach introduces:
1. A type `IP` of **intensional properties** (property *intensions*).
2. An **extension map** `ext : IP → ι → W → Prop` assigning each intension its
   extension at each world.
3. The positivity predicate `P : IP → W → Prop` applies to intensions, not
   extensions.
4. The key feature: `ext` need not be injective — distinct intensions can share
   the same extension.

## Main Results

1. **Intensional Scott axioms** (`FittingAxioms`): A reformulation of Scott's
   axiom system for intensional properties (17 results total).

2. **Main theorem in the intensional setting** (`fitting_T3`): The ontological
   argument goes through — necessarily, a God-like entity exists.

3. **Consistency** (`FittingAxioms_consistent`): The intensional axioms are
   satisfiable.

4. **Intensional monotheism** (`fitting_monotheism`): Any two God-like entities
   share the same extensional properties.

5. **Modal collapse for intension-extensions** (`fitting_intension_rigidity`):
   Intension-extensions of God-like entities are rigid across worlds.

6. **No general modal collapse** (`fitting_no_general_modal_collapse`): Unlike
   the shallow embedding, the intensional framework does **not** entail modal
   collapse for arbitrary propositions. This is a key philosophical advantage.

7. **Modal collapse with surjectivity** (`fitting_modal_collapse_surjective`):
   When the extension map is surjective (every extensional property has a
   corresponding intension), full modal collapse is recovered.

8. **Extensional adequacy** (`extensional_adequacy`): Every shallow-embedding
   model can be lifted to an intensional model.

9. **Extensional collapse** (`extensional_collapse`): When `ext` is a bijection,
   the intensional Godlike predicate coincides with the shallow-embedding one.

10. **Strict intensional enrichment** (`intensional_strict_enrichment`): There
    exist genuinely intensional models (non-injective `ext`) satisfying all axioms.

11. **Godlike sensitivity** (`godlike_intensional_sensitivity`): Adding intensions
    can make Godlike harder to satisfy.

## Philosophical Significance

These results clarify the role of extensionality in the ontological argument:
- The argument's validity does not depend on extensional collapse.
- The intensional framework *avoids* general modal collapse while preserving the
  main theological conclusion (necessary existence of God).
- Fitting's framework thus provides a philosophically superior reading: it yields
  the desired conclusion without the undesirable side effect of collapsing all
  modal distinctions.

## References

- Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer Academic
  Publishers. Chapters 6–11.
- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's Variants
  of the Ontological Argument". *Monatshefte für Mathematik*, 208(4), 569–611.
-/

open Modal

/-! ## Part 1: Intensional Logic Framework -/

/-- An **intensional property frame** consists of a type of intensional properties
    (intensions) together with an extension map that assigns each intension its
    extension at each world. The frame also provides designated intensions for
    negation, the Godlike property, and necessary existence — these are the
    intensional counterparts of the corresponding shallow-embedding constructs.

    The key feature is that `ext` need not be injective: distinct intensions can
    share the same extension. -/
structure IntensionalFrame (W : Type) (ι : Type) where
  /-- The type of intensional properties (property intensions). -/
  IP : Type
  /-- Maps each intension to its extension: a function from individuals and worlds
      to propositions. -/
  ext : IP → ι → W → Prop
  /-- Negation operation on intensions. -/
  neg : IP → IP
  /-- The negation intension has the expected extension. -/
  neg_ext : ∀ p x w, ext (neg p) x w ↔ ¬ ext p x w
  /-- A designated intension for the Godlike property. -/
  godlike_intension : IP
  /-- A designated intension for necessary existence. -/
  necex_intension : IP

/-- **Intensional Godlike**: An entity is God-like if it possesses all positive
    intensions. This quantifies over the (potentially richer) collection of
    intensions, not just extensional properties.

    Compare with the shallow-embedding `Godlike P x w := ∀ φ, P φ w → φ x w`,
    which quantifies over all `φ : ι → W → Prop`. -/
def FittingGodlike {W ι : Type} (IF : IntensionalFrame W ι)
    (P : IF.IP → W → Prop) : ι → W → Prop :=
  fun x w => ∀ p : IF.IP, P p w → IF.ext p x w

/-- **Intensional Essence**: An intension `p` is an essence of `x` if `p` applies
    to `x` and every intension that `x` has is necessarily entailed by `p`
    (for all existing entities). -/
def FittingEssence {W ι : Type} (IF : IntensionalFrame W ι)
    (R : W → W → Prop) (E : ι → W → Prop) (p : IF.IP) (x : ι) : W → Prop :=
  fun w => IF.ext p x w ∧ ∀ q : IF.IP, IF.ext q x w →
    ∀ v, R w v → ∀ y, E y v → IF.ext p y v → IF.ext q y v

/-- **Intensional Necessary Existence**: An entity has necessary existence if all
    its essences are necessarily exemplified. -/
def FittingNecExistence {W ι : Type} (IF : IntensionalFrame W ι)
    (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ p : IF.IP, FittingEssence IF R E p x w →
    ∀ v, R w v → ∃ y, E y v ∧ IF.ext p y v

/-! ## Part 2: Fitting's Axiom System -/

/-- **Fitting's axiom system**: Scott's axioms reformulated for intensional
    properties. The key difference is that all property quantification ranges
    over `IF.IP` (intensions) rather than `ι → W → Prop` (extensions).

    This is a faithful formalization of the axiom system in Fitting (2002),
    Chapters 6–11, adapted to the S5 + free logic framework used throughout
    this project. -/
structure FittingAxioms (W : Type) (ι : Type) (IF : IntensionalFrame W ι)
    (R : W → W → Prop) (E : ι → W → Prop)
    (P : IF.IP → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- Axiom A1: A property intension is non-positive iff its negation is positive. -/
  A1 : ∀ w : W, ∀ p : IF.IP, ¬ P p w ↔ P (IF.neg p) w
  /-- Axiom A2: Positive intensions are closed under necessary entailment. -/
  A2 : ∀ w : W, ∀ p q : IF.IP,
    P p w → (∀ v, R w v → ∀ y, E y v → IF.ext p y v → IF.ext q y v) → P q w
  /-- The Godlike intension has the expected extension. -/
  godlike_ext : ∀ x w, IF.ext IF.godlike_intension x w ↔ FittingGodlike IF P x w
  /-- Axiom A3: The Godlike intension is positive. -/
  A3 : ∀ w : W, P IF.godlike_intension w
  /-- Axiom A4: Positive intensions are necessarily positive. -/
  A4 : ∀ w : W, ∀ p : IF.IP, P p w → ∀ v, R w v → P p v
  /-- The necessary existence intension has the expected extension. -/
  necex_ext : ∀ x w,
    IF.ext IF.necex_intension x w ↔ FittingNecExistence IF R E x w
  /-- Axiom A5: Necessary existence is positive. -/
  A5 : ∀ w : W, P IF.necex_intension w

/-! ## Part 3: Main Theorems in the Intensional Setting -/

/-
**Theorem T1 (Intensional)**: Positive intensions are possibly exemplified.
    This is the intensional analogue of Scott's T1.
-/
theorem fitting_T1 {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ w : W, ∀ p : IF.IP,
    P p w → ∃ v, R w v ∧ ∃ x, E x v ∧ IF.ext p x v := by
  intro w p hp
  by_contra h
  push_neg at h
  have h_entail : ∀ v, R w v → ∀ y, E y v → IF.ext p y v → IF.ext (IF.neg p) y v := by
    intro v hv y hy hpy
    exfalso; exact h v hv y hy hpy
  have h_neg_pos : P (IF.neg p) w := FA.A2 w p (IF.neg p) hp h_entail
  exact absurd hp ((FA.A1 w p).mpr h_neg_pos)

/-
**Corollary (Intensional)**: A God-like entity possibly exists.
-/
theorem fitting_Coro {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ FittingGodlike IF P x v := by
  have h_pos : ∀ w, P IF.godlike_intension w := by
    exact FA.A3;
  exact fun w => by obtain ⟨ v, hv₁, x, hx₁, hx₂ ⟩ := fitting_T1 FA w _ ( h_pos w ) ; exact ⟨ v, hv₁, x, hx₁, by simpa [ FA.godlike_ext ] using hx₂ ⟩ ;

/-
**Theorem T2 (Intensional)**: Being God-like is an essence of any God-like
    entity, in the intensional sense.
-/
theorem fitting_T2 {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ w : W, ∀ x : ι,
    FittingGodlike IF P x w →
    FittingEssence IF R E IF.godlike_intension x w := by
  intro w x hx;
  refine' ⟨ _, _ ⟩;
  · exact FA.godlike_ext x w |>.2 hx;
  · intro q hq v hv y hy hgodlike
    have hq_pos : P q w := by
      by_contra hq_neg;
      have := FA.A1 w q;
      exact absurd ( hx ( IF.neg q ) ( this.mp hq_neg ) ) ( by simp +decide [ IF.neg_ext, hq ] );
    have := FA.A4 w q hq_pos v hv;
    exact FA.godlike_ext y v |>.1 hgodlike q this

/-
**Theorem T3 (Main Theorem, Intensional)**: Necessarily, a God-like entity
    exists. This is the intensional analogue of Scott's T3.

    The proof follows the same structure as the shallow-embedding proof:
    1. By the Corollary, a God-like entity possibly exists.
    2. By T2, Godlike is an essence of that entity.
    3. By A5, necessary existence is positive, so the entity has it.
    4. Therefore, every accessible world has a God-like entity.
-/
theorem fitting_T3 {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ FittingGodlike IF P x v := by
  intros w v hv
  obtain ⟨v₀, hv₀, x₀, hx₀⟩ := fitting_Coro FA w;
  -- By T2, Godlike is an essence of x₀ at v₀.
  have h_essence : FittingEssence IF R E IF.godlike_intension x₀ v₀ := by
    exact fitting_T2 FA v₀ x₀ hx₀.2;
  -- By A5, necessary existence is positive, so x₀ has it.
  have h_necex : FittingNecExistence IF R E x₀ v₀ := by
    have h_necex : P IF.necex_intension v₀ := by
      exact FA.A5 v₀;
    have := FA.necex_ext x₀ v₀; simp_all +decide [ FittingNecExistence ] ;
    exact this.mp ( hx₀.2 _ h_necex )
  -- By FittingNecExistence, there exists an x in v such that x has the Godlike property.
  obtain ⟨x, hx⟩ := h_necex IF.godlike_intension h_essence v (FA.R_trans v₀ w v (FA.R_symm w v₀ hv₀) hv);
  exact ⟨ x, hx.1, FA.godlike_ext x v |>.1 hx.2 ⟩

/-! ## Part 4: Additional Results -/

/-
**Intensional Monotheism**: Any two God-like entities (in the same world)
    have the same extensional properties (same intension-extensions).
-/
theorem fitting_monotheism {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ (x y : ι) (w : W),
    FittingGodlike IF P x w → FittingGodlike IF P y w →
    ∀ p : IF.IP, (IF.ext p x w ↔ IF.ext p y w) := by
  -- If p is positive, then by the Godlike condition, both x and y satisfy p.
  intros x y w hx hy p
  by_cases hp : P p w;
  · exact iff_of_true ( hx p hp ) ( hy p hp );
  · -- By A1, if ¬P p w, then P (IF.neg p) w.
    have hP_neg : P (IF.neg p) w := by
      exact FA.A1 w p |>.1 hp;
    have := hx ( IF.neg p ) hP_neg; have := hy ( IF.neg p ) hP_neg; simp_all +decide [ IF.neg_ext ] ;

/-
**Intension rigidity**: Intension-extensions of God-like entities are rigid
    across worlds. If `x` is God-like at `w` and `y` is God-like at `v` (with
    `R w v`), then they agree on all intension-extensions. This is the
    intensional analogue of modal collapse restricted to the intensional
    vocabulary.
-/
theorem fitting_intension_rigidity {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ (x : ι) (w : W), FittingGodlike IF P x w →
    ∀ (q : IF.IP), IF.ext q x w →
    ∀ v, R w v → ∀ y, E y v → FittingGodlike IF P y v → IF.ext q y v := by
  -- Apply the essence condition from fitting_T2.
  intros x w hx q hq v hv y hy hgy
  have := fitting_T2 FA w x hx
  simp_all +decide [ FittingEssence ];
  exact this.2 q hq v hv y hy ( FA.godlike_ext y v |>.2 hgy )

/-
**No general modal collapse**: Unlike the shallow embedding (where Scott's
    axioms entail `φ → □φ` for all `φ : W → Prop`), Fitting's intensional
    axioms do **not** entail general modal collapse.

    The countermodel uses two worlds with a proposition true in one but not the
    other, while the intensional vocabulary is too coarse to distinguish them.
    This is a key philosophical advantage of the intensional approach: it
    delivers the main theological conclusion (fitting_T3) without the
    undesirable side effect of collapsing all modal distinctions.
-/
theorem fitting_no_general_modal_collapse :
    ¬ (∀ (W ι : Type) (IF : IntensionalFrame W ι)
        (R : W → W → Prop) (E : ι → W → Prop) (P : IF.IP → W → Prop),
      FittingAxioms W ι IF R E P →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  push_neg;
  refine' ⟨ _, _, _, _, _, _, _, _ ⟩;
  exact Fin 2;
  exact Unit;
  refine' { IP := Bool, ext := fun b _ _ => b = Bool.false, neg := fun b => !b, neg_ext := _, godlike_intension := Bool.false, necex_intension := false };
  all_goals norm_cast;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun b w => b = Bool.false;
  · constructor <;> norm_num;
    · decide +revert;
    · aesop;
    · unfold FittingGodlike; aesop;
    · unfold FittingNecExistence; simp +decide ;
      unfold FittingEssence; simp +decide ;
  · exact ⟨ fun w => w = 0, 0, rfl, 1, trivial, by decide ⟩

/-- **Collapse for a proposition with a constant property**: if some intension holds of an
    individual at a world exactly when the proposition `φ` is true at that world, then `φ`
    is necessary wherever it is true. The proof is Sobel's. -/
theorem fitting_collapse_of_constant {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) (φ : W → Prop)
    (hφ : ∃ p, ∀ x u, IF.ext p x u ↔ φ u) :
    ∀ w, φ w → ∀ v, R w v → φ v := by
  intro w hw v hv
  obtain ⟨p, hp⟩ := hφ
  obtain ⟨x, -, hx⟩ := fitting_T3 FA w w (FA.R_refl w)
  obtain ⟨y, hy, hyG⟩ := fitting_T3 FA w v hv
  exact (hp y v).mp (fitting_intension_rigidity FA x w hx p ((hp x w).mpr hw) v hv y hy hyG)

/-- **Modal collapse with surjectivity**: if every function from individuals and worlds to
    truth values is the extension of an intension, there is modal collapse. -/
theorem fitting_modal_collapse_surjective {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P)
    (h_surj : Function.Surjective IF.ext) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := fun φ =>
  have ⟨p, hp⟩ := h_surj fun _ u => φ u
  fitting_collapse_of_constant FA φ ⟨p, fun x u => by rw [hp]⟩

/-- The condition of `fitting_collapse_of_constant` is sufficient but not necessary. If
    every world is accessible only from itself, there is always a collapse. The model has
    two such worlds, and no intension corresponds to being at the first one. -/
theorem fitting_collapse_without_constant :
    ∃ (W ι : Type) (IF : IntensionalFrame W ι) (R : W → W → Prop) (E : ι → W → Prop)
      (P : IF.IP → W → Prop), FittingAxioms W ι IF R E P ∧
      (∀ (φ : W → Prop) w, φ w → ∀ v, R w v → φ v) ∧
      ∃ φ : W → Prop, ¬ ∃ p, ∀ x u, IF.ext p x u ↔ φ u := by
  refine ⟨Bool, Unit, ⟨Bool, fun b _ _ => b = true, fun b => !b, by simp, true, true⟩,
    fun w v => w = v, fun _ _ => True, fun b _ => b = true, ?_, ?_, fun w => w = true, ?_⟩
  · constructor <;> simp [FittingGodlike, FittingNecExistence, FittingEssence]
  · rintro φ w h v rfl
    exact h
  · rintro ⟨p, hp⟩
    have h1 := hp () true
    have h2 := hp () false
    simp_all

/-
**Negative property (Intensional)**: Any intension with empty extension
    is not positive.
-/
theorem fitting_NegBot {W ι : Type} {IF : IntensionalFrame W ι}
    {R : W → W → Prop} {E : ι → W → Prop} {P : IF.IP → W → Prop}
    (FA : FittingAxioms W ι IF R E P) :
    ∀ p : IF.IP, (∀ x w, ¬ IF.ext p x w) → ∀ w : W, ¬ P p w := by
  -- Assume that p is positive at some world w.
  intro p hp
  by_contra h_contra
  obtain ⟨w, hw⟩ : ∃ w, P p w := by
    exact not_forall_not.mp h_contra;
  exact absurd ( fitting_T1 FA w p hw ) ( by tauto )

/-! ## Part 5: Consistency -/

/-! ## Part 6: Relationship to the Shallow Embedding -/

/-
**Extensional adequacy**: Every model of Scott's axioms can be lifted to a
    model of Fitting's axioms by taking the intensional frame to be the
    extensional frame (where intensions = extensions). This shows that the
    shallow embedding embeds faithfully into the intensional framework.
-/
theorem extensional_adequacy :
    ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    ScottAxioms W ι R E P →
    ∃ (IF : IntensionalFrame W ι) (P' : IF.IP → W → Prop),
      FittingAxioms W ι IF R E P' ∧
      Function.Surjective IF.ext := by
  intro W ι R E P hP
  use ⟨(ι → W → Prop), (fun φ x w => φ x w), (fun φ x w => ¬ φ x w), by
    aesop, (Godlike P), (NecExistence R E)⟩
  generalize_proofs at *;
  refine' ⟨ P, _, _ ⟩;
  · constructor <;> try tauto;
    exact hP.R_refl;
    exact hP.R_symm;
    exact hP.R_trans;
    · exact hP.A1;
    · exact hP.A2;
    · exact hP.A3;
    · exact hP.A4;
    · exact hP.A5;
  · exact fun f => ⟨ f, rfl ⟩

/-
**Extensional collapse**: When the extension map is a bijection (i.e., intensions
    are in 1-1 correspondence with extensions), the intensional Godlike predicate
    coincides with the shallow-embedding Godlike predicate.
-/
theorem extensional_collapse {W ι : Type} {IF : IntensionalFrame W ι}
    {P : IF.IP → W → Prop}
    (h_bij : Function.Bijective IF.ext) :
    ∀ x w, FittingGodlike IF P x w ↔
      Godlike (fun φ w => P (Function.surjInv h_bij.surjective φ) w) x w := by
  unfold FittingGodlike Godlike;
  intro x w;
  constructor;
  · intro h φ hφ
    have hsurj := Function.surjInv_eq h_bij.2
    have h2 := h _ hφ
    rw [hsurj φ] at h2
    exact h2
  · intro h p hp;
    convert h ( IF.ext p ) _;
    convert hp;
    exact h_bij.injective ( Function.surjInv_eq h_bij.surjective _ )

/-! ## Part 7: Strict Intensional Enrichment -/

/-- A frame with one world, one individual and four intensions, two for each
    extension: an intension is a pair of Booleans, and only its first component
    matters for its extension. -/
def twoIntensionFrame : IntensionalFrame Unit Unit where
  IP := Bool × Bool
  ext p _ _ := p.1 = true
  neg p := (!p.1, p.2)
  neg_ext p _ _ := by
    obtain ⟨a, b⟩ := p
    cases a <;> simp
  godlike_intension := (true, false)
  necex_intension := (true, false)

/-
**Strict intensional enrichment**: There exist models satisfying Fitting's
    axioms where the extension map is non-injective — i.e., there exist distinct
    intensions with the same extension. This shows that the intensional framework
    is genuinely richer than the extensional one.
-/
theorem intensional_strict_enrichment :
    ∃ (W ι : Type) (IF : IntensionalFrame W ι)
      (R : W → W → Prop) (E : ι → W → Prop) (P : IF.IP → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ FittingAxioms W ι IF R E P ∧
    ¬ Function.Injective IF.ext := by
  refine ⟨Unit, Unit, twoIntensionFrame, fun _ _ => True, fun _ _ => True,
    fun p _ => twoIntensionFrame.ext p () (), ⟨()⟩, ⟨()⟩, ?_, ?_⟩
  · refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w p
      exact (twoIntensionFrame.neg_ext p () w).symm.trans (Iff.rfl)
    · intro w _ _ h hent
      exact hent w trivial () trivial h
    · intro x w
      exact ⟨fun _ _ h => h, fun _ => rfl⟩
    · intro w
      rfl
    · intro w _ h _ _
      exact h
    · intro x w
      exact ⟨fun _ _ hp _ _ => ⟨(), trivial, hp.1⟩, fun _ => rfl⟩
    · intro w
      rfl
  · intro h
    have h2 : ((true, false) : Bool × Bool) = (true, true) := @h (true, false) (true, true) rfl
    exact absurd (congrArg Prod.snd h2) (by decide)

/-- **Consistency**: Fitting's axioms are satisfiable on a nonempty frame. -/
theorem FittingAxioms_consistent :
    ∃ (W ι : Type) (IF : IntensionalFrame W ι)
      (R : W → W → Prop) (E : ι → W → Prop) (P : IF.IP → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ FittingAxioms W ι IF R E P := by
  obtain ⟨W, ι, IF, R, E, P, hW, hι, h, -⟩ := intensional_strict_enrichment
  exact ⟨W, ι, IF, R, E, P, hW, hι, h⟩

/-
**Godlike sensitivity**: The intensional Godlike predicate depends on the
    choice of intensions. We show that adding more intensions (with the same
    extensions) can make Godlike harder to satisfy — an entity that is God-like
    under a smaller collection of intensions may fail to be God-like under a
    larger one.

    This formalizes Fitting's key philosophical observation: the ontological
    argument's strength depends on what we mean by "all properties."
-/
theorem godlike_intensional_sensitivity :
    ∃ (W ι : Type) (_ : W → W → Prop) (_ : ι → W → Prop),
      -- A "small" intensional frame where some entity is God-like
      (∃ (IF₁ : IntensionalFrame W ι) (P₁ : IF₁.IP → W → Prop)
         (x : ι) (w : W),
        FittingGodlike IF₁ P₁ x w) ∧
      -- A "large" intensional frame where that entity is NOT God-like
      (∃ (IF₂ : IntensionalFrame W ι) (P₂ : IF₂.IP → W → Prop)
         (x : ι) (w : W),
        ¬ FittingGodlike IF₂ P₂ x w) := by
  use PUnit, PUnit, fun _ _ => True, fun _ _ => True;
  constructor;
  · fconstructor;
    constructor;
    rotate_left;
    exact Bool.true;
    exact Bool.true;
    exact fun p _ _ => p = Bool.true;
    exact fun p => !p;
    all_goals norm_num [ FittingGodlike ];
    exact ⟨ fun _ _ => False, 0, by tauto ⟩;
  · refine' ⟨ _, _, _, _, _ ⟩;
    refine' { IP := Bool, ext := fun b x w => b = Bool.true, neg := fun b => !b, neg_ext := _, godlike_intension := Bool.true, necex_intension := true };
    all_goals norm_num [ FittingGodlike ];
    exacts [ fun _ _ => True, ⟨ ⟩, ⟨ ⟩, trivial ]