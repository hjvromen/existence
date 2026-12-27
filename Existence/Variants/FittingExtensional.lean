/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameClassification

/-!
# Fitting's extensional variant of Gödel's argument (2002)

This file formalizes the variant that Fitting proposes in

  Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer, ch. 11, §9
  ("A Solution"), pp. 164–166.

In the body of his chapter 11, Fitting formalizes Gödel's argument with
*intensional* properties: a property is a function from worlds to sets of
individuals, which is what a term of type `ι → W → Prop` is in the shallow
embedding. Sobel's proof of modal collapse instantiates a property variable with
such a world-dependent property. In §9 Fitting proposes to read the property
quantifiers *extensionally* instead: positiveness becomes a (world-dependent)
predicate of *extensional* properties, that is, of sets of individuals
(`ι → Prop`), and the property variables in the axioms and in the definitions of
God-likeness, essence and necessary existence range over sets of individuals.

The axioms follow Fitting's numbering, with the types changed as in his §9:

* `A1`: Axioms 11.3A and 11.3B, `¬P(X) ↔ P(¬X)`;
* `A2`: Revised Axiom 11.5, closure under necessary entailment among existing
  individuals;
* `A3`: Axiom 11.10, the intersection of any family of positive properties is
  positive (Fitting derives `P(G)` from it, Proposition 11.16);
* `A4`: Axiom 11.11, `P(X) → □P(X)`;
* `A5`: Revised Axiom 11.25, `P(↓N)`: the extension of necessary existence is
  positive.

Fitting's variant has been mechanised in Isabelle/HOL by Fuenmayor and
Benzmüller (2017). The system in `Analysis/FittingIntensionalLogic.lean` is a
different, more general construction (an abstract type of intensions with an
extension map) and is not Fitting's own.

## Main results

- `fittingExt_T1`: positive properties are possibly exemplified.
- `fittingExt_posG`: the extension of God-likeness is positive (Prop. 11.16).
- `fittingExt_T2`: the extension of God-likeness is an essence of any God-like
  individual.
- `fittingExt_T3`: at every world a God-like individual exists, so `□∃ᴱx. G x`.
- `fittingExt_unique`, `fittingExt_necessary_being`: the God-like individual is
  unique and exists at every accessible world.
- `FittingExtAxioms_consistent`, `fittingExt_no_modal_collapse`: the axioms have a
  model, and a model in which modal collapse fails.
- `fittingExt_iff_plantinga`: a frame supports Fitting's variant if and only if it
  supports Plantinga's system (tier 2 of the frame classification).
-/

open Modal

/-! ## Definitions -/

/-- `x` is God-like at `w`: it has every extensional property that is positive
    at `w` (Fitting's `G` with `Y` of extensional type). -/
def FittingExtGodlike {W ι : Type} (P : (ι → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ Y : ι → Prop, P Y w → Y x

/-- The extensional property `Y` is an essence of `x` at `w`: `x` has `Y`, and
    `Y` necessarily entails, among existing individuals, every extensional
    property of `x` (Fitting's revised `ℰ`). -/
def FittingExtEssence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (Y : ι → Prop) (x : ι) : W → Prop :=
  fun w => Y x ∧ ∀ Z : ι → Prop, Z x → ∀ v, R w v → ∀ y, E y v → Y y → Z y

/-- Necessary existence: every essence of `x` is necessarily exemplified by an
    existing individual (Fitting's revised `N`). -/
def FittingExtNecExistence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    ι → W → Prop :=
  fun x w => ∀ Y : ι → Prop, FittingExtEssence R E Y x w →
    ∀ v, R w v → ∃ y, E y v ∧ Y y

/-! ## Axioms -/

/-- **Fitting's extensional variant** (2002, ch. 11, §9). The primitive `P` is a
    world-dependent predicate of extensional properties. -/
structure FittingExtAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (P : (ι → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- Axioms 11.3A and 11.3B: a property is non-positive iff its negation is positive. -/
  A1 : ∀ (w : W) (Y : ι → Prop), ¬ P Y w ↔ P (fun x => ¬ Y x) w
  /-- Revised Axiom 11.5: positivity is closed under necessary entailment among
      existing individuals. -/
  A2 : ∀ (w : W) (X Y : ι → Prop),
    P X w → (∀ v, R w v → ∀ x, E x v → X x → Y x) → P Y w
  /-- Axiom 11.10: the intersection of a family of positive properties is positive. -/
  A3 : ∀ (w : W) (Z : (ι → Prop) → Prop), (∀ X, Z X → P X w) →
    ∀ X : ι → Prop, (∀ x, X x ↔ ∀ Y, Z Y → Y x) → P X w
  /-- Axiom 11.11: positive properties are necessarily positive. -/
  A4 : ∀ (w : W) (Y : ι → Prop), P Y w → ∀ v, R w v → P Y v
  /-- Revised Axiom 11.25: the extension of necessary existence is positive. -/
  A5 : ∀ w : W, P (fun x => FittingExtNecExistence R E x w) w

/-! ## Theorems -/

section Theorems

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → Prop) → W → Prop}

/-- Positive properties are possibly exemplified (the extensional analogue of
    Proposition 11.8). -/
theorem fittingExt_T1 (FA : FittingExtAxioms W ι R E P) (w : W) (Y : ι → Prop)
    (h : P Y w) : ∃ v, R w v ∧ ∃ x, E x v ∧ Y x := by
  by_contra hne
  have hent : ∀ v, R w v → ∀ x, E x v → Y x → ¬ Y x := by
    intro v hv x hx hY _
    exact hne ⟨v, hv, x, hx, hY⟩
  exact (FA.A1 w Y).mpr (FA.A2 w Y (fun x => ¬ Y x) h hent) h

/-- The extension of God-likeness is positive (Proposition 11.16). -/
theorem fittingExt_posG (FA : FittingExtAxioms W ι R E P) (w : W) :
    P (fun x => FittingExtGodlike P x w) w :=
  FA.A3 w (fun Y => P Y w) (fun _ h => h) (fun x => FittingExtGodlike P x w)
    (fun _ => ⟨fun h => h, fun h => h⟩)

/-- Every property of a God-like individual is positive. -/
theorem fittingExt_pos_of_has (FA : FittingExtAxioms W ι R E P) {x : ι} {w : W}
    (hG : FittingExtGodlike P x w) (Z : ι → Prop) (hZ : Z x) : P Z w := by
  by_contra hn
  exact hG (fun y => ¬ Z y) ((FA.A1 w Z).mp hn) hZ

/-- The extension of God-likeness is an essence of any God-like individual. -/
theorem fittingExt_T2 (FA : FittingExtAxioms W ι R E P) {x : ι} {w : W}
    (hG : FittingExtGodlike P x w) :
    FittingExtEssence R E (fun y => FittingExtGodlike P y w) x w :=
  ⟨hG, fun Z hZ _ _ _ _ hy => hy Z (fittingExt_pos_of_has FA hG Z hZ)⟩

/-- **Fitting's conclusion**: at every world a God-like individual exists. Since
    this holds at every world, it is `□∃ᴱx. G x`. -/
theorem fittingExt_T3 (FA : FittingExtAxioms W ι R E P) (w : W) :
    ∃ x, E x w ∧ FittingExtGodlike P x w := by
  obtain ⟨v, _, x, _, hG⟩ := fittingExt_T1 FA w _ (fittingExt_posG FA w)
  have hG' : FittingExtGodlike P x w := hG
  have hNE : FittingExtNecExistence R E x w :=
    hG' (fun y => FittingExtNecExistence R E y w) (FA.A5 w)
  exact hNE (fun y => FittingExtGodlike P y w) (fittingExt_T2 FA hG') w (FA.R_refl w)

/-- Positivity does not vary along accessibility. -/
theorem fittingExt_pos_rigid (FA : FittingExtAxioms W ι R E P) {w v : W}
    (h : R w v) (Y : ι → Prop) : P Y w ↔ P Y v :=
  ⟨fun hp => FA.A4 w Y hp v h, fun hp => FA.A4 v Y hp w (FA.R_symm w v h)⟩

/-- God-likeness does not vary along accessibility. -/
theorem fittingExt_G_rigid (FA : FittingExtAxioms W ι R E P) {w v : W}
    (h : R w v) {x : ι} : FittingExtGodlike P x w ↔ FittingExtGodlike P x v :=
  ⟨fun hG Y hY => hG Y ((fittingExt_pos_rigid FA h Y).mpr hY),
   fun hG Y hY => hG Y ((fittingExt_pos_rigid FA h Y).mp hY)⟩

/-- At most one individual is God-like at a world. -/
theorem fittingExt_unique (FA : FittingExtAxioms W ι R E P) {x y : ι} {w : W}
    (hx : FittingExtGodlike P x w) (hy : FittingExtGodlike P y w) : y = x :=
  hy (fun z => z = x) (fittingExt_pos_of_has FA hx (fun z => z = x) rfl)

/-- The God-like individual exists, and is God-like, at every accessible world. -/
theorem fittingExt_necessary_being (FA : FittingExtAxioms W ι R E P) (w : W) :
    ∃ x, ∀ v, R w v → E x v ∧ FittingExtGodlike P x v := by
  obtain ⟨x, _, hG⟩ := fittingExt_T3 FA w
  refine ⟨x, fun v hv => ?_⟩
  obtain ⟨y, hyE, hyG⟩ := fittingExt_T3 FA v
  have hxv : FittingExtGodlike P x v := (fittingExt_G_rigid FA hv).mp hG
  have hyx : y = x := fittingExt_unique FA hxv hyG
  rw [hyx] at hyE
  exact ⟨hyE, hxv⟩

end Theorems

/-! ## Consistency, and a model without modal collapse -/

/-- On a one-individual domain, a set of individuals is positive when the
    individual belongs to it. -/
def fittingExtPos {W : Type} : (Unit → Prop) → W → Prop := fun Y _ => Y ()

/-- For any type of worlds, with total accessibility and one individual that
    exists everywhere, `fittingExtPos` satisfies Fitting's axioms. -/
theorem fittingExt_model (W : Type) :
    FittingExtAxioms W Unit (fun _ _ => True) (fun _ _ => True) fittingExtPos :=
  { R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    A1 := fun _ _ => Iff.rfl
    A2 := fun w _ _ h hent => hent w trivial () trivial h
    A3 := fun _ _ hZ _ hX => (hX ()).mpr (fun Y hY => hZ Y hY)
    A4 := fun _ _ h _ _ => h
    A5 := fun w => by
      show FittingExtNecExistence (fun _ _ => True) (fun _ _ => True) () w
      intro Y hess v _
      exact ⟨(), trivial, hess.1⟩ }

/-- Fitting's axioms are consistent. -/
theorem FittingExtAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → Prop) → W → Prop), Nonempty W ∧ FittingExtAxioms W ι R E P :=
  ⟨Unit, Unit, _, _, _, ⟨()⟩, fittingExt_model Unit⟩

/-- Fitting's axioms do not entail modal collapse: in a two-world model some
    proposition is true at one world and false at an accessible one. -/
theorem fittingExt_no_modal_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → Prop) → W → Prop), FittingExtAxioms W ι R E P ∧
      ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v :=
  ⟨Bool, Unit, _, _, _, fittingExt_model Bool,
    fun b => b = true, true, false, trivial, rfl, fun h => Bool.noConfusion h⟩

/-! ## The frames of Fitting's variant are Plantinga's frames -/

open FrameClassification

/-- Fitting's frames support Plantinga's system: the God-like individual is a
    necessary being. -/
theorem fittingExt_frame_plantinga {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → Prop) → W → Prop}
    (FA : FittingExtAxioms W ι R E P) : ∃ ME, PlantingaAxioms W ι R E ME := by
  refine ⟨fun _ _ => True, ?_⟩
  exact {
    R_refl := FA.R_refl
    R_symm := FA.R_symm
    R_trans := FA.R_trans
    possibility := fun w => by
      obtain ⟨x, hx⟩ := fittingExt_necessary_being FA w
      refine ⟨w, FA.R_refl w, x, (hx w (FA.R_refl w)).1, ?_⟩
      intro u hu
      exact ⟨(hx u hu).1, trivial⟩ }

/-- Plantinga's frames support Fitting's variant: choose a necessary being
    uniformly on each class of mutually accessible worlds, and let the positive
    sets be the sets that contain it. -/
theorem plantinga_frame_fittingExt {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    ∃ P : (ι → Prop) → W → Prop, FittingExtAxioms W ι R E P := by
  by_cases hW : Nonempty W
  · obtain ⟨w0⟩ := hW
    obtain ⟨_, _, x0, _, _⟩ := PA.possibility w0
    haveI : Nonempty ι := ⟨x0⟩
    have hNex : ∀ w, ∃ x, NecBeingAt R E w x := fun w => by
      obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
      exact ⟨x, fun u hu => (hMG u (PA.R_trans v w u (PA.R_symm w v hv) hu)).1⟩
    have hc : ∀ w, NecBeingAt R E w (nbPick R E w) :=
      fun w => Classical.epsilon_spec (hNex w)
    have key : ∀ w v, R w v → nbPick R E w = nbPick R E v := by
      intro w v hwv
      have hset : NecBeingAt R E w = NecBeingAt R E v := by
        funext x
        apply propext
        constructor
        · intro hx u hvu
          exact hx u (PA.R_trans w v u hwv hvu)
        · intro hx u hwu
          exact hx u (PA.R_trans v w u (PA.R_symm w v hwv) hwu)
      unfold nbPick
      rw [hset]
    refine ⟨fun Y w => Y (nbPick R E w), ?_⟩
    exact {
      R_refl := PA.R_refl
      R_symm := PA.R_symm
      R_trans := PA.R_trans
      A1 := fun _ _ => Iff.rfl
      A2 := fun w _ _ h hent =>
        hent w (PA.R_refl w) (nbPick R E w) (hc w w (PA.R_refl w)) h
      A3 := fun w _ hZ _ hX => (hX (nbPick R E w)).mpr (fun Y hY => hZ Y hY)
      A4 := fun w Y h v hv => by
        show Y (nbPick R E v)
        rw [← key w v hv]
        exact h
      A5 := fun w => by
        show FittingExtNecExistence R E (nbPick R E w) w
        intro Y hess v hv
        exact ⟨nbPick R E w, hc w v hv, hess.1⟩ }
  · exact ⟨fun _ _ => True,
      { R_refl := PA.R_refl
        R_symm := PA.R_symm
        R_trans := PA.R_trans
        A1 := fun w => (hW ⟨w⟩).elim
        A2 := fun w => (hW ⟨w⟩).elim
        A3 := fun w => (hW ⟨w⟩).elim
        A4 := fun w => (hW ⟨w⟩).elim
        A5 := fun w => (hW ⟨w⟩).elim }⟩

/-- A frame supports Fitting's extensional variant if and only if it supports
    Plantinga's system. So Fitting's variant belongs to tier 2 of the frame
    classification, with Plantinga's, Spinoza's and Anderson's systems. -/
theorem fittingExt_iff_plantinga {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ P : (ι → Prop) → W → Prop, FittingExtAxioms W ι R E P) ↔
      (∃ ME, PlantingaAxioms W ι R E ME) :=
  ⟨fun ⟨_, h⟩ => fittingExt_frame_plantinga h,
   fun ⟨_, h⟩ => plantinga_frame_fittingExt h⟩

/-- The frames of Fitting's variant are exactly the frames of tier 2. -/
theorem fittingExt_iff_tier_two {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ P : (ι → Prop) → W → Prop, FittingExtAxioms W ι R E P) ↔
      TierFrame R E Tier.two :=
  fittingExt_iff_plantinga R E
