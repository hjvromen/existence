/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Variants.ScottVariant
import Existence.Variants.PrussVariant

/-!
# Varying the Modal Logic: Results Under Weaker Modal Assumptions

This file investigates which results from the ontological argument formalization
depend on which modal principles. The standard formalization assumes S5 throughout
(the accessibility relation R is an equivalence relation — reflexive, symmetric,
and transitive). However, many results hold under strictly weaker modal logics.

## Modal Logic Hierarchy

The standard hierarchy of normal modal logics, classified by frame conditions:

- **K**: No conditions on R (basic normal modal logic)
- **T** (= KT): R is reflexive (validates □φ → φ)
- **S4** (= KT4): R is reflexive and transitive (adds □φ → □□φ)
- **B** (= KTB): R is reflexive and symmetric (adds φ → □◇φ)
- **S5** (= KT5 = KTB4): R is an equivalence relation (adds ◇φ → □◇φ)

## Summary of Results

### Results provable in K (no frame conditions needed)

These results depend *only* on the logical axioms (A1–A5 or F1–F2–N1) and do not
require any structural properties of the accessibility relation R:

- **Scott's T1**: Positive properties are possibly exemplified (needs A1, A2)
- **Scott's T2**: God-likeness is an essence of any God-like entity (needs A1, A4)
- **Scott's NegBot / PosTop**: ⊥ is not positive, ⊤ is positive (needs A1, A2 / A2, A3)
- **Pruss's L1**: Positive properties are pairwise compossible (needs F1, F2)
- **Pruss's L2**: Every positive property is possibly exemplified (needs F1, F2)

The axioms themselves mention R (e.g., A2's entailment is □-quantified), but the
*proofs* do not invoke reflexivity, symmetry, or transitivity as separate hypotheses.

### Results provable in S4 (transitivity, beyond T)

These results require transitivity of R but nothing more:

- **Pruss's L3**: NE → □NE (already proved with explicit `R_trans` in `PrussVariant.lean`)
- **EssHas → EssEssHas**: □φ → □□φ for essential properties (in `PrussVariant.lean`)
- **Pruss's L5**: If A is strongly positive, so is EA

### Results genuinely requiring S5 (symmetry + transitivity)

These results fail without symmetry, even if reflexivity and transitivity are assumed:

- **Scott's T3**: □(∃ᴱx. G x) — the main theorem
- **Pruss's T1**: ∃ necessary being essentially having any strongly positive property
- **Modal Collapse**: φ → □φ

### Counterexamples

We construct explicit countermodels demonstrating that:

- Scott's T3 fails under S4 (reflexive + transitive, without symmetry)
- Pruss's T1 fails under S4

The countermodel uses two worlds (W = Fin 2), one individual (ι = Unit), with
R w v := w ≤ v (reflexive, transitive, but not symmetric). Positivity is defined
as P φ w := φ () 1 (a property is positive iff the entity has it at world 1).
All five Scott axioms hold, yet no God-like entity exists at world 0.

## Philosophical Significance

The dependence of T3 on the S5 axiom scheme B (φ → □◇φ, corresponding to symmetry
of R) has profound philosophical implications. The B axiom embodies the principle that
*what is actual is necessarily possible*. Without it, a God-like entity may exist at
some possible worlds but not at all worlds: necessary existence at one world only
guarantees existence at worlds accessible *from* that world, and in S4, accessibility
is not symmetric.

This means the ontological argument's full force — that God *necessarily* exists —
depends crucially on accepting S5 as the correct modal logic. The weaker modal
logics (S4, T, K) suffice for establishing that positive properties are possibly
exemplified and that God-likeness is an essence, but not for the final step of
"promoting" possible existence to necessary existence across all worlds.
-/

open Modal

/-! ## Section 1: Scott's Results in Logic K

The following theorems demonstrate that key results from Scott's ontological argument
hold under the weakest possible modal logic — logic K, where no structural properties
of the accessibility relation R are assumed. The results are purely consequences of
the logical axioms and do not depend on the modal framework being S5.

While R appears in axioms A2, A4, A5 (through □-quantification and the definitions
of Essence and NecExistence), the *proofs* of T1 and T2 do not require reflexivity,
symmetry, or transitivity as separate hypotheses. -/

/-
**T1 in K**: Positive properties are possibly exemplified.

    This result needs only axioms A1 and A2, with **no frame conditions** on R.
    Compare with `T1` in `ScottVariant.lean`, which assumes full S5.

    *Proof*: Suppose P(φ) but ¬◇∃ᴱx.φ(x). Then □∀ᴱx.¬φ(x), so φ necessarily
    entails ⊥ for existing entities. By A2, P(⊥). But A2 also gives P(⊤) (from
    P(φ) and the trivial entailment φ → ⊤). By A1, P(⊥) ↔ ¬P(⊤). Contradiction.
-/
theorem scott_T1_in_K {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  intro w φ hP
  by_contra hc
  push_neg at hc
  have h_bot : P (fun (_ : ι) (_ : W) => False) w :=
    A2 w φ _ hP (fun v hv y hy hφ => absurd hφ (hc v hv y hy))
  have h_top : P (fun (_ : ι) (_ : W) => True) w :=
    A2 w φ _ hP (fun _ _ _ _ _ => trivial)
  have h_a1 := A1 w (fun (_ : ι) (_ : W) => True)
  have h_not_top : ¬ P (fun (_ : ι) (_ : W) => True) w := by
    rw [h_a1]
    convert h_bot using 2
    simp
  exact h_not_top h_top

/-
**T2 in K**: God-likeness is an essence of any God-like entity.

    This result needs axioms A1 and A4, with **no frame conditions** on R.
    Compare with `T2` in `ScottVariant.lean`, which assumes full S5.

    *Proof*: Given Godlike P x w, we need the essence condition: every property ψ
    of x is necessarily entailed by God-likeness. If ψ x w, then by contradiction
    and A1 we derive P(ψ) w. By A4, P(ψ) holds at any accessible v. Then any
    God-like entity y at v has ψ y v by definition of God-like.
-/
theorem scott_T2_in_K {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v) :
    ∀ w : W, ∀ x : ι,
    Godlike P x w → Essence R E (Godlike P) x w := by
  -- Given that x is God-like at w, we need to show that for any ψ, if ψ x w, then ψ is necessarily entailed by God-likeness.
  intros w x hx
  apply And.intro hx;
  -- By definition of Godlike, if ψ x w, then P ψ w.
  have hPψ : ∀ ψ : ι → W → Prop, ψ x w → P ψ w := by
    intro ψ hψ;
    contrapose! hx;
    exact fun h => hx <| by simpa [ hψ ] using h ( fun x v => ¬ψ x v ) ( by simpa [ hψ ] using A1 w ψ |>.1 hx ) ;
  exact fun ψ hψ v hv y hy hy' => hy' ψ ( A4 w ψ ( hPψ ψ hψ ) v hv )

/-
**NegBot in K**: The absurd property `λx.⊥` is not positive.

    Needs only A1 and A2, with **no frame conditions** on R.
-/
theorem scott_NegBot_in_K {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) :
    ∀ w : W, ¬ P (fun (_ : ι) (_ : W) => False) w := by
  intro w h_bot
  have h_top : P (fun (_ : ι) (_ : W) => True) w :=
    A2 w _ _ h_bot (fun _ _ _ _ h => absurd h id)
  have h_a1 := A1 w (fun (_ : ι) (_ : W) => True)
  have : ¬ P (fun (_ : ι) (_ : W) => True) w := by
    rw [h_a1]
    convert h_bot using 2
    simp
  exact this h_top

/-
**PosTop in K**: The tautological property `λx.⊤` is positive.

    Needs A2 and A3, with **no frame conditions** on R.
-/
theorem scott_PosTop_in_K {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w : W, P (Godlike P) w) :
    ∀ w : W, P (fun (_ : ι) (_ : W) => True) w := by
  exact fun w => A2 _ _ _ ( A3 _ ) fun v hv y hy hy' => by tauto;

/-
**Corollary in K**: A God-like entity possibly exists.

    Follows from T1 (in K) and A3, with **no frame conditions** on R.
-/
theorem scott_Coro_in_K {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w : W, P (Godlike P) w) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v := by
  exact fun w => scott_T1_in_K A1 A2 w (Godlike P) (A3 w)

/-
**T3 in KB**: Necessarily, a God-like entity exists.

    Needs A1–A5 and **symmetry** of R only; reflexivity and transitivity are
    unused. Together with `scott_T3_fails_without_symmetry`, this shows that
    symmetry is sufficient, and that S4 is not. Symmetry is not necessary: Euclidean
    accessibility is sufficient as well (`scott_T3_in_K5`). It reproduces the finding
    of Benzmüller and Woltzenlogel Paleo (ECAI 2014) that KB suffices for T3.

    *Proof*: Let R w u. By the corollary (in K) at u, some v with R u v carries a
    God-like x. By T2 (in K), God-likeness is an essence of x at v, and by A5 and
    God-likeness, x has necessary existence at v. So God-likeness is exemplified
    at every world accessible from v; by symmetry R v u, hence at u.
-/
theorem scott_T3_in_KB {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w : W, P (Godlike P) w)
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v)
    (A5 : ∀ w : W, P (NecExistence R E) w) :
    ∀ w : W, ∀ u, R w u → ∃ x, E x u ∧ Godlike P x u := by
  intro _ u _
  obtain ⟨v, huv, x, -, hxG⟩ := scott_Coro_in_K A1 A2 A3 u
  have hEss : Essence R E (Godlike P) x v := scott_T2_in_K (E := E) A1 A4 v x hxG
  have hNE : NecExistence R E x v := hxG _ (A5 v)
  exact hNE (Godlike P) hEss u (R_symm u v huv)

/-- **T3 in K5**: `T3` also holds if accessibility is Euclidean, that is, if a world that has
    access to two worlds gives the first access to the second. Symmetry is not needed. -/
theorem scott_T3_in_K5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_eucl : ∀ w v u : W, R w v → R w u → R v u)
    (A1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w))
    (A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w : W, P (Godlike P) w)
    (A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v)
    (A5 : ∀ w : W, P (NecExistence R E) w) :
    ∀ w : W, ∀ u, R w u → ∃ x, E x u ∧ Godlike P x u := by
  intro w u hwu
  obtain ⟨v, hwv, x, -, hxG⟩ := scott_Coro_in_K A1 A2 A3 w
  exact hxG _ (A5 v) (Godlike P) (scott_T2_in_K (E := E) A1 A4 v x hxG) u
    (R_eucl w v u hwv hwu)

/-! ## Section 2: Pruss's Results in K and S4

Several of Pruss's results also hold under weaker modal assumptions. Pruss's L3
and the EssHas → EssEssHas result were already proved with explicit transitivity
hypotheses in `PrussVariant.lean` (see `Pruss_L3` and `EssHas_entails_EssEssHas`).
Here we additionally show that L1, L2 need no frame conditions, and L5 needs only
transitivity. -/

/-
**Pruss L1 in K**: Positive properties are pairwise compossible.

    Needs only F1 and F2, with **no frame conditions** on R.

    *Proof*: If A and B are not compossible, then □∀x(A(x) → ¬B(x)).
    By F2, P(¬B). But P(B) → ¬P(¬B) by F1. Contradiction.
-/
theorem pruss_L1_in_K {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (F1 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w)
    (F2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) :
    ∀ w : W, ∀ A B : ι → W → Prop,
    P A w → P B w → Compossible R A B w := by
  intro w A B hA hB;
  by_contra h_not_compossible;
  exact F1 _ _ hB ( F2 _ _ _ hA fun v hv x hx => by unfold Compossible at h_not_compossible; aesop )

/-
**Pruss L2 in K**: Any positive property is possibly exemplified.

    Needs only F1 and F2, with **no frame conditions** on R.
-/
theorem pruss_L2_in_K {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (F1 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w)
    (F2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) :
    ∀ w : W, ∀ A : ι → W → Prop,
    P A w → ∃ v, R w v ∧ ∃ x, A x v := by
  intro w A hPA
  by_contra hc
  push_neg at hc
  have h_neg : P (fun x v => ¬ A x v) w :=
    F2 w A _ hPA (fun v hv y hy => absurd hy (hc v hv y))
  exact F1 w A hPA h_neg

/-- **Pruss T1 in KB4**: for every strongly positive property there is a necessary being
    that has it essentially. Symmetry and transitivity of `R` suffice: by L2 and N1 every
    world has access to some world, and then symmetry and transitivity give reflexivity. -/
theorem pruss_T1_in_KB4 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w) (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (F1 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w)
    (F2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w)
    (N1 : ∀ w : W, P (PrussNE R) w) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w → ∃ x, PrussNE R x w ∧ EssHas R A x w := by
  have R_refl : ∀ w, R w w := fun w =>
    have ⟨v, hv, _⟩ := pruss_L2_in_K F1 F2 w _ (N1 w)
    R_trans w v w hv (R_symm w v hv)
  exact Pruss_T1 ⟨R_refl, R_symm, R_trans, F1, F2, N1⟩

/-- In standard semantics every individual has necessary existence in the sense of Pruss's
    Definition D1, because of the property of being identical to it. The quantifiers range
    over all individuals. No frame condition is needed. -/
theorem prussNE_of_identity {W ι : Type} (R : W → W → Prop) (x : ι) (w : W) :
    PrussNE R x w :=
  ⟨fun y _ => y = x, fun _ _ => rfl, fun _ _ => ⟨x, rfl⟩, fun _ _ _ h => h⟩

/-
**Pruss L5 in S4**: If A is strongly positive, so is EA (essentially having A).

    Needs F2 and **transitivity of R** only (not reflexivity or symmetry).

    *Proof*: EA entails EEA by transitivity (the S4 property □φ → □□φ). Since
    SP(A) means □P(EA), we have P(EA) at any accessible world. By F2 with the
    EA→EEA entailment, P(EEA) at any accessible world. Hence SP(EA).
-/
theorem pruss_L5_in_S4 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (F2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w → StronglyPositive R P (EssHas R A) w := by
  intro A w hA x hx;
  convert F2 _ _ _ ( hA _ hx ) _ using 1;
  exact fun v a y a_1 => EssHas_entails_EssEssHas R_trans A y v a_1

/-! ## Section 3: Counterexamples — Failure Without Symmetry

The most important result of this analysis: Scott's main theorem T3 (□∃ᴱx. G x)
requires a condition on the accessibility relation, such as symmetry (or the Euclidean
property, see `scott_T3_in_K5`). With only reflexivity and transitivity (S4), it fails.

### The Countermodel

- **Worlds**: `W = Fin 2` (two worlds: 0 and 1)
- **Individuals**: `ι = Unit` (one entity: `()`)
- **Accessibility**: `R w v := w ≤ v` — reflexive and transitive, but NOT symmetric
  (world 0 can see world 1, but world 1 cannot see world 0)
- **Existence**: `E () w = True` (the entity exists in all worlds)
- **Positivity**: `P φ w := φ () 1` (a property is positive iff the entity has it
  at world 1; this is constant across worlds)

In this model:
- World 1 is "self-contained": the only world accessible from 1 is itself.
- The entity `()` is God-like at world 1: P φ 1 = φ () 1, so P φ 1 → φ () 1 trivially.
- The entity `()` is NOT God-like at world 0: take φ true at world 1 but false at 0.
- All five Scott axioms (A1–A5) are satisfied.
- T3 fails: at (w=0, v=0), there is no God-like entity.

The asymmetry of R is essential: NecExistence at world 1 guarantees the entity's
existence only at worlds accessible from 1 (i.e., world 1 itself). Since R 1 0 is
false, the guarantee does not extend to world 0.
-/

section Countermodel
/-! We define the countermodel components and verify each property as a separate lemma
    for clarity. -/

/-- The accessibility relation: w can see v iff w ≤ v. -/
private def cm_R : Fin 2 → Fin 2 → Prop := fun w v => w ≤ v

/-- The existence predicate: the entity exists everywhere. -/
private def cm_E : Unit → Fin 2 → Prop := fun _ _ => True

/-- The positivity predicate: P(φ) iff φ holds of `()` at world 1.
    This is deliberately constant across worlds. -/
private def cm_P : (Unit → Fin 2 → Prop) → Fin 2 → Prop := fun φ _ => φ () 1

private lemma cm_R_refl : ∀ w : Fin 2, cm_R w w := le_refl

private lemma cm_R_trans : ∀ w v u : Fin 2, cm_R w v → cm_R v u → cm_R w u :=
  fun _ _ _ => le_trans

private lemma cm_R_not_symm : ¬ ∀ w v : Fin 2, cm_R w v → cm_R v w := by
  simp +decide;
  tauto

private lemma cm_A1 : ∀ w : Fin 2, ∀ φ : Unit → Fin 2 → Prop,
    (¬ cm_P φ w ↔ cm_P (fun x v => ¬ φ x v) w) := by
  aesop

private lemma cm_A2 : ∀ w : Fin 2, ∀ φ ψ : Unit → Fin 2 → Prop,
    cm_P φ w → (∀ v, cm_R w v → ∀ y, cm_E y v → φ y v → ψ y v) → cm_P ψ w := by
  simp +zetaDelta at *;
  unfold cm_P cm_R cm_E; aesop;

private lemma cm_A3 : ∀ w : Fin 2, cm_P (Godlike cm_P) w := by
  exact fun w => fun φ hφ => hφ

private lemma cm_A4 : ∀ w : Fin 2, ∀ φ : Unit → Fin 2 → Prop,
    cm_P φ w → ∀ v, cm_R w v → cm_P φ v := by
  unfold cm_P; aesop;

private lemma cm_A5 : ∀ w : Fin 2, cm_P (NecExistence cm_R cm_E) w := by
  unfold cm_P NecExistence; simp +decide ;
  unfold cm_R cm_E Essence at * ; aesop

private lemma cm_T3_fails :
    ∃ w v : Fin 2, cm_R w v ∧ ¬ ∃ x : Unit, cm_E x v ∧ Godlike cm_P x v := by
  unfold cm_R cm_E Godlike cm_P;
  norm_num +zetaDelta at *;
  exact fun x => ⟨ fun _ w => w = 1, by simp +decide ⟩

end Countermodel

/-- **Scott's T3 fails under S4**: There exists a model satisfying all of Scott's
    axioms A1–A5, where R is reflexive and transitive (S4 frame) but not symmetric,
    and T3 (□∃ᴱx. G x) fails.

    This demonstrates that the symmetry of the accessibility relation —
    corresponding to the S5 axiom scheme B (φ → □◇φ) — is essential for the
    ontological argument's main theorem. -/
theorem scott_T3_fails_without_symmetry :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    -- Frame: reflexive + transitive (S4) but not symmetric
    (∀ w : W, R w w) ∧
    (∀ w v u : W, R w v → R v u → R w u) ∧
    (¬ ∀ w v : W, R w v → R v w) ∧
    -- All five Scott axioms hold
    (∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
    (∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
    (∀ w : W, P (Godlike P) w) ∧
    (∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v) ∧
    (∀ w : W, P (NecExistence R E) w) ∧
    -- T3 fails
    (∃ w v : W, R w v ∧ ¬ ∃ x, E x v ∧ Godlike P x v) :=
  ⟨Fin 2, Unit, cm_R, cm_E, cm_P,
   cm_R_refl, cm_R_trans, cm_R_not_symm,
   cm_A1, cm_A2, cm_A3, cm_A4, cm_A5, cm_T3_fails⟩

/-
**Pruss's T1 fails under S4**: There exists a model satisfying Pruss's
    axioms F1, F2, N1, where R is reflexive and transitive (S4) but not symmetric,
    and T1 fails for some strongly positive property.

    The same countermodel (P φ w := φ () 1, R := (· ≤ ·) on Fin 2) works:
    take A = fun _ w => w = 1. Then A is strongly positive at world 0 (since
    EssHas R A () 1 = A () 1 = True), but EssHas R A () 0 = A () 0 ∧ A () 1 = False,
    so no entity essentially has A at world 0.
-/
theorem pruss_T1_fails_without_symmetry :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    -- S4 frame
    (∀ w : W, R w w) ∧
    (∀ w v u : W, R w v → R v u → R w u) ∧
    (¬ ∀ w v : W, R w v → R v w) ∧
    -- Pruss's axioms F1, F2, N1
    (∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w) ∧
    (∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) ∧
    (∀ w : W, P (PrussNE R) w) ∧
    -- T1 fails for some strongly positive property
    (∃ (A : ι → W → Prop) (w : W),
      StronglyPositive R P A w ∧ ¬ ∃ x, PrussNE R x w ∧ EssHas R A x w) := by
  refine ⟨Fin 2, PUnit, fun w v => w ≤ v, fun φ _ => φ PUnit.unit 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_refl
  · exact fun _ _ _ => le_trans
  · simp [show ¬((0 : Fin 2) ≥ 1) from by omega]
  · aesop
  · intro w φ ψ hφ hψ; exact hψ 1 (by omega) PUnit.unit hφ
  · intro w; simp [PrussNE]; exact ⟨fun _ _ => True, trivial, PUnit.unit, trivial⟩
  · refine ⟨fun _ w => w = 1, 0, ?_, ?_⟩
    · -- StronglyPositive: ∀ v, 0 ≤ v → P (EssHas R A) v
      -- = ∀ v, 0 ≤ v → EssHas (≤) (fun _ w => w = 1) PUnit.unit 1
      -- = ∀ v, 0 ≤ v → (1 = 1 ∧ ∀ u, 1 ≤ u → u = 1)
      intro v _; simp [EssHas]
    · -- EssHas (≤) (fun _ w => w = 1) x 0 = (0 = 1) ∧ ... = False
      push_neg; intro x; simp [EssHas]

/-! ## Section 4: Summary Table

The results of this file, combined with those already proved with explicit modal
hypotheses in `PrussVariant.lean`, give a complete picture of the modal strength
requirements:

| Result | Min. Logic | Axioms Used | Frame Property |
|--------|-----------|-------------|----------------|
| Scott T1 | K | A1, A2 | None |
| Scott T2 | K | A1, A4 | None |
| Scott NegBot | K | A1, A2 | None |
| Scott PosTop | K | A2, A3 | None |
| Scott Coro | K | A1, A2, A3 | None |
| Pruss L1 | K | F1, F2 | None |
| Pruss L2 | K | F1, F2 | None |
| Pruss L3 | S4 | — | Transitivity |
| Pruss L5 | S4 | F2 | Transitivity |
| EssHas→EssEssHas | S4 | — | Transitivity |
| **Scott T3** | **KB or K5** | A1–A5 | **Symmetry, or Euclidean** |
| **Pruss T1** | **KB4** | F1, F2, N1 | **Symmetry + Transitivity** |
| Modal Collapse | KB | A1, A2, A5 (`R_trivial_from_A1_half`) | Symmetry |
-/