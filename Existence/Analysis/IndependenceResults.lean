/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.Anderson1990
import Existence.Variants.ScottVariant

/-!
# Independence Results for the Ontological Argument Axioms

This file formalizes independence results for Scott's axiom system, demonstrating
that certain axioms are not derivable from the others by constructing explicit
countermodels.

## Main Results

### Scott's A1 is Independent of {A2, A3, A4, A5}

We construct a model satisfying S5 + A2 + A3 + A4 + A5 but violating Scott's
biconditional A1. The model uses two individuals and defines positivity as the
intersection filter: P(φ) iff all individuals have φ.

This also shows that Anderson's weaker A1 (¬(P(φ) ∧ P(¬φ))) does NOT imply
Scott's stronger A1 (¬P(φ) ↔ P(¬φ)).

### Anderson's own system

In Anderson's own system, with mixed quantifiers, A4 follows from A1, A2 and A3
(`anderson1990_A4_redundant`), and A5 is independent of the other axioms
(`anderson1990_A5_independent`).

### A4 is Independent of {A1, A2, A3}

We construct a two-world model satisfying S5 + A1 + A2 + A3 where A4
(positive properties are necessarily positive) fails.

### Without A3, no ultrafilter

S5 + A1 + A2 + A4 + A5 do not entail that the positive properties form an
ultrafilter (`no_ultrafilter_without_A3`).

### Axioms that are equivalent to the conclusion

Given the other axioms, A2, A3 and A5 are each equivalent to T3 (`A2_iff_T3`,
`A3_iff_T3`, `A5_iff_T3`). A1 is not (`A1_not_from_T3`). Without A4, A5 is not either
(`A5_not_from_A1_A2_A3_T3`).

## Design

Each independence result is proved by:
1. Defining a concrete model (world type, individual type, accessibility relation,
   existence predicate, positivity predicate).
2. Proving that the target axioms hold in the model.
3. Proving that the independent axiom fails in the model.
-/

open Modal

/-! ## A1 is Independent of {S5, A2, A3, A4, A5}

**Model**: W = Unit (one world), ι = Fin 2 (two individuals), R = total,
E = everywhere, P(φ) = φ(0) ∧ φ(1) (positive iff all individuals have it).

In this model:
- A2 holds: if all entities have φ and φ entails ψ, then all entities have ψ.
- A3 holds: Godlike P is the universal property (has all shared properties),
  which is had by all entities.
- A4 holds trivially: only one world.
- A5 holds: NE is satisfied by both entities.
- **A1 fails**: The "intersection filter" {φ | ∀x. φ(x)} is NOT an ultrafilter
  on Fin 2 — there exist properties where neither φ nor ¬φ is had by all entities.
  Specifically, for φ(x) := (x = 0), we have ¬P(φ) and ¬P(¬φ). -/

/-- Model for A1 independence: one world. -/
private abbrev a1W := Unit
/-- Model for A1 independence: two individuals. -/
private abbrev a1Ind := Fin 2
/-- Model for A1 independence: total accessibility. -/
private def a1R : a1W → a1W → Prop := fun _ _ => True
/-- Model for A1 independence: all individuals exist everywhere. -/
private def a1E : a1Ind → a1W → Prop := fun _ _ => True
/-- Model for A1 independence: positivity = all individuals have the property. -/
private def a1P : (a1Ind → a1W → Prop) → a1W → Prop := fun φ _ => φ 0 () ∧ φ 1 ()

/-
A2 holds in the A1-independence model.
-/
private theorem a1_A2_holds : ∀ w : a1W, ∀ φ ψ : a1Ind → a1W → Prop,
    a1P φ w → (∀ v, a1R w v → ∀ y, a1E y v → φ y v → ψ y v) → a1P ψ w := by
  unfold a1P a1R a1E;
  aesop

/-
A3 holds in the A1-independence model.
-/
private theorem a1_A3_holds : ∀ w : a1W, a1P (Godlike a1P) w := by
  unfold a1P Godlike; aesop;

/-
A4 holds trivially in the A1-independence model (one world).
-/
private theorem a1_A4_holds : ∀ w : a1W, ∀ φ : a1Ind → a1W → Prop,
    a1P φ w → ∀ v, a1R w v → a1P φ v := by
  aesop

/-
A5 holds in the A1-independence model.
-/
private theorem a1_A5_holds : ∀ w : a1W, a1P (NecExistence a1R a1E) w := by
  unfold NecExistence Essence; simp +decide ;
  unfold a1P; aesop;

/-
A1 fails in the A1-independence model.
-/
private theorem a1_A1_fails : ∃ (w : a1W) (φ : a1Ind → a1W → Prop),
    ¬(¬ a1P φ w ↔ a1P (fun x v => ¬ φ x v) w) := by
  use (), fun x _ => x = 0;
  simp +decide [ a1P ]

/-- **A1 is independent**: Scott's biconditional A1 is not derivable from
    {S5, A2, A3, A4, A5}. -/
theorem A1_independent :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    (∀ w, P' (NecExistence R' E') w) ∧
    (∃ w φ, ¬(¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w)) := by
  exact ⟨a1W, a1Ind, a1R, a1E, a1P,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    a1_A2_holds, a1_A3_holds, a1_A4_holds, a1_A5_holds,
    a1_A1_fails⟩

/-! ## A4 is Independent of {S5, A1, A2, A3}

**Model**: W = Fin 2 (two worlds), ι = Unit (one individual), R = total,
E = everywhere, P(φ, w) = φ((), w) (principal filter at the unique entity,
evaluated at the current world).

In this model:
- A1 holds: ¬P(φ,w) = ¬φ((),w), P(¬φ,w) = ¬φ((),w). Biconditional holds.
- A2 holds: φ((),w) and (∀v,y. φ(y,v) → ψ(y,v)) implies ψ((),w).
- A3 holds: Godlike P () w = ∀φ. φ((),w) → φ((),w) = True.
- **A4 fails**: A property can be true at one world but not another.
  For φ(x,w) := (w = 0), P(φ,0) = True but P(φ,1) = False. -/

/-- Model for A4 independence: two worlds. -/
private abbrev a4W := Fin 2
/-- Model for A4 independence: one individual. -/
private abbrev a4Ind := Unit
/-- Model for A4 independence: total accessibility. -/
private def a4R : a4W → a4W → Prop := fun _ _ => True
/-- Model for A4 independence: the individual exists everywhere. -/
private def a4E : a4Ind → a4W → Prop := fun _ _ => True
/-- Model for A4 independence: principal filter, world-dependent. -/
private def a4P : (a4Ind → a4W → Prop) → a4W → Prop := fun φ w => φ () w

/-
A1 holds in the A4-independence model.
-/
private theorem a4_A1_holds : ∀ w : a4W, ∀ φ : a4Ind → a4W → Prop,
    (¬ a4P φ w ↔ a4P (fun x v => ¬ φ x v) w) := by
  aesop

/-
A2 holds in the A4-independence model.
-/
private theorem a4_A2_holds : ∀ w : a4W, ∀ φ ψ : a4Ind → a4W → Prop,
    a4P φ w → (∀ v, a4R w v → ∀ y, a4E y v → φ y v → ψ y v) → a4P ψ w := by
  exact fun w φ ψ a a_1 => Function.const a4W (a_1 w trivial () trivial a) w

/-
A3 holds in the A4-independence model.
-/
private theorem a4_A3_holds : ∀ w : a4W, a4P (Godlike a4P) w := by
  unfold a4P Godlike; aesop;

/-
A4 fails in the A4-independence model.
-/
private theorem a4_A4_fails : ∃ (w : a4W) (φ : a4Ind → a4W → Prop) (v : a4W),
    a4R w v ∧ a4P φ w ∧ ¬ a4P φ v := by
  exists 0, fun _ w => w = 0, 1;
  simp +decide [ a4R, a4P ]

/-- **A4 is independent**: A4 is not derivable from {S5, A1, A2, A3}. -/
theorem A4_independent :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ, ¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∃ w φ v, R' w v ∧ P' φ w ∧ ¬ P' φ v) := by
  exact ⟨a4W, a4Ind, a4R, a4E, a4P,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    a4_A1_holds, a4_A2_holds, a4_A3_holds,
    a4_A4_fails⟩

/-! ## Anderson's A1 Does Not Imply Scott's A1

We show that Anderson's weaker A1 (`¬(P(φ) ∧ P(¬φ))`) is strictly weaker than
Scott's A1 (`¬P(φ) ↔ P(¬φ)`). The model from A1Independence satisfies Anderson's
A1 but not Scott's A1. -/

/-
Anderson's A1 is strictly weaker than Scott's A1: there exists a P satisfying
    Anderson's A1 but not Scott's A1.
-/
theorem Anderson_A1_strictly_weaker :
    ∃ (W' ι : Type) (P' : (ι → W' → Prop) → W' → Prop),
    Nonempty W' ∧ Nonempty ι ∧
    (∀ w φ, ¬(P' φ w ∧ P' (fun x v => ¬ φ x v) w)) ∧
    (∃ w φ, ¬(¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w)) := by
  refine ⟨Unit, Bool, fun φ w => ∀ x, φ x w, ⟨()⟩, ⟨true⟩,
    fun _ _ h => h.2 true (h.1 true), (), fun x _ => x = true, fun h => ?_⟩
  exact h.mp (fun h' => Bool.noConfusion (h' false)) true rfl

/-! ## A2 is Independent of {S5, A1, A3, A4, A5}

**Model**: one world, one individual, nothing exists (E is empty), and a property
is positive iff the individual *lacks* it.

- A1 holds: `P(¬φ) = ¬¬φ() = ¬P(φ)`.
- A3 holds: nothing is God-like, since the empty property is positive; so being
  God-like is the empty property, which is positive.
- A4 holds: there is one world.
- A5 holds: with an empty domain the trivial property is an essence that is never
  exemplified by an existing individual, so necessary existence is the empty
  property, which is positive.
- **A2 fails**: the empty property is positive and entails the trivial property,
  which is not positive.

Since `A2_from_A1_A4_T3` derives A2 from A1, A4 and T3, any such model must falsify
T3; here nothing exists at all. -/

/-- Model for A2 independence: positive iff the individual lacks the property. -/
private def a2P : (Unit → Unit → Prop) → Unit → Prop := fun φ w => ¬ φ () w

/-- **A2 is independent**: A2 is not derivable from {S5, A1, A3, A4, A5}. -/
theorem A2_independent :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    Nonempty W' ∧ Nonempty ι ∧
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ, ¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    (∀ w, P' (NecExistence R' E') w) ∧
    (∃ w φ ψ, P' φ w ∧ (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) ∧ ¬ P' ψ w) :=
  ⟨Unit, Unit, fun _ _ => True, fun _ _ => False, a2P, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ => Iff.rfl,
    fun _ hG => hG (fun _ _ => False) (fun h => h),
    fun w _ h v _ => by cases w; cases v; exact h,
    fun w hNE => by
      obtain ⟨_, hy, -⟩ := hNE (fun _ _ => True)
        ⟨trivial, fun _ _ _ _ _ hy _ => False.elim hy⟩ w trivial
      exact hy,
    ⟨(), fun _ _ => False, fun _ _ => True, fun h => h,
      fun _ _ _ _ h => False.elim h, fun h => h trivial⟩⟩

/-! ## A5 is Independent of {S5, A1, A2, A3, A4}

**Model**: two worlds, both accessible from each other, one individual that exists
only at `true`, and a property is positive iff the individual has it at `true`.

- A1–A4 hold: positivity is the principal ultrafilter at the pair `((), true)`,
  and it does not depend on the world of evaluation.
- **A5 fails**: being at world `true` is an essence of the individual at `true`,
  and nothing exists at `false`, so the individual does not exist necessarily. -/

/-- **A5 is independent**: A5 is not derivable from {S5, A1, A2, A3, A4}. -/
theorem A5_independent :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    Nonempty W' ∧ Nonempty ι ∧
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ, ¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    (∃ w, ¬ P' (NecExistence R' E') w) :=
  ⟨Bool, Unit, fun _ _ => True, fun _ w => w = true, fun φ _ => φ () true,
    ⟨true⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ => Iff.rfl,
    fun _ _ _ h hent => hent true trivial () rfl h,
    fun _ _ h => h,
    fun _ _ h _ _ => h,
    ⟨true, fun hNE => by
      obtain ⟨_, hy, -⟩ := hNE (fun _ v => v = true)
        ⟨rfl, fun ψ hψ v _ y _ hv => by
          cases y
          obtain rfl : v = true := hv
          exact hψ⟩ false trivial
      exact Bool.false_ne_true hy⟩⟩

/-! ## A4 is Derivable from {S5, A1, A2, A5} in Standard Semantics

In the shallow embedding every function `W → Prop` is a proposition, so the
property "being in the same state as `x` at `u`" is available, and it is an essence
of `x` at `u`. If `x` necessarily exists, that essence is exemplified at every
accessible world, which forces every accessible world to be `u` itself. Since T1
(from A1 and A2) and A5 give a necessary existent at some accessible world,
accessibility is the identity, and A4 holds trivially.

So the five axioms are not mutually independent in standard semantics: A1, A2, A3
and A5 are independent of the others, but A4 follows from S5, A1, A2 and A5. The
derivation uses a world-naming property, so it does not show that A4 is derivable
in Henkin semantics. -/

/-- Under S5, A1, A2 and A5, accessibility is the identity. -/
theorem R_trivial_from_A1_A2_A5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_symm : ∀ w v, R w v → R v w) (R_trans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (NecExistence R E) w) :
    ∀ w v, R w v → v = w := by
  intro w v hwv
  have hT1 : ∃ u, R w u ∧ ∃ x, E x u ∧ NecExistence R E x u := by
    by_contra h
    push_neg at h
    have hneg : P (fun x v => ¬ NecExistence R E x v) w :=
      A2 w (NecExistence R E) (fun x v => ¬ NecExistence R E x v) (A5 w)
        (fun u hu y hy _ => h u hu y hy)
    exact (A1 w (NecExistence R E)).mpr hneg (A5 w)
  obtain ⟨u, hwu, x, -, hx⟩ := hT1
  have hess : Essence R E (fun y t => ∀ ψ : ι → W → Prop, ψ x u → ψ y t) x u :=
    ⟨fun _ h => h, fun ψ hψ _ _ _ _ hy => hy ψ hψ⟩
  have hcl : ∀ t, R u t → t = u := fun t hut => by
    obtain ⟨y, -, hy⟩ := hx _ hess t hut
    exact hy (fun _ s => s = u) rfl
  have huw : R u w := R_symm w u hwu
  exact (hcl v (R_trans u w v huw hwv)).trans (hcl w huw).symm

/-- **A4 follows from {S5, A1, A2, A5}** in the standard semantics of the embedding. -/
theorem A4_from_A1_A2_A5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_symm : ∀ w v, R w v → R v w) (R_trans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (NecExistence R E) w) :
    ∀ w φ, P φ w → ∀ v, R w v → P φ v := by
  intro w φ h v hwv
  rw [R_trivial_from_A1_A2_A5 R_symm R_trans A1 A2 A5 w v hwv]
  exact h

/-- An individual that has necessary existence at `u` is at a world that has access to no
    other world. This holds on every frame, but only in standard semantics. -/
theorem necExistence_isolates {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {x : ι} {u : W} (hx : NecExistence R E x u) : ∀ t, R u t → t = u := by
  intro t hut
  obtain ⟨y, -, hy⟩ := hx (fun y t => ∀ ψ : ι → W → Prop, ψ x u → ψ y t)
    ⟨fun _ h => h, fun ψ hψ _ _ _ _ hy => hy ψ hψ⟩ t hut
  exact hy (fun _ s => s = u) rfl

/-- By `A2` and `A5`, every property is positive at a world that has access to another
    world, if accessibility is symmetric. -/
theorem all_positive_from_A2_A5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (R_symm : ∀ w v, R w v → R v w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (NecExistence R E) w) {w v : W} (hwv : R w v) (hne : v ≠ w) :
    ∀ φ, P φ w := by
  refine fun φ => A2 w _ φ (A5 w) fun u hwu y _ hy => ?_
  have hw : w = u := necExistence_isolates hy w (R_symm w u hwu)
  subst hw
  exact absurd (necExistence_isolates hy v hwv) hne

/-- **`A2` and `A5` alone give `A4`** on every symmetric frame, in standard semantics. -/
theorem A4_from_A2_A5 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (R_symm : ∀ w v, R w v → R v w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (NecExistence R E) w) :
    ∀ w φ, P φ w → ∀ v, R w v → P φ v := by
  intro w φ h v hwv
  by_cases hvw : v = w
  · exact hvw ▸ h
  · exact all_positive_from_A2_A5 R_symm A2 A5 (R_symm w v hwv) (Ne.symm hvw) φ

/-- `A2` to `A5` do not entail modal collapse, even in S5: let every property be positive.
    So the half of `A1` that is used in `R_trivial_from_A1_half` is needed. The other half
    of `A1` holds in this model. -/
theorem no_collapse_without_A1_half :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    (∀ w φ, ¬ P φ w → P (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
    (∀ w, P (Godlike P) w) ∧
    (∀ w φ, P φ w → ∀ v, R w v → P φ v) ∧
    (∀ w, P (NecExistence R E) w) ∧
    ¬ ∀ (p : W → Prop) w v, R w v → p w → p v :=
  ⟨Bool, Unit, fun _ _ => True, fun _ _ => True, fun _ _ => True,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ => trivial,
    fun h => Bool.false_ne_true (h (fun w => w = true) true false trivial rfl)⟩

/-! ## Without Symmetry, A4 is Independent

The derivation of A4 above uses the symmetry of accessibility. On frames that are
only reflexive and transitive (S4), A4 is independent of A1, A2, A3 and A5.

**Model**: world 0 sees all three worlds, worlds 1 and 2 see only themselves, and one
individual exists everywhere. A property is positive at 0 iff the individual has it
at 1, and positive at 1 or 2 iff the individual has it at that world. Being at world 1
is then positive at 0 but not at 2. -/

/-- **A4 is independent in S4**: without symmetry, A4 is not derivable from
    {S4, A1, A2, A3, A5}. -/
theorem A4_independent_S4 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    (∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
    (∀ w, P (Godlike P) w) ∧ (∀ w, P (NecExistence R E) w) ∧
    ∃ w φ v, R w v ∧ P φ w ∧ ¬ P φ v := by
  let f : Fin 3 → Fin 3 := fun w => if w = 0 then 1 else w
  have hf : ∀ w, f (f w) = f w := by decide
  have hs : ∀ w v, (f w = v ∨ f w = 0) → v = f w := by decide
  have hr : ∀ w, (w = 0 ∨ w = f w) := by decide
  refine ⟨Fin 3, Unit, fun w v => w = 0 ∨ w = v, fun _ _ => True, fun φ w => φ () (f w),
    fun _ => Or.inr rfl, ?_, fun _ _ => Iff.rfl, ?_, ?_, ?_, 0, fun _ v => v = 1, 2,
    Or.inl rfl, rfl, ?_⟩
  · rintro w v u (h | h) h'
    · exact Or.inl h
    · subst h; exact h'
  · intro w φ ψ h hent
    refine hent (f w) ?_ () trivial h
    exact hr w
  · intro w φ h
    simpa [hf] using h
  · intro w φ hφ v hv
    have : v = f w := hs w v hv.symm
    subst this
    exact ⟨(), trivial, hφ.1⟩
  · decide

/-! ## Without A3, the Positive Properties Need Not Form an Ultrafilter

**Model**: one world and three individuals that all exist there; a property is
positive iff at least two of them have it. Being 0 or 1 and being 1 or 2 are both
positive, but their conjunction is not. -/

/-- **Without A3, no ultrafilter**: S5, A1, A2, A4 and A5 do not entail that the
    positive properties are closed under conjunction. -/
theorem no_ultrafilter_without_A3 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    (∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
    (∀ w φ, P φ w → ∀ v, R w v → P φ v) ∧ (∀ w, P (NecExistence R E) w) ∧
    ∃ w φ ψ, P φ w ∧ P ψ w ∧ ¬ P (fun x v => φ x v ∧ ψ x v) w := by
  refine ⟨Unit, Fin 3, fun _ _ => True, fun _ _ => True,
    fun φ _ => (φ 0 () ∧ φ 1 ()) ∨ (φ 0 () ∧ φ 2 ()) ∨ (φ 1 () ∧ φ 2 ()),
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_,
    fun _ _ h _ _ => h, ?_, (), fun x _ => x = 0 ∨ x = 1, fun x _ => x = 1 ∨ x = 2,
    ?_, ?_, ?_⟩
  · intro w φ; tauto
  · intro w φ ψ h hent
    have h0 := hent () trivial 0 trivial
    have h1 := hent () trivial 1 trivial
    have h2 := hent () trivial 2 trivial
    tauto
  · exact fun _ => Or.inl ⟨fun _ h _ _ => ⟨0, trivial, h.1⟩, fun _ h _ _ => ⟨1, trivial, h.1⟩⟩
  all_goals simp

/-! ### Anderson's own system -/

/-- In Anderson's own system (mixed quantifiers), A4 follows from A1, A2, A3 on
    symmetric transitive frames. -/
theorem anderson1990_A4_redundant {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_symm : ∀ w v, R w v → R v w) (R_trans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, P φ w → ¬ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w, P (AndersonGStar R P) w) :
    ∀ w φ, P φ w → ∀ v, R w v → P φ v := by
  intro w φ h v hwv
  have hT1 : ∃ u, R w u ∧ ∃ x, AndersonGStar R P x u := by
    by_contra hn
    push_neg at hn
    exact A1 w _ (A3 w) (A2 w _ _ (A3 w) (fun u hu y hy _ => hn u hu y hy))
  obtain ⟨u, hwu, x, hx⟩ := hT1
  have hbox := (hx _).mp (A3 u)
  have huw := R_symm w u hwu
  have hw := hbox w huw
  have hv := hbox v (R_trans u w v huw hwv)
  exact (hv φ).mpr fun t hvt => (hw φ).mp h t (R_trans w v t hwv hvt)

/-- In the same system, A5 is independent of A1-A4: one world, one possible
    individual, nothing exists. The conclusion fails too. -/
theorem anderson1990_A5_independent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u) ∧
    (∀ w φ, P φ w → ¬ P (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) ∧
    (∀ w, P (AndersonGStar R P) w) ∧
    (∀ w φ, P φ w → ∀ v, R w v → P φ v) ∧
    (∃ w, ¬ P (AndersonNEStar R E) w) ∧ (∃ w, ¬ ∃ x, E x w ∧ AndersonGStar R P x w) := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => False, fun φ _ => φ () (),
    by simp, by simp, by simp, fun _ _ h h' => h' h,
    fun _ _ _ h hh => hh () trivial () h, ?_, fun _ _ h _ _ => h, ⟨(), ?_⟩, ⟨(), by simp⟩⟩
  · exact fun _ φ => ⟨fun h _ _ => h, fun h => h () trivial⟩
  · intro h
    obtain ⟨_, hf, _⟩ := h (fun _ _ => True)
      (fun ψ => ⟨fun h _ _ _ _ => h () trivial, fun h _ _ => h () trivial () trivial⟩) () trivial
    exact hf

/-! ## Which axioms are equivalent to the conclusion?

Rushby (2018) proposes that a premise begs the question if it is equivalent to the
conclusion, given the other premises. We apply this criterion to Scott's axioms, with
`T3` as the conclusion. In S5 with standard semantics, `A2`, `A3`, `A4` and `A5` are each
equivalent to `T3`, given the other four axioms. For `A4` this is trivial: `A4` and `T3`
both follow from the other four axioms. In Henkin semantics it is not true for `A4`, see
`henkin_A4_not_from_T3`. `A1` is not equivalent to `T3`: in the model that shows its
independence, `T3` holds. One half of it is, see `A1_half_iff_T3`. -/

section QuestionBegging

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop}

/-- By `A1`, every property of a God-like individual is positive. -/
theorem positive_of_godlike
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    {w : W} {g : ι} (hg : Godlike P g w) {φ : ι → W → Prop} (hφ : φ g w) : P φ w := by
  by_contra hn
  exact hg _ ((A1 w φ).mp hn) hφ

/-- `A1` and `T3` give `A3`. -/
theorem A3_from_A1_T3 (hrefl : ∀ w, R w w)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (hT3 : ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v) :
    ∀ w, P (Godlike P) w := by
  intro w
  obtain ⟨g, _, hg⟩ := hT3 w w (hrefl w)
  exact positive_of_godlike A1 hg hg

/-- `A1` and `T3` give `A2`. -/
theorem A2_from_A1_T3 (hrefl : ∀ w, R w w)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (hT3 : ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v) :
    ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w := by
  intro w φ ψ hφ hent
  obtain ⟨g, hE, hg⟩ := hT3 w w (hrefl w)
  exact positive_of_godlike A1 hg (hent w (hrefl w) g hE (hg φ hφ))

/-- `A1`, `A4` and `T3` give `A5`. -/
theorem A5_from_A1_A4_T3 (hrefl : ∀ w, R w w)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A4 : ∀ w φ, P φ w → ∀ v, R w v → P φ v)
    (hT3 : ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v) :
    ∀ w, P (NecExistence R E) w := by
  intro w
  obtain ⟨g, _, hg⟩ := hT3 w w (hrefl w)
  refine positive_of_godlike A1 hg fun φ hφ v hv => ?_
  obtain ⟨y, hy, hyG⟩ := hT3 w v hv
  exact ⟨y, hy, hyG φ (A4 w φ (positive_of_godlike A1 hg hφ.1) v hv)⟩

/-- Given the other axioms, `A2` is equivalent to `T3`. -/
theorem A2_iff_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A3 : ∀ w, P (Godlike P) w)
    (A4 : ∀ w φ, P φ w → ∀ v, R w v → P φ v)
    (A5 : ∀ w, P (NecExistence R E) w) :
    (∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ↔
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  ⟨fun A2 => T3 ⟨hrefl, hsymm, htrans, A1, A2, A3, A4, A5⟩, A2_from_A1_T3 hrefl A1⟩

/-- Given the other axioms, `A3` is equivalent to `T3`. -/
theorem A3_iff_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A4 : ∀ w φ, P φ w → ∀ v, R w v → P φ v)
    (A5 : ∀ w, P (NecExistence R E) w) :
    (∀ w, P (Godlike P) w) ↔ ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  ⟨fun A3 => T3 ⟨hrefl, hsymm, htrans, A1, A2, A3, A4, A5⟩, A3_from_A1_T3 hrefl A1⟩

/-- Given the other axioms, `A5` is equivalent to `T3`. -/
theorem A5_iff_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w, P (Godlike P) w)
    (A4 : ∀ w φ, P φ w → ∀ v, R w v → P φ v) :
    (∀ w, P (NecExistence R E) w) ↔ ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  ⟨fun A5 => T3 ⟨hrefl, hsymm, htrans, A1, A2, A3, A4, A5⟩,
    A5_from_A1_A4_T3 hrefl A1 A4⟩

/-- Given the other axioms, `A4` is equivalent to `T3`, because the other axioms entail
    both. This needs standard semantics. -/
theorem A4_iff_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (A1 : ∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w, P (Godlike P) w)
    (A5 : ∀ w, P (NecExistence R E) w) :
    (∀ w φ, P φ w → ∀ v, R w v → P φ v) ↔ ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  have A4 := A4_from_A1_A2_A5 hsymm htrans A1 A2 A5
  ⟨fun _ => T3 ⟨hrefl, hsymm, htrans, A1, A2, A3, A4, A5⟩, fun _ => A4⟩

/-- In S5, Scott's axioms are equivalent to `A1`, `A4` and the conclusion `T3`. -/
theorem scott_iff_A1_A4_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u) :
    ScottAxioms W ι R E P ↔
      (∀ w φ, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) ∧
      (∀ w φ, P φ w → ∀ v, R w v → P φ v) ∧
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v :=
  ⟨fun h => ⟨h.A1, h.A4, T3 h⟩, fun ⟨A1, A4, hT3⟩ =>
    ⟨hrefl, hsymm, htrans, A1, A2_from_A1_T3 hrefl A1 hT3, A3_from_A1_T3 hrefl A1 hT3, A4,
      A5_from_A1_A4_T3 hrefl A1 A4 hT3⟩⟩

/-- `A2`, `A5` and one half of `A1` entail that a world has access only to itself, on every
    symmetric frame. -/
theorem R_trivial_from_A1_half (hsymm : ∀ w v, R w v → R v w)
    (A1h : ∀ w φ, P φ w → ¬ P (fun x v => ¬ φ x v) w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (NecExistence R E) w) : ∀ w v, R w v → v = w := by
  intro w v hwv
  by_contra hne
  have h := all_positive_from_A2_A5 hsymm A2 A5 hwv hne
  exact A1h w _ (h (fun _ _ => True)) (h _)

/-- Given the other axioms, one half of `A1` is equivalent to `T3`: that a property and its
    negation are not both positive. -/
theorem A1_half_iff_T3 (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (A2 : ∀ w φ ψ, P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A3 : ∀ w, P (Godlike P) w)
    (A5 : ∀ w, P (NecExistence R E) w) :
    (∀ w φ, P φ w → ¬ P (fun x v => ¬ φ x v) w) ↔
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v := by
  constructor
  · intro A1h w v _
    by_contra hn
    refine A1h v _ (A3 v) (A2 v _ _ (A3 v) fun u hu y hy hG => ?_)
    rw [R_trivial_from_A1_half hsymm A1h A2 A5 v u hu] at hy hG
    exact (hn ⟨y, hy, hG⟩).elim
  · intro hT3 w φ h h'
    obtain ⟨g, -, hg⟩ := hT3 w w (hrefl w)
    exact hg _ h' (hg _ h)

end QuestionBegging

/-- `A1` is not equivalent to `T3`, given the other axioms: in the model that shows the
    independence of `A1`, `A2` to `A5` and `T3` hold, but not `A1`. -/
theorem A1_not_from_T3 :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    Nonempty W' ∧
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    (∀ w, P' (NecExistence R' E') w) ∧
    (∀ w v, R' w v → ∃ x, E' x v ∧ Godlike P' x v) ∧
    (∃ w φ, ¬(¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w)) :=
  ⟨a1W, a1Ind, a1R, a1E, a1P, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    a1_A2_holds, a1_A3_holds, a1_A4_holds, a1_A5_holds,
    fun _ _ _ => ⟨0, trivial, fun _ hφ => hφ.1⟩,
    a1_A1_fails⟩

/-- Without `A4`, the axiom `A5` is not equivalent to `T3`: in the model that shows the
    independence of `A4` from `A1`, `A2` and `A3`, `T3` holds, but `A5` does not. For `A2`
    and `A3`, `A4` is not needed, see `A2_from_A1_T3` and `A3_from_A1_T3`. -/
theorem A5_not_from_A1_A2_A3_T3 :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    Nonempty W' ∧
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ, ¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w, P' (Godlike P') w) ∧
    (∀ w v, R' w v → ∃ x, E' x v ∧ Godlike P' x v) ∧
    ¬ (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    ¬ (∀ w, P' (NecExistence R' E') w) :=
  have A4_fails : ¬ ∀ w φ, a4P φ w → ∀ v, a4R w v → a4P φ v := fun h => by
    obtain ⟨w, φ, v, hwv, hφ, hn⟩ := a4_A4_fails
    exact hn (h w φ hφ v hwv)
  ⟨a4W, a4Ind, a4R, a4E, a4P, ⟨0⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    a4_A1_holds, a4_A2_holds, a4_A3_holds,
    fun _ _ _ => ⟨(), trivial, fun _ h => h⟩,
    A4_fails,
    fun A5 => A4_fails (A4_from_A1_A2_A5 (E := a4E) (fun _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) a4_A1_holds a4_A2_holds A5)⟩
