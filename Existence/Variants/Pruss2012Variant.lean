/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.PrussVariant

/-!
# Pruss's "A Gödelian Ontological Argument Improved Even More" (2012)

This file formalizes the key new results from:

  Pruss, A. R. (2012). "A Gödelian Ontological Argument Improved Even More".
  In *Ontological Proofs Today*, edited by Mirosław Szatkowski, Ontos Verlag.

## Key Innovations over Pruss (2009)

Pruss (2012) strengthens the 2009 results by introducing:

1. **Uniqualizing properties**: A property A is *uniqualizing* if it is impossible
   for two distinct entities to both have A (Definition 2.1).
2. **Axiom N3**: There exists at least one uniqualizing strongly positive property.
3. **Theorem 2.1**: Given F1, F2, N1, and N3, there is a necessary being that
   essentially has *every* strongly positive property — not just individual ones
   (as in Theorem 1.1/T1 from 2009) or pairs (as in T3 from 2009).

This is strictly stronger than the 2009 results and avoids the controversial
axiom F3 used for Theorem T2 in the 2009 paper.

## Negative Properties (Section 3)

The paper also presents an equivalent reformulation using *negative* (limiting)
properties instead of positive ones, with axioms F1* and F2*. We formalize this
alternative presentation and prove equivalence with the positive formulation.

## Main Results

- **Theorem `Pruss2012_main`**: Given F1, F2, N1, N3, there is a necessary being
  that essentially has every strongly positive property.
- **Consistency**: The extended axiom system (F1, F2, N1, N3) is satisfiable.
- **No modal collapse**: The extended system does not entail modal collapse.
- **Negative properties equivalence**: F1* + F2* induces F1 + F2 for the derived
  positive property predicate.

## References

- Pruss, A. R. (2009). "A Gödelian Ontological Argument Improved".
  *Religious Studies*, 45, 347–353.
- Pruss, A. R. (2012). "A Gödelian Ontological Argument Improved Even More".
  In *Ontological Proofs Today*, ed. M. Szatkowski, Ontos Verlag, 203–211.
-/

open Modal

/-! ## Definitions -/

/-- **Definition: Uniqualizing property.**
    A property A is uniqualizing if it is impossible for two distinct entities
    to both have A. That is, □∀x∀y(A(x) ∧ A(y) → x = y). -/
def Uniqualizing {W ι : Type} (R : W → W → Prop) (A : ι → W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → ∀ x y : ι, A x v → A y v → x = y

/-! ## Extended Axiom System with N3 -/

/-- **Pruss's axioms with N3**: The core axioms F1, F2, N1 from Pruss (2009),
    plus N3 asserting the existence of a uniqualizing strongly positive property. -/
structure PrussAxiomsN3 (W : Type) (ι : Type) (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop extends PrussAxioms W ι R P where
  /-- **Axiom N3**: There exists at least one uniqualizing strongly positive property. -/
  N3 : ∀ w : W, ∃ U : ι → W → Prop, StronglyPositive R P U w ∧ Uniqualizing R U w

/-! ## Main Theorem -/

/-
**Auxiliary**: In S5, if x necessarily exists (PrussNE) and essentially has a
    uniqualizing property U, then x is the unique entity having U at any accessible world.
-/
theorem unique_with_U {W ι : Type} {R : W → W → Prop}
    (U : ι → W → Prop) (x : ι) (w : W)
    (hEU : EssHas R U x w) (hUniq : Uniqualizing R U w) :
    ∀ v, R w v → ∀ y, U y v → y = x :=
  fun v hv y hy => hUniq v hv y x hy (hEU v hv)

/-
**Theorem 2.1** (Pruss, 2012): Given F1, F2, N1, and N3, there is a necessary
    being that essentially has every strongly positive property.

    *Proof sketch*:
    1. By N3, let U be a uniqualizing strongly positive property.
    2. By Theorem T1 (Pruss 2009), there is a necessarily existing being (call it
       "Umberto") that essentially has U.
    3. Let A be any strongly positive property. Then EA (essentially having A)
       is positive (by the definition of strongly positive and reflexivity).
    4. By Lemma L1 (compossibility), EA is compossible with U: at some world v,
       some being y has both EA and U.
    5. Umberto necessarily exists, so Umberto exists at v and essentially has U
       (by S5 invariance). Since U is uniqualizing, y = Umberto.
    6. Therefore Umberto has EA at v, i.e., Umberto necessarily has A from v.
    7. By S5 (symmetry + transitivity), Umberto necessarily has A from w.
    8. Since A was arbitrary, Umberto essentially has every strongly positive property.
-/
theorem Pruss2012_main {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxiomsN3 W ι R P) :
    ∀ w : W,
    ∃ x, PrussNE R x w ∧
    ∀ A : ι → W → Prop, StronglyPositive R P A w → EssHas R A x w := by
  intro w
  obtain ⟨U, hU_strong, hU_uniq⟩ := PA.N3 w
  obtain ⟨x, hx_ne, hx_U⟩ := Pruss_T1 PA.toPrussAxioms U w hU_strong;
  use x;
  -- By Lemma L1, EssHas R A and U are compossible: there exists v with R w v and y with (EssHas R A y v) and (U y v).
  have h_compossible : ∀ A : ι → W → Prop, StronglyPositive R P A w → ∃ v, R w v ∧ ∃ y, EssHas R A y v ∧ U y v := by
    intro A hA_strong
    have h_compossible : Compossible R (EssHas R A) U w := by
      have hA_pos : P (EssHas R A) w := by
        exact PA.R_refl w |> fun h => hA_strong w h;
      apply Pruss_L1 PA.toPrussAxioms w (EssHas R A) U hA_pos (by
      have := PA.F2 w ( EssHas R U ) U; simp_all +decide [ EssHas ] ;
      exact this ( hU_strong w ( PA.R_refl w ) ) fun v hv y hy => hy v ( PA.R_refl v ));
    exact h_compossible;
  refine' ⟨ hx_ne, fun A hA => _ ⟩
  obtain ⟨ v, hv₁, y, hy₁, hy₂ ⟩ := h_compossible A hA
  have hy_eq_x : y = x := by
    exact unique_with_U U x w hx_U hU_uniq v hv₁ y hy₂
  rw [hy_eq_x] at hy₁
  exact (by
  exact EssHas_invariant_S5 PA.R_symm PA.R_trans A x w v hv₁ |>.2 hy₁)

/-! ## Consistency

We verify that the extended axiom system (F1, F2, N1, N3) is satisfiable. -/

/-- **A model with one individual.** All worlds are accessible from one another, and
    a property is positive at every world if and only if the individual has it at
    the world `a`. The model satisfies F1, F2, N1 and N3; for N3 the uniqualizing
    property is the one that every individual has. -/
theorem prussN3_model (W : Type) (a : W) :
    PrussAxiomsN3 W Unit (fun _ _ => True) (fun φ _ => φ () a) where
  R_refl _ := trivial
  R_symm _ _ _ := trivial
  R_trans _ _ _ _ _ := trivial
  F1 _ _ h h' := h' h
  F2 _ _ _ h hent := hent a trivial () h
  N1 _ := ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ => ⟨(), trivial⟩, fun _ _ _ _ => rfl⟩
  N3 _ := ⟨fun _ _ => True, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => rfl⟩

/-- Pruss's axioms with N3 are satisfiable, in a model with one world and one
    individual. -/
theorem PrussAxiomsN3_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PrussAxiomsN3 W ι R P :=
  ⟨Unit, Unit, _, _, ⟨()⟩, ⟨()⟩, prussN3_model Unit ()⟩

/-- **No modal collapse**: Pruss's axioms with N3 do not entail modal collapse. In a
    model with two worlds and one individual, some proposition is true at one world
    and false at an accessible world. -/
theorem PrussN3_no_modal_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    PrussAxiomsN3 W ι R P ∧ ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v :=
  ⟨Bool, Unit, _, _, prussN3_model Bool true, fun w => w = true, true, false,
    trivial, rfl, Bool.noConfusion⟩

/-! ## Negative Properties (Section 3 of Pruss 2012)

An alternative formulation using *negative* (limiting) properties. A negative
property is one that limits a being in some way. This is arguably a more natural
primitive than positivity. -/

/-- **Axioms F1* and F2* for negative properties.**
    N is a predicate on properties, where N(A) means "A is a negative/limiting
    property." A positive property is then defined as one whose negation is negative. -/
structure NegativeAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (N : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom F1***: If A is negative, then ¬A is not negative. -/
  F1star : ∀ w : W, ∀ φ : ι → W → Prop, N φ w → ¬ N (fun x v => ¬ φ x v) w
  /-- **Axiom F2***: If B is negative and A entails B, then A is negative. -/
  F2star : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    N ψ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → N φ w

/-- The positive properties derived from a negative property predicate:
    A is positive iff ¬A is negative. -/
def PositiveFromNegative {W ι : Type}
    (N : (ι → W → Prop) → W → Prop) : (ι → W → Prop) → W → Prop :=
  fun A w => N (fun x v => ¬ A x v) w

/-
**Equivalence**: F1* + F2* for N induces F1 + F2 for the derived positive
    property predicate P(A) := N(¬A).
-/
theorem negative_to_positive_axioms {W ι : Type} {R : W → W → Prop}
    {N : (ι → W → Prop) → W → Prop} (NA : NegativeAxioms W ι R N) :
    let P := PositiveFromNegative N
    (∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w) ∧
    (∀ w : W, ∀ φ ψ : ι → W → Prop,
      P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w) := by
  constructor;
  · exact fun w φ hφ => NA.F1star w _ hφ;
  · intro w φ ψ hφ hψ;
    apply NA.F2star w (fun x v => ¬ ψ x v) (fun x v => ¬ φ x v) hφ;
    exact fun v hv y hy => fun h => hy <| hψ v hv y h

/-- **Strongly negative property**: A property A is strongly negative if
    PA (possibly having A) is negative. This is the dual of strongly positive. -/
def StronglyNegative {W ι : Type} (R : W → W → Prop)
    (N : (ι → W → Prop) → W → Prop) (A : ι → W → Prop) : W → Prop :=
  fun w => N (fun x v => ∃ u, R v u ∧ A x u) w

/-- **Nearly universal property**: A property A is nearly universal if it must
    be had by all except at most one being. This is the dual of uniqualizing. -/
def NearlyUniversal {W ι : Type} (R : W → W → Prop) (A : ι → W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → ∀ x y : ι, ¬ A x v → ¬ A y v → x = y
