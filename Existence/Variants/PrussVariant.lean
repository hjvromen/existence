/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Infrastructure.ModalLogic

/-!
# Pruss's Improved Gödelian Ontological Argument (2009)

This file formalizes Alexander Pruss's improved version of the Gödelian ontological
argument, as presented in:

  Pruss, A. R. (2009). "A Gödelian Ontological Argument Improved".
  *Religious Studies*, 45, 347–353.

## Key Innovations

Pruss's argument improves on previous Gödelian arguments (Gödel 1970, Scott,
Anderson 1990) in several ways:

1. **Weaker axioms**: Uses only F1 (positive → negation not positive), F2 (closure
   under entailment), and N1 (necessary existence is positive). These are strictly
   weaker than the axioms in Anderson's version.

2. **Modified definition of necessary existence (NE)**: NE is defined via individual
   essences (a necessarily unique identifying property) rather than Gödel's original
   definition, making it logically weaker.

3. **Notion of strongly positive properties**: A property A is *strongly positive* if
   necessarily, essentially having A is positive. This allows the argument to proceed
   without assuming that all positive properties are necessarily positive (axiom A4
   in Scott's variant).

4. **Avoids modal collapse**: Unlike Scott's variant, the weaker axiom system does
   not entail that all truths are necessary truths.

5. **Resists parody refutations**: The argument avoids the parodies constructed by
   Oppy (1996, 2000) against earlier versions.

## Main Results

- **Lemma L1**: Positive properties are pairwise compossible.
- **Lemma L2**: Every positive property is possibly exemplified.
- **Lemma L3**: Necessary existence is necessarily necessary existence (NE → □NE).
- **Theorem T1**: For any strongly positive property A, there exists a necessary being
  that essentially has A.
- **Lemma L5**: If A is strongly positive, so is EA (essentially having A).
- **Theorem T2** (with axiom F3): There is a necessary being that essentially has all
  strongly positive properties.
- **Lemma L6** (with axiom F4): The conjunction of finitely many strongly positive
  properties is strongly positive.
- **Theorem T3** (with axiom F4): For any pair of strongly positive properties, there
  is a necessary being essentially having both.

## Comparison with Scott's Variant

Scott's variant (in `ScottVariant.lean`) uses:
- A1: ¬P(φ) ↔ P(¬φ) (biconditional — stronger than Pruss's F1)
- A2 = F2 (same entailment closure)
- A3: P(G) where G = having all positive properties (not used by Pruss)
- A4: P(φ) → □P(φ) (not assumed by Pruss)
- A5: P(NE) with Gödel/Scott's definition of NE (stronger than Pruss's N1)

Pruss avoids A3, A4, and the biconditional in A1, resulting in a strictly weaker
axiom system that still yields strong existence results.
-/

open Modal

/-! ## Definitions -/

/-- **Essential property**: x essentially has property A at world w if in every
    accessible world, x has A. This captures the idea that A is a necessary
    property of x. -/
def EssHas {W ι : Type} (R : W → W → Prop) (A : ι → W → Prop) (x : ι) : W → Prop :=
  fun w => ∀ v, R w v → A x v

/-- **Pruss's Definition D1: Necessary Existence.**
    x has necessary existence (NE) iff there exists a property F such that:
    1. x necessarily has F (□F(x))
    2. F is necessarily exemplified (□∃y. F(y))
    3. F necessarily uniquely identifies x (□∀y. F(y) → y = x)

    This is logically weaker than Gödel's original definition of NE, which
    entailed that every property of a necessarily existing being was essential. -/
def PrussNE {W ι : Type} (R : W → W → Prop) : ι → W → Prop :=
  fun x w => ∃ F : ι → W → Prop,
    (∀ v, R w v → F x v) ∧
    (∀ v, R w v → ∃ y, F y v) ∧
    (∀ v, R w v → ∀ y, F y v → y = x)

/-- **Pruss's Definition D2: Strongly Positive.**
    A property A is strongly positive at w iff necessarily, essentially having A
    is a positive property: □P(EA). -/
def StronglyPositive {W ι : Type} (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) (A : ι → W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → P (EssHas R A) v

/-- **Definition D3: Compossibility.**
    Properties A and B are compossible at w if it is possible for some entity
    to have both: ◇∃x(A(x) ∧ B(x)). -/
def Compossible {W ι : Type} (R : W → W → Prop)
    (A B : ι → W → Prop) : W → Prop :=
  fun w => ∃ v, R w v ∧ ∃ x, A x v ∧ B x v

/-- Conjunction of two properties: (A ∧ₘ B)(x, w) = A(x, w) ∧ B(x, w). -/
def propConj {W ι : Type} (A B : ι → W → Prop) : ι → W → Prop :=
  fun x w => A x w ∧ B x w

/-- The property of having all strongly positive properties. Used in axiom F3. -/
def AllStronglyPositive {W ι : Type} (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ A : ι → W → Prop, StronglyPositive R P A w → A x w

/-! ## Pruss's Axiom System -/

/-- **Pruss's core axioms (F1, F2, N1)** together with S5 modal logic.

    These are strictly weaker than both Scott's and Anderson's axiom systems. -/
structure PrussAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom F1**: If A is positive, then ¬A is not positive.
      (This is one direction of Scott's A1; the converse is not assumed.) -/
  F1 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ¬ P (fun x v => ¬ φ x v) w
  /-- **Axiom F2**: Positive properties are closed under necessary entailment.
      If P(φ) and □∀x(φ(x) → ψ(x)), then P(ψ). -/
  F2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w
  /-- **Axiom N1**: Necessary existence is positive. -/
  N1 : ∀ w : W, P (PrussNE R) w

/-! ## Core Lemmas -/

/-
**Lemma L1** (Pruss): If A and B are both positive, then they are compossible.

    *Proof*: Suppose for contradiction that A and B are not compossible. Then
    □∀x(A(x) → ¬B(x)), i.e., A necessarily entails ¬B. By F2, P(¬B).
    But P(B) → ¬P(¬B) by F1. Contradiction.
-/
theorem Pruss_L1 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ w : W, ∀ A B : ι → W → Prop,
    P A w → P B w → Compossible R A B w := by
  intro w A B hA hB;
  by_contra h_not_compossible;
  -- Since A and B are not compossible, we have □∀x(A(x) → ¬B(x)).
  have h_entailment : ∀ v, R w v → ∀ x, A x v → ¬B x v := by
    unfold Compossible at h_not_compossible; aesop;
  -- By F2, P(¬B).
  have h_negB : P (fun x v => ¬B x v) w := by
    exact PA.F2 _ _ _ hA h_entailment;
  exact PA.F1 w B hB h_negB

/-
**Lemma L2** (Pruss): Any positive property is possibly exemplified.
    This is an immediate consequence of L1 applied with A = B.
-/
theorem Pruss_L2 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ w : W, ∀ A : ι → W → Prop,
    P A w → ∃ v, R w v ∧ ∃ x, A x v := by
  intro w A hPA
  obtain ⟨v, hv, x, hx⟩ := Pruss_L1 PA w A A hPA hPA
  exact ⟨v, hv, x, hx.1⟩

/-
**Lemma L3** (Pruss): Necessary existence is necessarily necessary existence.
    If x has NE at w, then x has NE at every accessible world.

    *Proof*: The witnessing property F and the three □-conditions transfer to
    any accessible world by transitivity of the accessibility relation (S4).
-/
theorem Pruss_L3 {W ι : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (x : ι) (w : W), PrussNE R x w → ∀ v, R w v → PrussNE R x v := by
  intro x w h;
  obtain ⟨ F, hF₁, hF₂, hF₃ ⟩ := h;
  intro v hv;
  use fun y u => R v u → F y u;
  refine ⟨fun u hu _ => hF₁ u (R_trans _ _ _ hv hu),
          fun u hu => ?_, fun u hu y hy => hF₃ u (R_trans _ _ _ hv hu) y (hy hu)⟩
  exact let ⟨y, hy⟩ := hF₂ u (R_trans _ _ _ hv hu); ⟨y, fun _ => hy⟩

/-
In S5, essential properties are invariant across accessible worlds:
    if R w v, then EssHas R A x v ↔ EssHas R A x w.
-/
theorem EssHas_invariant_S5 {W ι : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (A : ι → W → Prop) (x : ι) (w v : W),
    R w v → (EssHas R A x w ↔ EssHas R A x v) := by
  -- By definition of EssHas, we have thatEssHas R A x w ↔ ∀ u, R w u → A x u.
  intros A x w v hR
  apply Iff.intro;
  · exact fun h u hu => h u ( R_trans _ _ _ hR hu );
  · exact fun h u hu => h u ( R_trans _ _ _ ( R_symm _ _ hR ) hu )

/-! ## Theorem T1 -/

/-
**Theorem T1** (Pruss): Given axioms F1, F2, and N1, if A is any strongly
    positive property, then there exists a being that exists necessarily and
    essentially has A.

    *Proof sketch* (simplified for S5):
    1. Since A is strongly positive, P(EA) holds at w (by reflexivity).
    2. P(NE) holds at w (by N1).
    3. By L1, NE and EA are compossible: ◇∃x(NE(x) ∧ EA(x)).
    4. Pick a world v₀ accessible from w with witness x₀ having NE and EA.
    5. NE(x₀, v₀) → NE(x₀, w) by L3 and symmetry of R.
    6. EA(x₀, v₀) ↔ EA(x₀, w) by S5 invariance of essential properties.
    7. Therefore ∃x₀, NE(x₀, w) ∧ EA(x₀, w).
-/
theorem Pruss_T1 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w →
    ∃ x, PrussNE R x w ∧ EssHas R A x w := by
  -- Since A is strongly positive at w, P(EssHas R A) holds at w (by stronglyPositive_is_positive PA).
  intro A w hA
  have hEA : P (EssHas R A) w := by
    cases PA ; aesop;
  obtain ⟨ v₀, hv₀ ⟩ := Pruss_L1 PA w ( PrussNE R ) ( EssHas R A ) ( PA.N1 w ) hEA;
  obtain ⟨ x, hx₁, hx₂ ⟩ := hv₀.2;
  refine' ⟨ x, _, _ ⟩;
  · exact Pruss_L3 PA.R_trans x v₀ hx₁ w ( PA.R_symm _ _ hv₀.1 );
  · have := PA.R_symm w v₀ hv₀.1;
    exact fun v hv => hx₂ v ( PA.R_trans _ _ _ this hv )

/-! ## Additional Lemmas -/

/-
A strongly positive property is positive (follows from F1 and the definition).
-/
theorem stronglyPositive_is_positive {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w → P (EssHas R A) w := by
  exact fun A w hA => hA w ( PA.R_refl w ) |> fun h => by simpa [ EssHas ] using h;

/-
**Lemma L5** (Pruss): If A is strongly positive, so is EA (essentially having A).

    *Proof*: EA entails EEA by transitivity (S4). If A is strongly positive, then
    □P(EA), and by F2 (applied necessarily), □P(EEA). Hence EA is strongly positive.
-/
theorem Pruss_L5 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w → StronglyPositive R P (EssHas R A) w := by
  intro A w hA v hv
  have hEA : P (EssHas R A) v := by
    exact hA v hv
  have hEEA : P (EssHas R (EssHas R A)) v := by
    apply PA.F2 v (EssHas R A) (EssHas R (EssHas R A)) hEA;
    intros v hv y hy
    unfold EssHas at *;
    exact fun u hu v hv => hy v ( PA.R_trans _ _ _ hu hv )
  exact (by
  exact hEEA)

/-
EssHas R A entails EssHas R (EssHas R A) given transitivity (S4 property).
    That is, □A(x) → □□A(x).
-/
theorem EssHas_entails_EssEssHas {W ι : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (A : ι → W → Prop) (x : ι) (w : W),
    EssHas R A x w → EssHas R (EssHas R A) x w := by
  unfold EssHas;
  intro A x w hx v hv u hu
  exact hx u (R_trans _ _ _ hv hu)

/-! ## Extended Axiom Systems and Theorems -/

/-- **Extended axioms with F3**: The property of having all strongly positive
    properties is itself positive. This enables proving T2. -/
structure PrussAxiomsF3 (W : Type) (ι : Type) (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop extends PrussAxioms W ι R P where
  /-- **Axiom F3**: The property of having all strongly positive properties is positive. -/
  F3 : ∀ w : W, P (AllStronglyPositive R P) w

/-
**Theorem T2** (Pruss, with F3): There is a necessary being that essentially
    has all strongly positive properties.

    *Proof*: Let Q be the property of having EA for every strongly positive A.
    The property in F3 (having all strongly positive properties) entails Q by L5.
    By F2, P(Q). By T1, there exists a necessary being essentially having Q,
    and T2 follows.
-/
theorem Pruss_T2 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxiomsF3 W ι R P) :
    ∀ w : W,
    ∃ x, PrussNE R x w ∧
    ∀ A : ι → W → Prop, StronglyPositive R P A w → EssHas R A x w := by
  intro w;
  -- Let Q be the property of having EA for all strongly positive A.
  set Q : ι → W → Prop := fun x w => ∀ A : ι → W → Prop, StronglyPositive R P A w → EssHas R A x w;
  -- Q is strongly positive.
  have hQ_strongly_positive : StronglyPositive R P Q w := by
    intro v hv;
    have hQ_pos : P Q v := by
      have hQ_pos : P (AllStronglyPositive R P) v := by
        exact PA.F3 v;
      convert PA.F2 v ( AllStronglyPositive R P ) Q hQ_pos _ using 1;
      intro u hu y hy A hA;
      have hA_strongly_positive : StronglyPositive R P (EssHas R A) u := by
        apply Pruss_L5;
        · exact PA.toPrussAxioms;
        · assumption;
      exact hy _ hA_strongly_positive;
    -- Since Q entails EssHas R Q, we can apply F2 to conclude P (EssHas R Q) v.
    have hQ_entails_EssHas : ∀ x : ι, ∀ w : W, Q x w → EssHas R Q x w := by
      intros x w hx
      intro v hv
      simp [Q] at hx ⊢;
      intros A hA
      have hA_w : StronglyPositive R P A w := by
        intro u hu;
        apply hA;
        exact PA.R_trans _ _ _ ( PA.R_symm _ _ hv ) hu;
      exact fun u hu => hx A hA_w u ( PA.R_trans _ _ _ hv hu );
    apply PA.F2;
    exact hQ_pos;
    exact fun w hw x hx => hQ_entails_EssHas x w hx;
  -- By theorem T1, there exists a necessary being that essentially has Q.
  obtain ⟨x, hx⟩ : ∃ x, PrussNE R x w ∧ EssHas R Q x w := by
    apply Pruss_T1 PA.toPrussAxioms Q w hQ_strongly_positive;
  exact ⟨ x, hx.1, hx.2 w ( PA.R_refl w ) ⟩

/-- **Extended axioms with F4**: If A and B are strongly positive and compossible,
    their conjunction is positive. This is weaker than F3. -/
structure PrussAxiomsF4 (W : Type) (ι : Type) (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop extends PrussAxioms W ι R P where
  /-- **Axiom F4**: If A and B are strongly positive and compossible, then
      their conjunction is positive. -/
  F4 : ∀ w : W, ∀ A B : ι → W → Prop,
    StronglyPositive R P A w → StronglyPositive R P B w →
    Compossible R A B w →
    P (propConj A B) w

/-
**Lemma L6** (Pruss, with F4): The conjunction of two strongly positive
    properties is strongly positive.

    *Proof*: If A and B are strongly positive, then EA and EB are strongly positive
    by L5. EA and EB are compossible by L1 (since they are positive). By F4,
    EA ∧ EB is positive, and since this holds necessarily, □P(EA ∧ EB).
    Since EA ∧ EB entails E(A ∧ B), by F2 we get □P(E(A ∧ B)), making
    A ∧ B strongly positive.
-/
theorem Pruss_L6 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxiomsF4 W ι R P) :
    ∀ (A B : ι → W → Prop) (w : W),
    StronglyPositive R P A w → StronglyPositive R P B w →
    StronglyPositive R P (propConj A B) w := by
  intro A B w hA hB v hv
  -- By F4, since EssHas R A and EssHas R B are strongly positive and compossible, their conjunction is positive.
  have h_conj_pos : P (propConj (EssHas R A) (EssHas R B)) v := by
    apply PA.F4;
    · apply Pruss_L5;
      · exact PA.toPrussAxioms;
      · exact fun u hu => hA u ( PA.R_trans _ _ _ hv hu );
    · apply Pruss_L5;
      · exact PA.toPrussAxioms;
      · exact fun u hu => hB u ( PA.R_trans _ _ _ hv hu );
    · have h_compossible : P (EssHas R A) v ∧ P (EssHas R B) v := by
        exact ⟨ hA v hv, hB v hv ⟩;
      exact Pruss_L1 PA.toPrussAxioms v _ _ h_compossible.1 h_compossible.2;
  apply PA.F2 v (propConj (EssHas R A) (EssHas R B)) (EssHas R (propConj A B)) h_conj_pos;
  unfold propConj EssHas; aesop;

/-
**Theorem T3** (Pruss, with F4): For any pair of strongly positive properties,
    there is a necessary being that essentially has both.

    *Proof*: By L6, the conjunction of A and B is strongly positive.
    By T1, there exists a necessary being essentially having A ∧ B,
    which means essentially having both A and B.
-/
theorem Pruss_T3 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxiomsF4 W ι R P) :
    ∀ (A B : ι → W → Prop) (w : W),
    StronglyPositive R P A w → StronglyPositive R P B w →
    ∃ x, PrussNE R x w ∧ EssHas R A x w ∧ EssHas R B x w := by
  -- Let's unfold the definition of PrussAxiomsF4 to use the base axioms.
  have h_base : PrussAxioms W ι R P := by
    exact PA.toPrussAxioms;
  intro A B w hA hB;
  obtain ⟨x, hx⟩ := Pruss_T1 h_base (propConj A B) w (Pruss_L6 PA A B w hA hB);
  exact ⟨ x, hx.1, fun v hv => hx.2 v hv |>.1, fun v hv => hx.2 v hv |>.2 ⟩

/-! ## Consistency

We construct a model satisfying Pruss's axioms to demonstrate consistency. -/

/-
Pruss's core axioms (F1, F2, N1) are satisfiable.

    *Model*: One world, one individual, R is total, P is trivially satisfied.
-/
theorem PrussAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PrussAxioms W ι R P := by
  refine ⟨Unit, Unit, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · intro w _ h h'
    exact h' h
  · intro w _ _ h hent
    exact hent w trivial () h
  · intro w
    show PrussNE (fun _ _ => True) () w
    exact ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ => ⟨(), trivial⟩,
      fun _ _ y _ => Subsingleton.elim y ()⟩

/-! ## No Modal Collapse

Unlike Scott's variant, Pruss's axioms do not entail modal collapse.
We demonstrate this by exhibiting a model where the axioms hold but
modal collapse fails. -/

/-
Pruss's axioms do not entail modal collapse: there exists a model satisfying
    F1, F2, N1 where some proposition is true at one world but not at another.
-/
theorem Pruss_no_modal_collapse :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    PrussAxioms W ι R P ∧
    ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v := by
  fconstructor;
  exact ULift ( Fin 2 );
  refine' ⟨ ULift ( Fin 1 ), _, _, _, _ ⟩;
  exact fun _ _ => True;
  exact fun φ w => φ ⟨ 0 ⟩ ⟨ 0 ⟩;
  · constructor <;> norm_num;
    · tauto;
    · exact ⟨ fun _ _ => True, by aesop ⟩;
  · exists fun w => w = ⟨ 0 ⟩, ⟨ 0 ⟩, ⟨ 1 ⟩
