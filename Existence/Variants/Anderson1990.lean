/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.AndersonVariant

/-!
# Anderson's emendation (1990), with his own definitions

This file formalizes the emendation of

  Anderson, C. A. (1990). "Some emendations of Gödel's ontological proof."
  *Faith and Philosophy* 7(3), 291–303,

with Anderson's own definitions (see also Hazen 1998, pp. 371–372, and the
mechanisation of Benzmüller and Fuenmayor 2020):

* `G*(x)`: x has essentially all and only the positive properties,
  `∀φ. P(φ) ↔ □φ(x)` (`AndersonGStar`);
* `φ Ess* x`: x has essentially exactly the properties that φ necessarily entails,
  `∀ψ. □ψ(x) ↔ □∀y(φ(y) → ψ(y))` (`AndersonEssStar`);
* `NE*(x)`: every essence of x is necessarily exemplified by an existing
  individual (`AndersonNEStar`).

The axioms are Anderson's weakened A1 (`P(φ) → ¬P(¬φ)`), closure under necessary
entailment (A2), the positivity of `G*` (A3), the necessity of positivity (A4) and
the positivity of `NE*` (A5).

The individual quantifiers follow Anderson (p. 301, n. 14): the quantifier in
`NE*` and the one in the conclusion range over the individuals that exist at the
world in question, and all others, in particular the one in A2, range over all
possible individuals.

## Main results

- `anderson1990_T1`, `anderson1990_T2`, `anderson1990_T3`: positive properties are
  possibly exemplified (by a possible individual); `G*` is an essence of every `G*`-individual; at every
  world a `G*`-individual exists.
- `anderson1990_gstar_forward`, `anderson1990_unique`: being `G*` is necessary,
  and at most one individual is `G*`.
- `anderson1990_necessary_being`: the `G*`-individual exists at every accessible
  world, so there is a necessary being *de re*.
- `anderson1990_no_modal_collapse`: a two-world model of the axioms in which
  modal collapse fails.
- `anderson1990_consistent`: the axioms hold on a nonempty frame.

The one-sided reading in `AndersonVariant.lean`, which keeps only the "all" half
of `G*`, needs Scott's full A1 for T2 and then collapses. Anderson's own system does
not.
-/

/-! ## Definitions -/

/-- **G\***: x has essentially all and only the positive properties. -/
def AndersonGStar {W ι : Type} (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop) :
    ι → W → Prop :=
  fun x w => ∀ φ : ι → W → Prop, P φ w ↔ ∀ v, R w v → φ x v

/-- **Ess\***: x has essentially exactly the properties that φ necessarily entails. -/
def AndersonEssStar {W ι : Type} (R : W → W → Prop) (φ : ι → W → Prop) (x : ι) :
    W → Prop :=
  fun w => ∀ ψ : ι → W → Prop,
    (∀ v, R w v → ψ x v) ↔ (∀ v, R w v → ∀ y, φ y v → ψ y v)

/-- **NE\***: every essence of x is necessarily exemplified by an existing individual. -/
def AndersonNEStar {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ : ι → W → Prop, AndersonEssStar R φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v

/-! ## Axioms -/

/-- **Anderson's axiom system (1990).** -/
structure Anderson1990Axioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **A1** (weakened): a property is positive only if its negation is not. -/
  A1 : ∀ (w : W) (φ : ι → W → Prop), P φ w → ¬ P (fun x v => ¬ φ x v) w
  /-- **A2**: positivity is closed under necessary entailment. The individual
      quantifier is possibilist, as Anderson directs (p. 301, n. 14). -/
  A2 : ∀ (w : W) (φ ψ : ι → W → Prop),
    P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w
  /-- **A3**: being `G*` is positive. -/
  A3 : ∀ w : W, P (AndersonGStar R P) w
  /-- **A4**: positive properties are necessarily positive. -/
  A4 : ∀ (w : W) (φ : ι → W → Prop), P φ w → ∀ v, R w v → P φ v
  /-- **A5**: `NE*` is positive. -/
  A5 : ∀ w : W, P (AndersonNEStar R E) w

/-! ## Theorems -/

section Theorems

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop}

/-- **T1**: positive properties are possibly exemplified. The quantifier is
    possibilist, as in A2; existence comes only with `NE*`, in T3. -/
theorem anderson1990_T1 (AA : Anderson1990Axioms W ι R E P) (w : W)
    (φ : ι → W → Prop) (hP : P φ w) : ∃ v, R w v ∧ ∃ x, φ x v := by
  by_contra h
  apply AA.A1 w φ hP
  refine AA.A2 w φ _ hP ?_
  intro v hv y hφ _
  exact h ⟨v, hv, y, hφ⟩

/-- Being `G*` is necessary. -/
theorem anderson1990_gstar_forward (AA : Anderson1990Axioms W ι R E P) {x : ι}
    {w v : W} (hwv : R w v) (h : AndersonGStar R P x w) : AndersonGStar R P x v := by
  intro φ
  constructor
  · intro hPv u hvu
    exact (h φ).mp (AA.A4 v φ hPv w (AA.R_symm w v hwv)) u (AA.R_trans w v u hwv hvu)
  · intro hbox
    refine AA.A4 w φ ?_ v hwv
    apply (h φ).mpr
    intro u hwu
    exact hbox u (AA.R_trans v w u (AA.R_symm w v hwv) hwu)

/-- At most one individual is `G*`. -/
theorem anderson1990_unique (AA : Anderson1990Axioms W ι R E P) {x y : ι} {w : W}
    (hx : AndersonGStar R P x w) (hy : AndersonGStar R P y w) : x = y := by
  have hP : P (fun z _ => z = x) w := (hx (fun z _ => z = x)).mpr (fun _ _ => rfl)
  exact ((hy (fun z _ => z = x)).mp hP w (AA.R_refl w)).symm

/-- **T2**: `G*` is an essence of every `G*`-individual. -/
theorem anderson1990_T2 (AA : Anderson1990Axioms W ι R E P) {x : ι} {w : W}
    (hx : AndersonGStar R P x w) : AndersonEssStar R (AndersonGStar R P) x w := by
  intro ψ
  constructor
  · intro hbox v hwv y hy
    have hPw : P ψ w := (hx ψ).mpr hbox
    exact (hy ψ).mp (AA.A4 w ψ hPw v hwv) v (AA.R_refl v)
  · intro hall v hwv
    exact hall v hwv x (anderson1990_gstar_forward AA hwv hx)

/-- **T3**: at every world, a `G*`-individual exists. -/
theorem anderson1990_T3 (AA : Anderson1990Axioms W ι R E P) (w : W) :
    ∃ x, E x w ∧ AndersonGStar R P x w := by
  obtain ⟨v, hwv, x, hx⟩ := anderson1990_T1 AA w _ (AA.A3 w)
  have hNE : AndersonNEStar R E x v :=
    (hx (AndersonNEStar R E)).mp (AA.A5 v) v (AA.R_refl v)
  exact hNE _ (anderson1990_T2 AA hx) w (AA.R_symm w v hwv)

/-- **A necessary being de re**: the `G*`-individual at a world exists at every
    accessible world. -/
theorem anderson1990_necessary_being (AA : Anderson1990Axioms W ι R E P) (w : W) :
    ∃ x, ∀ u, R w u → E x u ∧ AndersonGStar R P x u := by
  obtain ⟨x, _, hx⟩ := anderson1990_T3 AA w
  refine ⟨x, fun u hwu => ?_⟩
  obtain ⟨y, hyE, hy⟩ := anderson1990_T3 AA u
  have hxu := anderson1990_gstar_forward AA hwu hx
  have hxy : x = y := anderson1990_unique AA hxu hy
  subst hxy
  exact ⟨hyE, hxu⟩

end Theorems

/-! ## A model without modal collapse -/

/-- Positivity in the two-world model: holding of the one individual at every world. -/
def anPerf : (Unit → Bool → Prop) → Bool → Prop := fun φ _ => ∀ v, φ () v

/-- Anderson's axioms hold in a model with two worlds and one individual. -/
theorem anderson1990_model :
    Anderson1990Axioms Bool Unit (fun _ _ => True) (fun _ _ => True) anPerf where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ h h' => h' true (h true)
  A2 := fun _ _ _ h hent v => hent v trivial () (h v)
  A3 := fun _ _ _ => ⟨fun h u _ => h u, fun h u => h u trivial⟩
  A4 := fun _ _ h _ _ => h
  A5 := fun _ _ φ hess u _ => ⟨(), trivial, (hess φ).mpr (fun _ _ _ h => h) u trivial⟩

/-- **No modal collapse**: in the two-world model, a proposition true at one world
    fails at an accessible world. -/
theorem anderson1990_no_modal_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
      Anderson1990Axioms W ι R E P ∧ ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v :=
  ⟨Bool, Unit, fun _ _ => True, fun _ _ => True, anPerf, anderson1990_model,
    fun w => w = true, true, false, trivial, rfl,
    fun h => absurd (h : false = true) (by decide)⟩

/-- **Consistency** on a nonempty frame. -/
theorem anderson1990_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
      Nonempty W ∧ Nonempty ι ∧ Anderson1990Axioms W ι R E P :=
  ⟨Bool, Unit, fun _ _ => True, fun _ _ => True, anPerf, ⟨true⟩, ⟨()⟩, anderson1990_model⟩
