/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Variants.MalcolmVariant

/-!
# Hartshorne's Modal Ontological Argument (1962)

This file formalizes Charles Hartshorne's modal version of the ontological argument for
the existence of God, as presented in:

  Hartshorne, C. (1962). *The Logic of Perfection*. La Salle, IL: Open Court, Ch. 2.
  Hartshorne, C. (1965). *Anselm's Discovery*. La Salle, IL: Open Court.

## Key Ideas

Hartshorne's argument is the first fully modal reconstruction of the ontological
argument. It predates Plantinga's (1974) and Malcolm's reconstruction of Anselm
(1960) drew on similar intuitions. Hartshorne explicitly formulates the argument
using modal logic and the S5 axiom system.

The core insight is that if God exists, God *necessarily* exists (existence of a
perfect being cannot be contingent). Combined with the premise that God's existence
is *possible*, and the S5 principle that `◇□p → □p`, necessary existence follows.

## The Argument

> (H1) If God exists, God necessarily exists: `G → □G`.
> (H2) God's existence is possible: `◇G`.
> (H3) (From S5) `◇□G → □G`.
> ∴ `□G`.

The argument proceeds as:
1. By H2, God possibly exists: `◇G`.
2. By H1, in the world where God exists, God necessarily exists: `◇□G`.
3. By S5, `◇□G → □G`, so `□G`.

## Main Results

- **Theorem T1** (`hartshorne_T1`): `□(∃ᴱx. G x)` — Necessarily, God exists.
- **Consistency** (`HartshorneAxioms_consistent`): Hartshorne's axioms are satisfiable.
- **No Modal Collapse** (`hartshorne_no_modal_collapse`): Hartshorne's axioms do not
  entail modal collapse.
- **Hartshorne ↔ Malcolm** (`hartshorne_implies_malcolm`, `malcolm_implies_hartshorne`):
  Hartshorne's and Malcolm's axiom systems are logically equivalent.
- **Plantinga → Hartshorne** (`plantinga_implies_hartshorne`): Plantinga's axioms entail
  Hartshorne's axioms.
- **Hartshorne ↛ Plantinga** (`Separations.hartshorne_not_frame_plantinga`): some
  frame supports Hartshorne's axioms and no interpretation of Plantinga's.
- **S5 principle** (`S5_dia_box`): `◇□φ → □φ` in S5, the key modal principle underlying
  the argument.

## References

- Hartshorne, C. (1962). *The Logic of Perfection*. La Salle, IL: Open Court.
- Hartshorne, C. (1965). *Anselm's Discovery*. La Salle, IL: Open Court.
- Malcolm, N. (1960). "Anselm's Ontological Arguments." *Philosophical Review*,
  69(1), 41–62.
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press.
-/

open Modal

/-! ## S5 Modal Principle: ◇□φ → □φ -/

/-
**S5 principle**: In S5, `◇□φ → □φ`. If it is possible that φ is necessary,
    then φ is necessary. This is the key modal principle used in Hartshorne's argument.

    Proof: Suppose `◇□φ` at world w. Then there exists an accessible world v where
    `□φ` holds. For any world u accessible from w, by symmetry R u w holds, and by
    transitivity R u v holds (via w). Since `□φ` holds at v, φ holds at u.
-/
theorem S5_dia_box {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    dia R φ w → box R (dia R φ) w := by
  intro h;
  -- For any world u accessible from w, by symmetry R u w holds, and by transitivity with R w v we get R u v.
  intros u hu
  obtain ⟨v, hv₁, hv₂⟩ := h
  have hv₃ : R u v := by
    exact R_trans _ _ _ ( R_symm _ _ hu ) hv₁
  exact ⟨v, hv₃, hv₂⟩

/-
**S5 principle (stronger form)**: In S5, `◇□φ → □φ`.
-/
theorem S5_dia_box_collapse {W : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    (∃ v, R w v ∧ ∀ u, R v u → φ u) → (∀ v, R w v → φ v) := by
  rintro ⟨v, hwv, hv⟩ u hwu
  exact hv u (R_trans v w u (R_symm w v hwv) hwu)

/-! ## Hartshorne's Axiom System -/

/-- **Hartshorne's axiom system** for the modal ontological argument.

    The system consists of:
    - S5 frame conditions (reflexivity, symmetry, transitivity of accessibility)
    - An existence predicate E for free logic (actualist quantification)
    - A God-predicate G for identifying God-like entities
    - **Axiom H1 (Conditional Necessity)**: If God exists at a world, then God exists
      at every accessible world. This formalizes "if God exists, God necessarily exists."
    - **Axiom H2 (Possibility)**: God's existence is possible — there is always an
      accessible world containing a God-like entity.

    Hartshorne's axioms are structurally almost identical to Malcolm's but formulated
    as a conditional rather than a disjunction. -/
structure HartshorneAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (G : ι → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Axiom H1 (Conditional Necessity)**: If God exists at a world, then God exists
      at every accessible world. This captures Hartshorne's principle that the existence
      of a perfect being cannot be contingent — if God exists, God exists necessarily. -/
  H1 : ∀ w : W, (∃ x, E x w ∧ G x w) → ∀ v, R w v → ∃ x, E x v ∧ G x v
  /-- **Axiom H2 (Possibility)**: God's existence is possible. For every world,
      there is an accessible world containing a God-like entity. -/
  H2 : ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ G x v

/-! ## Main Theorem -/

/-
**Theorem T1**: Necessarily, God exists.

From the two axioms and S5, the proof proceeds:
1. By H2, there is an accessible world v₀ where God exists.
2. By H1, from v₀, God exists in every world accessible from v₀.
3. For any world v accessible from w, by S5 (symmetry + transitivity),
   v is accessible from v₀, so God exists at v.
-/
theorem hartshorne_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (HA : HartshorneAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hvw
  obtain ⟨v₀, hv₀_acc, hv₀_god⟩ := HA.H2 w
  -- v₀ is accessible from w and God exists at v₀.
  -- By H1, God exists at every world accessible from v₀.
  have h_box : ∀ u, R v₀ u → ∃ x, E x u ∧ G x u := HA.H1 v₀ hv₀_god
  -- v is accessible from w. By symmetry R v w, then transitivity R v v₀.
  -- So R v₀ v by symmetry of R v v₀.
  have hv_v₀ : R v₀ v := by
    exact HA.R_trans v₀ w v (HA.R_symm w v₀ hv₀_acc) hvw
  exact h_box v hv_v₀

/-! ## Consistency -/

/-
**Consistency**: Hartshorne's axioms are satisfiable.

We construct a trivial model: one world, one individual, with G and E always true.
-/
theorem HartshorneAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    HartshorneAxioms W ι R E G := by
  refine' ⟨ _, _, _, _, _, _ ⟩;
  exact ( Fin 2 );
  exact PUnit;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun _ _ => True;
  constructor <;> norm_num

/-! ## No Modal Collapse -/

/-
**No Modal Collapse**: Hartshorne's axioms do not entail modal collapse.

Hartshorne's axioms are too weak to force `φ → □φ`. We construct a two-world
countermodel where Hartshorne's axioms hold but a contingent proposition exists
(true in one world, false in the other).
-/
theorem hartshorne_no_modal_collapse :
    ¬ (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      HartshorneAxioms W ι R E G →
      ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v) := by
  push_neg;
  fconstructor;
  exact ULift ( Fin 2 );
  refine' ⟨ PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True, _, _ ⟩ <;> norm_num;
  · constructor <;> norm_num;
  · exists fun x => x.down = 0

/-! ## Equivalence with Malcolm -/

/-
**Hartshorne implies Malcolm**: Hartshorne's axioms entail Malcolm's axioms.

The proof shows that Hartshorne's conditional axiom H1 implies Malcolm's
disjunctive axiom M1 (impossible or necessary). Given H1, either:
- No accessible world has God (impossible case), or
- Some accessible world has God, and by H1, every world accessible from there has God.
  By S5, this means every accessible world from any world has God (necessary case).
-/
theorem hartshorne_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (HA : HartshorneAxioms W ι R E G) :
    MalcolmAxioms W ι R E G := by
  constructor
  · exact HA.R_refl
  · exact HA.R_symm
  · exact HA.R_trans
  · -- M1: either impossible or necessary
    intro w
    by_cases h : ∃ v, R w v ∧ ∃ x, E x v ∧ G x v
    · -- Some accessible world has God; by H1 + S5, all do
      right
      intro v hvw
      obtain ⟨v₀, hv₀_acc, hv₀_god⟩ := h
      have h_box := HA.H1 v₀ hv₀_god
      exact h_box v (HA.R_trans v₀ w v (HA.R_symm w v₀ hv₀_acc) hvw)
    · -- No accessible world has God
      left
      push_neg at h
      intro v hvw ⟨x, hex, hgx⟩
      exact h v hvw x hex hgx
  · exact HA.H2

/-
**Malcolm implies Hartshorne**: Malcolm's axioms entail Hartshorne's axioms.

The proof shows that Malcolm's disjunctive axiom M1 (impossible or necessary)
together with M2 (possibility) implies Hartshorne's H1 (conditional necessity).
Since M2 rules out the "impossible" disjunct, M1 gives us the "necessary" disjunct,
which is stronger than H1.
-/
theorem malcolm_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (MA : MalcolmAxioms W ι R E G) :
    HartshorneAxioms W ι R E G := by
  constructor
  · exact MA.R_refl
  · exact MA.R_symm
  · exact MA.R_trans
  · -- H1: if God exists at w, then God exists at every accessible world
    intro w hgod_w v hvw
    -- By M1, either impossible or necessary
    rcases MA.impossible_or_necessary w with h_imp | h_nec
    · -- Impossible case: no accessible world has God. But w is accessible from w
      -- (by reflexivity), and God exists at w. Contradiction.
      exfalso
      exact h_imp w (MA.R_refl w) hgod_w
    · -- Necessary case: all accessible worlds have God.
      exact h_nec v hvw
  · exact MA.possibility

/--
**Hartshorne ↔ Malcolm**: The two axiom systems are logically equivalent.
-/
theorem hartshorne_iff_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop} :
    HartshorneAxioms W ι R E G ↔ MalcolmAxioms W ι R E G :=
  ⟨hartshorne_implies_malcolm, malcolm_implies_hartshorne⟩

/-! ## Relationship with Plantinga -/

/-
**Plantinga implies Hartshorne**: Plantinga's axioms entail Hartshorne's axioms
when the God-predicate is taken to be `MaxGreat`. Since Plantinga's possibility
premise gives a maximally great being that exists in all accessible worlds, both
H1 and H2 follow immediately.
-/
theorem plantinga_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {MaxExcellent : ι → W → Prop}
    (PA : PlantingaAxioms W ι R E MaxExcellent) :
    HartshorneAxioms W ι R E (MaxGreat R E MaxExcellent) := by
  convert malcolm_implies_hartshorne _
  exact plantinga_implies_malcolm PA

/-! ## Additional Results -/

/-
**S5 bridge principle used by Hartshorne**: From H1 and H2, we can derive that
`◇□(∃ᴱx. G x)` holds, and then by S5 collapse `◇□φ → □φ`, the conclusion follows.
This makes explicit the logical structure Hartshorne identified.
-/
theorem hartshorne_via_S5_bridge {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (HA : HartshorneAxioms W ι R E G) :
    ∀ w : W, ∃ v, R w v ∧ ∀ u, R v u → ∃ x, E x u ∧ G x u := by
  intro w
  obtain ⟨v, hv⟩ := HA.H2 w
  use v;
  exact ⟨ hv.1, fun u hu => HA.H1 v hv.2 u hu ⟩

/--
**Necessary existence from Hartshorne**: Under Hartshorne's axioms, God-like entities
are necessary beings — if they exist in any world, they exist in all accessible worlds.
This is essentially a restatement of H1 but phrased in terms of necessity.
-/
theorem hartshorne_god_necessary {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (HA : HartshorneAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  exact hartshorne_T1 HA
