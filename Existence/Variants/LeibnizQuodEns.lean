/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameClassification

/-!
# Leibniz's 1676 note, with his own two premises

This file formalizes the argument of Leibniz's note "Quod Ens Perfectissimum
existit" (November 1676; A VI 3, 578–579; Loemker, pp. 167–168) with the premises
the note itself uses.

Leibniz defines a perfection as a simple quality that is positive and absolute.
He argues that any two perfections can be in the same subject: a proof of their
incompatibility would have to analyse them, and simple qualities cannot be
analysed. He concludes that a subject of all perfections, a most perfect being,
can be conceived, and adds that existence is among the perfections.

The argument from simplicity is about what can be demonstrated. It is not a
step of modal logic and it cannot be stated in the embedding. Its conclusion
can, and so the system below takes it as a premise:

* (Q1) `◇∃x. ∀φ. Perf φ → φ x`: possibly, some subject has all perfections.
* (Q2) `Perf E`: existence is a perfection.

This is a different system from `LeibnizAxioms` in `LeibnizVariant.lean`. That
system derives compossibility in Gödel's way, from closure of the perfections
under necessary entailment (L2) and from the perfection of being most perfect
(L3). Neither premise is in Leibniz's note, and L3 conflicts with his definition:
a conjunction of several perfections is not simple (Sobel 2004, p. 122).

## Main results

- `leibniz1676_possible_existence`: possibly, a most perfect being exists.
- `leibniz1676_compossibility`: at some accessible world any two perfections are
  jointly exemplified by an existing individual.
- `leibnizCore_implies_leibniz1676`: the Gödel-style system `LeibnizAxioms` proves
  both of Leibniz's premises.
- `leibniz1676_partly_empty`, `Leibniz1676Axioms_consistent`: the premises have a
  model, and a model with a world at which nothing exists. So they do not yield
  the actual existence of a most perfect being.
- `leibniz1676_frame_iff`, `leibniz1676_iff_tier_zero`: a frame supports the two
  premises if and only if it supports `LeibnizAxioms` (tier 0 of the frame
  classification): it is an S5 frame from each of whose worlds some world with
  an existing individual is accessible.

## References

- Leibniz, G. W. (1676). "Quod Ens Perfectissimum existit." In *Philosophical
  Papers and Letters*, ed. L. E. Loemker, 2nd ed. (1969), pp. 167–168.
- Sobel, J. H. (2004). *Logic and Theism*, p. 122.
- Świętorzecka, K. & Łyczak, M. (2018). "An even more Leibnizian version of
  Gödel's ontological argument." *Journal of Applied Logics* 5(7).
-/

open Modal FrameClassification

/-- **Leibniz's 1676 argument with his own premises.** `Perf` is the primitive
    "is a perfection". (Q1) is the conclusion of his argument from simplicity:
    all perfections can be in the same subject. (Q2) says that existence is a
    perfection. The frame is S5, as for the other systems. -/
structure Leibniz1676Axioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- (Q1) Possibly, some subject has all perfections. -/
  Q1 : ∀ w : W, ∃ v, R w v ∧ ∃ x : ι, EnsPerfectissimum Perf x v
  /-- (Q2) Existence is a perfection. -/
  Q2 : ∀ w : W, Perf E w

/-- Possibly, a most perfect being exists: `◇∃ᴱx. EP x`. The subject of all
    perfections given by (Q1) exists, because existence is a perfection (Q2). -/
theorem leibniz1676_possible_existence {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LA : Leibniz1676Axioms W ι R E Perf) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ EnsPerfectissimum Perf x v := by
  intro w
  obtain ⟨v, hv, x, hx⟩ := LA.Q1 w
  exact ⟨v, hv, x, hx E (LA.Q2 v), hx⟩

/-- Compossibility: at some accessible world, any two perfections are jointly
    exemplified by an existing individual. -/
theorem leibniz1676_compossibility {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LA : Leibniz1676Axioms W ι R E Perf) :
    ∀ w : W, ∃ v, R w v ∧ ∀ φ ψ : ι → W → Prop, Perf φ v → Perf ψ v →
      ∃ x, E x v ∧ φ x v ∧ ψ x v := by
  intro w
  obtain ⟨v, hv, x, hx⟩ := LA.Q1 w
  exact ⟨v, hv, fun φ ψ hφ hψ => ⟨x, hx E (LA.Q2 v), hx φ hφ, hx ψ hψ⟩⟩

/-- The Gödel-style system `LeibnizAxioms` (L1–L3) proves both of Leibniz's
    premises. (Q1) is its possible-existence theorem. (Q2) follows from L3 and
    L2, because being most perfect entails existence among existing individuals. -/
theorem leibnizCore_implies_leibniz1676 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxioms W ι R E Perf) : Leibniz1676Axioms W ι R E Perf where
  R_refl := LA.R_refl
  R_symm := LA.R_symm
  R_trans := LA.R_trans
  Q1 := fun w => by
    obtain ⟨v, hv, x, _, hx⟩ := Leibniz_PossibleExistence LA w
    exact ⟨v, hv, x, hx⟩
  Q2 := fun w => LA.L2 w (EnsPerfectissimum Perf) E (LA.L3 w) (fun _ _ _ hy _ => hy)

/-- The partly empty model: two mutually accessible worlds and one individual,
    which exists at one of them only. Leibniz's two premises hold, and at the
    other world nothing exists. So the premises do not yield the actual
    existence of a most perfect being. -/
theorem leibniz1676_partly_empty :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      Leibniz1676Axioms W ι R E Perf ∧ ∃ w, ¬ ∃ x, E x w :=
  ⟨Bool, Unit, fun _ _ => True, fun _ w => w = true, fun φ _ => φ () true,
    { R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      Q1 := fun _ => ⟨true, trivial, (), fun _ h => h⟩
      Q2 := fun _ => rfl },
    false, fun ⟨_, h⟩ => Bool.false_ne_true h⟩

/-- Leibniz's two premises are consistent. -/
theorem Leibniz1676Axioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      Nonempty W ∧ Leibniz1676Axioms W ι R E Perf := by
  obtain ⟨W, ι, R, E, Perf, LA, w, -⟩ := leibniz1676_partly_empty
  exact ⟨W, ι, R, E, Perf, ⟨w⟩, LA⟩

/-- **Frame characterisation.** A frame supports Leibniz's two premises if and
    only if it is an S5 frame from each of whose worlds some world with an
    existing individual is accessible. For the converse, let the perfections at a
    world be the properties that every individual has wherever it exists in an
    accessible world. No choice is needed. -/
theorem leibniz1676_frame_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ Perf, Leibniz1676Axioms W ι R E Perf) ↔
      ((∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧
        (∀ w v u, R w v → R v u → R w u) ∧ ∀ w, ∃ v, R w v ∧ ∃ x, E x v) := by
  constructor
  · rintro ⟨Perf, LA⟩
    refine ⟨LA.R_refl, LA.R_symm, LA.R_trans, fun w => ?_⟩
    obtain ⟨v, hv, x, hx, -⟩ := leibniz1676_possible_existence LA w
    exact ⟨v, hv, x, hx⟩
  · rintro ⟨hrefl, hsymm, htrans, hpos⟩
    refine ⟨fun φ w => ∀ x v, R w v → E x v → φ x v,
      ⟨hrefl, hsymm, htrans, fun w => ?_, fun _ _ _ _ hx => hx⟩⟩
    obtain ⟨v, hv, x, hx⟩ := hpos w
    exact ⟨v, hv, x, fun φ hφ => hφ x v (hrefl v) hx⟩

/-- Leibniz's two premises have exactly the frames of tier 0, the frames of the
    Gödel-style system `LeibnizAxioms`. -/
theorem leibniz1676_iff_tier_zero {W ι : Type} (R : W → W → Prop)
    (E : ι → W → Prop) :
    (∃ Perf, Leibniz1676Axioms W ι R E Perf) ↔ TierFrame R E Tier.zero :=
  (leibniz1676_frame_iff R E).trans (Separations.leibnizCore_frame_iff R E).symm
