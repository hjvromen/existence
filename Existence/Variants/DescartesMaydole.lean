/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameClassification

/-!
# Maydole's reconstruction of the argument of Descartes and Leibniz

This file formalizes the reconstruction of Descartes's ontological argument in

  Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to
  Natural Theology*, ed. W. L. Craig & J. P. Moreland, §2a, pp. 565–567.

Maydole writes `Rx` for "x is supremely perfect", `Nx` for `Ex ⊃ □Ex` (x exists
necessarily if it exists at all), and `C(Y, X)` for "Y is included in the concept
or essence of an X". His premises are:

* (D1) `∀X∀Y (C(Y, X) ⊃ □∀z (Xz ⊃ Yz))`: what is contained in the concept of an
  X holds necessarily of every X.
* (D2) `C(N, R)`: existing necessarily if at all is contained in the concept of a
  supremely perfect being.
* (D3) `◇∃x (Rx & Ex)`: possibly, a supremely perfect being exists. Descartes
  does not state this premise; it is the one Leibniz asked for.
* (D4) `□∀x (Rx ⊃ □Rx)`: supremely perfect beings are necessarily supremely
  perfect.

The conclusion (DC) is `∃x (Rx & Ex)`. Existence is a predicate `E`, and the
individual quantifiers are unrestricted, as in Maydole's quantified S5, in which
the Barcan formula is a theorem.

This is a different system from `DescartesAxioms` in `DescartesVariant.lean`.
That system makes Scott's essence-based necessary existence a perfection, and
this is what collapses its worlds. Maydole's reconstruction uses the plain
conditional `Ex ⊃ □Ex` and has no such consequence.

## Main results

- `descartesMaydole_nec_exists`: a supremely perfect being that exists, exists at
  every accessible world (line 7 of Maydole's deduction).
- `descartesMaydole_DC`: at every world a supremely perfect being exists
  (Maydole's DC; since it holds at every world, `□∃x (Rx & Ex)`).
- `descartesMaydole_necessary_being`: one individual is supremely perfect and
  exists at every accessible world.
- `DescartesMaydoleAxioms_consistent`, `descartesMaydole_no_modal_collapse`: the
  premises have a model, and a model in which modal collapse fails.
- `descartesMaydole_iff_plantinga`, `descartesMaydole_iff_tier_two`: a frame
  supports Maydole's reconstruction if and only if it supports Plantinga's
  system (tier 2 of the frame classification).
-/

open Modal

/-- Maydole's `N`: existing necessarily if existing at all. -/
def NecIfAtAll {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun y v => E y v → ∀ u, R v u → E y u

/-- **Maydole's reconstruction of Descartes's argument** (2009, pp. 566–567). The
    primitives are `SP` (supremely perfect, Maydole's `R`) and the containment
    relation `C` between properties (`C Y X`: `Y` is included in the concept or
    essence of an `X`). -/
structure DescartesMaydoleAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (E : ι → W → Prop) (SP : ι → W → Prop)
    (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- (D1) What is contained in the concept of an `X` holds necessarily of every `X`. -/
  D1 : ∀ (w : W) (X Y : ι → W → Prop), C Y X w → ∀ v, R w v → ∀ z, X z v → Y z v
  /-- (D2) Existing necessarily if at all is contained in the concept of a
      supremely perfect being. -/
  D2 : ∀ w : W, C (NecIfAtAll R E) SP w
  /-- (D3) Possibly, a supremely perfect being exists. -/
  D3 : ∀ w : W, ∃ v, R w v ∧ ∃ x, SP x v ∧ E x v
  /-- (D4) Necessarily, supremely perfect beings are necessarily supremely perfect. -/
  D4 : ∀ (w v : W), R w v → ∀ x, SP x v → ∀ u, R v u → SP x u

/-! ## Theorems -/

section Theorems

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} {SP : ι → W → Prop}
  {C : (ι → W → Prop) → (ι → W → Prop) → W → Prop}

/-- Line 7 of Maydole's deduction: a supremely perfect being that exists at a
    world exists at every accessible world. -/
theorem descartesMaydole_nec_exists (DM : DescartesMaydoleAxioms W ι R E SP C)
    {x : ι} {v : W} (hSP : SP x v) (hE : E x v) : ∀ u, R v u → E x u :=
  DM.D1 v SP (NecIfAtAll R E) (DM.D2 v) v (DM.R_refl v) x hSP hE

/-- **Maydole's conclusion DC**: a supremely perfect being exists. Since this
    holds at every world, it is `□∃x (Rx & Ex)`. -/
theorem descartesMaydole_DC (DM : DescartesMaydoleAxioms W ι R E SP C) (w : W) :
    ∃ x, SP x w ∧ E x w := by
  obtain ⟨v, hv, x, hSP, hE⟩ := DM.D3 w
  have hvw : R v w := DM.R_symm w v hv
  exact ⟨x, DM.D4 v v (DM.R_refl v) x hSP w hvw,
    descartesMaydole_nec_exists DM hSP hE w hvw⟩

/-- One individual is supremely perfect and exists at every accessible world. -/
theorem descartesMaydole_necessary_being (DM : DescartesMaydoleAxioms W ι R E SP C)
    (w : W) : ∃ x, ∀ v, R w v → E x v ∧ SP x v := by
  obtain ⟨v0, hv0, x, hSP, hE⟩ := DM.D3 w
  refine ⟨x, fun v hv => ?_⟩
  have h0v : R v0 v := DM.R_trans v0 w v (DM.R_symm w v0 hv0) hv
  exact ⟨descartesMaydole_nec_exists DM hSP hE v h0v,
    DM.D4 v0 v0 (DM.R_refl v0) x hSP v h0v⟩

end Theorems

/-! ## Consistency, and a model without modal collapse -/

/-- For any type of worlds, with total accessibility and one individual that
    exists everywhere, the premises hold when everything is supremely perfect and
    containment is entailment at all worlds. -/
theorem descartesMaydole_model (W : Type) :
    DescartesMaydoleAxioms W Unit (fun _ _ => True) (fun _ _ => True)
      (fun _ _ => True) (fun Y X _ => ∀ v z, X z v → Y z v) :=
  { R_refl := fun _ => trivial
    R_symm := fun _ _ _ => trivial
    R_trans := fun _ _ _ _ _ => trivial
    D1 := fun _ _ _ h v _ z hX => h v z hX
    D2 := fun _ => by
      intro v z _ _ u _
      trivial
    D3 := fun w => ⟨w, trivial, (), trivial, trivial⟩
    D4 := fun _ _ _ _ _ _ _ => trivial }

/-- Maydole's premises are consistent. -/
theorem DescartesMaydoleAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (SP : ι → W → Prop)
      (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      Nonempty W ∧ DescartesMaydoleAxioms W ι R E SP C :=
  ⟨Unit, Unit, _, _, _, _, ⟨()⟩, descartesMaydole_model Unit⟩

/-- Maydole's premises do not entail modal collapse: in a two-world model some
    proposition is true at one world and false at an accessible one. -/
theorem descartesMaydole_no_modal_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (SP : ι → W → Prop)
      (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      DescartesMaydoleAxioms W ι R E SP C ∧
      ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v :=
  ⟨Bool, Unit, _, _, _, _, descartesMaydole_model Bool,
    fun b => b = true, true, false, trivial, rfl, fun h => Bool.noConfusion h⟩

/-! ## The frames of Maydole's reconstruction are Plantinga's frames -/

open FrameClassification

/-- The frames of Maydole's reconstruction support Plantinga's system: the
    supremely perfect being is a necessary being. -/
theorem descartesMaydole_frame_plantinga {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {SP : ι → W → Prop}
    {C : (ι → W → Prop) → (ι → W → Prop) → W → Prop}
    (DM : DescartesMaydoleAxioms W ι R E SP C) : ∃ ME, PlantingaAxioms W ι R E ME := by
  refine ⟨fun _ _ => True, ?_⟩
  exact {
    R_refl := DM.R_refl
    R_symm := DM.R_symm
    R_trans := DM.R_trans
    possibility := fun w => by
      obtain ⟨x, hx⟩ := descartesMaydole_necessary_being DM w
      refine ⟨w, DM.R_refl w, x, (hx w (DM.R_refl w)).1, ?_⟩
      intro u hu
      exact ⟨(hx u hu).1, trivial⟩ }

/-- Plantinga's frames support Maydole's reconstruction: choose a necessary being
    uniformly on each class of mutually accessible worlds, let it alone be
    supremely perfect, and let containment be necessary entailment. -/
theorem plantinga_frame_descartesMaydole {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    ∃ (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      DescartesMaydoleAxioms W ι R E SP C := by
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
    refine ⟨fun x w => x = nbPick R E w,
      fun Y X w => ∀ v, R w v → ∀ z, X z v → Y z v, ?_⟩
    exact {
      R_refl := PA.R_refl
      R_symm := PA.R_symm
      R_trans := PA.R_trans
      D1 := fun _ _ _ h => h
      D2 := fun w => by
        intro v _ z hz _ u hvu
        have hz' : z = nbPick R E v := hz
        rw [hz']
        exact hc v u hvu
      D3 := fun w => ⟨w, PA.R_refl w, nbPick R E w, rfl, hc w w (PA.R_refl w)⟩
      D4 := fun _ v _ x hx u hvu => by
        have hx' : x = nbPick R E v := hx
        show x = nbPick R E u
        rw [hx']
        exact key v u hvu }
  · exact ⟨fun _ _ => True, fun _ _ _ => True,
      { R_refl := PA.R_refl
        R_symm := PA.R_symm
        R_trans := PA.R_trans
        D1 := fun w => (hW ⟨w⟩).elim
        D2 := fun w => (hW ⟨w⟩).elim
        D3 := fun w => (hW ⟨w⟩).elim
        D4 := fun w => (hW ⟨w⟩).elim }⟩

/-- A frame supports Maydole's reconstruction of Descartes's argument if and
    only if it supports Plantinga's system. -/
theorem descartesMaydole_iff_plantinga {W ι : Type} (R : W → W → Prop)
    (E : ι → W → Prop) :
    (∃ (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      DescartesMaydoleAxioms W ι R E SP C) ↔ (∃ ME, PlantingaAxioms W ι R E ME) :=
  ⟨fun ⟨_, _, h⟩ => descartesMaydole_frame_plantinga h,
   fun ⟨_, h⟩ => plantinga_frame_descartesMaydole h⟩

/-- The frames of Maydole's reconstruction are exactly the frames of tier 2. -/
theorem descartesMaydole_iff_tier_two {W ι : Type} (R : W → W → Prop)
    (E : ι → W → Prop) :
    (∃ (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      DescartesMaydoleAxioms W ι R E SP C) ↔ TierFrame R E Tier.two :=
  descartesMaydole_iff_plantinga R E
