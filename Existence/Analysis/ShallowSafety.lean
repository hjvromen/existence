/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/
import Existence.Variants.ScottVariant

/-!
# The world-indexed embedding meets the collapse condition, harmlessly

In the world-indexed (Benzmüller–Paulson) embedding of higher-order modal
logic, a modal proposition is a predicate on worlds, `W → Prop`.  Lean
identifies two such predicates as soon as they agree at every world
(`mprop_eq_iff`, by `propext` and `funext`), so every valid formula is the
constant-true predicate `mTop` (`valid_eq_mTop`).

Scott's theorems are stated as validities.  So valid formulas collapse
under the embedding: the formulas of
Scott's main theorem (`scott_T3_eq_mTop`), of its corollary (`scott_coro_eq_mTop`)
and every instance of modal collapse (`scott_modal_collapse_eq_mTop`) are all
one object, `mTop`.  That this is not vacuous is `scott_two_world_model`: a model
of Scott's axioms with two worlds and a proposition that is neither `mTop` nor
`mBot`.  (`scott_one_world_model` is a weaker witness: an inhabited world type, in
which `mBot ≠ mTop`.)

The identification is harmless here, for a reason that is not the world index.
The host identifies modal propositions, and modal properties
(`mproperty_eq_iff`), exactly when they are coextensive at every world, and so
positivity cannot tell coextensive properties apart
(`positive_respects_coextension`).  Relative to the reference identity of that
semantics, agreement at every world, the embedding is therefore safe on every
family, and trivially so, since it is that semantics (`henkin_safe_props`,
`henkin_safe_properties`).  The semantics the embedding follows
(Benzmüller and Scott) individuates propositions and properties in the same
way: as functions from worlds to truth values and extensions.  The host
identifies nothing the object theory distinguishes.  (Whether positivity
*should* distinguish coextensive properties is Fitting's question, treated in
`FittingIntensionalLogic.lean`; it is not needed here.)

The results use `propext` and `Quot.sound` (through `funext`); those about
Scott's theorems also use `Classical.choice`, through the proofs of `T3` and
`ModalCollapse`.
-/

namespace ShallowSafety

open Modal

variable {W ι : Type}

/-- Identity of modal propositions is coextension at every world. -/
theorem mprop_eq_iff (φ ψ : W → Prop) : φ = ψ ↔ ∀ w, (φ w ↔ ψ w) :=
  ⟨fun h _ => by rw [h], fun h => funext fun w => propext (h w)⟩

/-- Identity of modal properties is coextension at every world. -/
theorem mproperty_eq_iff (φ ψ : ι → W → Prop) :
    φ = ψ ↔ ∀ x w, (φ x w ↔ ψ x w) :=
  ⟨fun h _ _ => by rw [h],
   fun h => funext fun x => funext fun w => propext (h x w)⟩

/-- Every valid modal proposition is the constant-true one. -/
theorem valid_eq_mTop (φ : W → Prop) (h : valid φ) : φ = mTop :=
  funext fun w => propext ⟨fun _ => trivial, fun _ => h w⟩

/-- Any predicate on modal properties, positivity included, respects
    coextension: the host leaves it no way to do otherwise. -/
theorem positive_respects_coextension (P : (ι → W → Prop) → W → Prop)
    (φ ψ : ι → W → Prop) (h : ∀ x w, (φ x w ↔ ψ x w)) (w : W) :
    P φ w ↔ P ψ w := by
  rw [(mproperty_eq_iff φ ψ).mpr h]

/-- Safety of an embedding `e` on a family `S`, relative to a reference identity
    `equiv`: `e` identifies no two members of `S` that `equiv` keeps apart.
    (Stated here so that this development
    is self-contained.) -/
def Safe {F₀ : Type} {H : Type} (e : F₀ → H) (equiv : F₀ → F₀ → Prop)
    (S : F₀ → Prop) : Prop :=
  ∀ f g, S f → S g → e f = e g → equiv f g

/-- **Safe relative to Henkin semantics, by construction.**  Take as reference
    identity the one of the semantics the embedding follows, agreement at every
    world.  The embedding is the identity on `W → Prop`, and every
    identification it makes holds in that reference identity, so it is safe on
    every family of propositions. -/
theorem henkin_safe_props (S : (W → Prop) → Prop) :
    Safe (id : (W → Prop) → (W → Prop)) (fun φ ψ => ∀ w, (φ w ↔ ψ w)) S :=
  fun f g _ _ h => (mprop_eq_iff f g).mp h

/-- The same for properties, with agreement at every individual and world. -/
theorem henkin_safe_properties (S : (ι → W → Prop) → Prop) :
    Safe (id : (ι → W → Prop) → (ι → W → Prop))
      (fun φ ψ => ∀ x w, (φ x w ↔ ψ x w)) S :=
  fun f g _ _ h => (mproperty_eq_iff f g).mp h

variable {R : W → W → Prop} {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}

/-- Scott's main theorem, `□ ∃ᴱ x. G x`, is valid, hence `mTop`. -/
theorem scott_T3_eq_mTop (SA : ScottAxioms W ι R E P) :
    box R (mExistsE E (Godlike P)) = mTop :=
  valid_eq_mTop _ fun w v hv => T3 SA w v hv

/-- Scott's corollary, `◇ ∃ᴱ x. G x`, is valid, hence `mTop`. -/
theorem scott_coro_eq_mTop (SA : ScottAxioms W ι R E P) :
    dia R (mExistsE E (Godlike P)) = mTop :=
  valid_eq_mTop _ fun w => Coro SA w

/-- Every instance of modal collapse, `φ → □ φ`, is valid, hence `mTop`. -/
theorem scott_modal_collapse_eq_mTop (SA : ScottAxioms W ι R E P)
    (φ : W → Prop) : mImpl φ (box R φ) = mTop :=
  valid_eq_mTop _ fun w hw v hv => ModalCollapse SA φ w hw v hv

/-- Positivity in the one-world model: being exemplified by the one individual. -/
def P1 : (Unit → Unit → Prop) → Unit → Prop := fun φ w => φ () w

/-- **Not vacuous.**  Scott's axioms have a model with an inhabited world type,
    in which not every modal proposition is `mTop`; there `scott_T3_eq_mTop`
    identifies Scott's theorem with `mTop` and not with `mBot`. -/
theorem scott_one_world_model :
    ScottAxioms Unit Unit (fun _ _ => True) (fun _ _ => True) P1
    ∧ (mBot : Unit → Prop) ≠ mTop := by
  refine ⟨⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w _ _ h hent
    exact hent w trivial () trivial h
  · intro w
    show ∀ φ, P1 φ w → φ () w
    exact fun _ h => h
  · intro w _ h v _
    cases v
    cases w
    exact h
  · intro w
    show NecExistence (fun _ _ => True) (fun _ _ => True) () w
    intro _ hφ v _
    cases v
    cases w
    obtain ⟨h1, _⟩ := hφ
    exact ⟨(), trivial, h1⟩
  · intro h
    exact (congrFun h ()).mpr trivial

/-- Positivity in the two-world model: being exemplified by the one
    individual at the world of evaluation. -/
def P2 : (Unit → Bool → Prop) → Bool → Prop := fun φ w => φ () w

/-- **Not vacuous, with contingent propositions.**  Scott's axioms have a
    model with two worlds, each accessible only from itself, in which some
    proposition is neither `mTop` nor `mBot`.  There `scott_T3_eq_mTop` and
    `scott_modal_collapse_eq_mTop` identify formulas with `mTop` in a host that
    also contains contingent propositions. -/
theorem scott_two_world_model :
    ScottAxioms Bool Unit (fun w v => w = v) (fun _ _ => True) P2
    ∧ (fun w : Bool => w = true) ≠ mTop
    ∧ (fun w : Bool => w = true) ≠ mBot := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2,
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w _ _ h hent
    exact hent w rfl () trivial h
  · intro w
    show ∀ φ, P2 φ w → φ () w
    exact fun _ h => h
  · intro w _ h v hv
    subst hv
    exact h
  · intro w
    show NecExistence (fun w v => w = v) (fun _ _ => True) () w
    intro _ hφ v hv
    subst hv
    obtain ⟨h1, _⟩ := hφ
    exact ⟨(), trivial, h1⟩
  · intro h
    exact Bool.noConfusion ((congrFun h false).mpr trivial)
  · intro h
    exact (congrFun h true).mp rfl

end ShallowSafety
