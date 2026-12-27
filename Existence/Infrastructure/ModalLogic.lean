/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib.Tactic

/-!
# Shallow Embedding of Higher-Order Modal Logic (HOML) in Lean 4

Following the methodology of Benzmüller and Paulson, we embed higher-order modal logic
into Lean's type theory using a shallow (semantic) embedding. Modal propositions are
represented as functions from possible worlds to `Prop`.

This formalization follows:
- Benzmüller & Scott, "Notes on Gödel's and Scott's variants of the ontological argument"
  (Monatshefte für Mathematik, 2025)
-/

-- The type of possible worlds
variable (W : Type)

-- The type of individuals/entities
variable (ι : Type)

/-- Modal propositions: functions from possible worlds to `Prop`. -/
def Mσ (W : Type) := W → Prop

/-- Modal properties of individuals: functions from individuals to modal propositions. -/
def MProp (W : Type) (ι : Type) := ι → W → Prop

namespace Modal

variable {W : Type} {ι : Type}

/-! ## Modal Connectives (pointwise lifting) -/

def mNot (φ : W → Prop) : W → Prop := fun w => ¬ φ w

def mAnd (φ ψ : W → Prop) : W → Prop := fun w => φ w ∧ ψ w

def mOr (φ ψ : W → Prop) : W → Prop := fun w => φ w ∨ ψ w

def mImpl (φ ψ : W → Prop) : W → Prop := fun w => φ w → ψ w

def mEquiv (φ ψ : W → Prop) : W → Prop := fun w => φ w ↔ ψ w

def mTop : W → Prop := fun _ => True

def mBot : W → Prop := fun _ => False

/-! ## Modal Operators -/

/-- □φ: φ holds in all accessible worlds. -/
def box (R : W → W → Prop) (φ : W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → φ v

/-- ◇φ: φ holds in some accessible world. -/
def dia (R : W → W → Prop) (φ : W → Prop) : W → Prop :=
  fun w => ∃ v, R w v ∧ φ v

/-! ## Quantifiers -/

/-- Possibilist universal quantifier over individuals. -/
def mForall (φ : ι → W → Prop) : W → Prop :=
  fun w => ∀ x, φ x w

/-- Possibilist existential quantifier over individuals. -/
def mExists (φ : ι → W → Prop) : W → Prop :=
  fun w => ∃ x, φ x w

/-- Actualist universal quantifier: ranges only over entities existing in the current world. -/
def mForallE (E : ι → W → Prop) (φ : ι → W → Prop) : W → Prop :=
  fun w => ∀ x, E x w → φ x w

/-- Actualist existential quantifier: ranges only over entities existing in the current world. -/
def mExistsE (E : ι → W → Prop) (φ : ι → W → Prop) : W → Prop :=
  fun w => ∃ x, E x w ∧ φ x w

/-- Universal quantifier over modal properties. -/
def mForallProp (φ : (ι → W → Prop) → W → Prop) : W → Prop :=
  fun w => ∀ P, φ P w

/-- Existential quantifier over modal properties. -/
def mExistsProp (φ : (ι → W → Prop) → W → Prop) : W → Prop :=
  fun w => ∃ P, φ P w

/-! ## Validity -/

/-- A modal proposition is valid if it holds in all possible worlds. -/
def valid (φ : W → Prop) : Prop := ∀ w : W, φ w

/-! ## Negation of modal properties -/

/-- Negation of a modal property: (∼φ)(x) = ¬(φ(x)) -/
def mPropNeg (φ : ι → W → Prop) : ι → W → Prop :=
  fun x w => ¬ φ x w

/-! ## Conjunction of modal properties -/

/-- Conjunction of two modal properties: (φ ∧ₘ ψ)(x) = φ(x) ∧ ψ(x) -/
def mPropAnd (φ ψ : ι → W → Prop) : ι → W → Prop :=
  fun x w => φ x w ∧ ψ x w

end Modal

/-! ## S5 Modal Logic

We axiomatize S5 by requiring the accessibility relation to be an equivalence relation
(reflexive, symmetric, transitive). -/

/-- An S5 frame consists of a type of worlds, an accessibility relation that is an
equivalence relation, a type of individuals, and an existence predicate for free logic. -/
structure S5Frame where
  W : Type
  ι : Type
  R : W → W → Prop
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  E : ι → W → Prop

namespace S5Frame

variable (F : S5Frame)

-- Convenient abbreviations
abbrev σ := F.W → Prop
abbrev MProp := F.ι → F.W → Prop

def box' := Modal.box F.R
def dia' := Modal.dia F.R

/-! ## Verification of S5 axiom schemes -/

theorem axiom_M : ∀ (φ : F.W → Prop) (w : F.W), Modal.box F.R φ w → φ w := by
  exact fun φ w h => h w ( F.R_refl w )

theorem axiom_B : ∀ (φ : F.W → Prop) (w : F.W),
    φ w → Modal.box F.R (Modal.dia F.R φ) w := by
  intros φ w hw
  simp [Modal.box, Modal.dia] at *;
  exact fun v hv => ⟨ w, F.R_symm _ _ hv, hw ⟩

theorem axiom_4 : ∀ (φ : F.W → Prop) (w : F.W),
    Modal.box F.R φ w → Modal.box F.R (Modal.box F.R φ) w := by
  intro φ w hφ v hv; exact fun u hu => hφ u ( F.R_trans _ _ _ hv hu ) ;

theorem axiom_5 : ∀ (φ : F.W → Prop) (w : F.W),
    Modal.dia F.R φ w → Modal.box F.R (Modal.dia F.R φ) w := by
  intro φ w;
  rintro ⟨ v, hv₁, hv₂ ⟩;
  intro u hu;
  -- Since $R$ is symmetric, we have $R u w$.
  have h_symm : F.R u w := by
    exact F.R_symm _ _ hu;
  exact ⟨ v, F.R_trans _ _ _ h_symm hv₁, hv₂ ⟩

end S5Frame
