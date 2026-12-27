/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.PrussVariant
import Existence.Analysis.AdditionalResults

/-!
# Oppy's Parody Arguments and Pruss's Resistance

Oppy (1996, 2000) constructed "reverse ontological arguments" showing that axiom
systems with the same logical structure as Scott's can prove the existence of
undesirable entities. These parody arguments challenge the philosophical force of
the ontological argument by demonstrating that the logical structure alone cannot
distinguish between proving the existence of God and proving the existence of an
"anti-God" or "devil-like" entity.

This file formalizes:
1. **The parody construction**: The "dual positivity" predicate and anti-God-like entities.
2. **Scott is vulnerable**: Under Scott's axioms, the dual predicate leads to a
   provable contradiction — no anti-God-like entity can exist, yet the same logical
   structure would mandate its existence if the dual axioms held.
3. **Joint inconsistency**: Scott's axioms for P and for its dual DualP P are jointly
   inconsistent in any frame with at least one world.
4. **Partial transfer of axioms**: The dual predicate inherits A1 and A4 from Scott's
   axioms, but crucially fails A2 (entailment closure) — pinpointing the exact axiom
   where the parody breaks down.
5. **Pruss resists the parody**: The dual predicate fails axiom F2 in Pruss's system,
   so the parody argument cannot even get off the ground.
6. **Pruss admits multiple predicates**: Unlike Scott's system, Pruss's axioms can be
   simultaneously satisfied by distinct positivity predicates in the same frame — the
   logical structure is flexible enough to avoid the forced duality that enables parody.

## References

- Oppy, G. (1996). "Gödelian ontological arguments." *Analysis*, 56(4), 226–230.
- Oppy, G. (2000). "Response to Gettings." *Analysis*, 60(4), 363–367.
- Pruss, A. R. (2009). "A Gödelian Ontological Argument Improved." *Religious Studies*,
  45, 347–353.
-/

open Modal

/-! ## Part 1: The Parody Construction -/

/-- **Dual positivity**: The "dual" of a positivity predicate P, defined by
    Q(φ) := P(¬φ). Under Scott's biconditional A1, Q(φ) ↔ ¬P(φ), so Q-positive
    properties are exactly the P-non-positive ("negative") properties. -/
def DualP {W ι : Type} (P : (ι → W → Prop) → W → Prop) :
    (ι → W → Prop) → W → Prop :=
  fun φ w => P (fun x v => ¬ φ x v) w

/-- **Anti-God-like**: An entity is anti-God-like (w.r.t. P) if it has all
    P-non-positive properties. Equivalently, it is God-like w.r.t. the dual
    predicate DualP P. Under Scott's A1, this means the entity has the negation
    of every positive property — the philosophical "devil." -/
def AntiGodlike {W ι : Type} (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  Godlike (DualP P)

/-- Anti-God-like is exactly God-like for the dual predicate. -/
theorem antiGodlike_eq_godlike_dual {W ι : Type}
    (P : (ι → W → Prop) → W → Prop) :
    AntiGodlike P = Godlike (DualP P) := rfl

/-! ## Part 2: Properties of the Dual under Scott's Axioms

The dual predicate inherits some of Scott's axioms but crucially fails others,
pinpointing where the parody construction breaks down. -/

/-- Under Scott's A1, `DualP P φ ↔ ¬P φ`: the dual-positive properties are exactly
    the non-positive ("negative") ones. -/
theorem dualP_iff_not_pos {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ (φ : ι → W → Prop) (w : W), DualP P φ w ↔ ¬ P φ w := by
  intro φ w
  exact (SA.A1 w φ).symm

/-- Under Scott's A1, an anti-God-like entity has all non-positive properties. -/
theorem antiGodlike_has_all_negative {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ (x : ι) (w : W), AntiGodlike P x w → ∀ φ, ¬ P φ w → φ x w := by
  intro x w hAnti φ hNeg
  exact hAnti φ ((SA.A1 w φ).mp hNeg)

/-
**A1 transfers to the dual**: If P satisfies Scott's A1 (biconditional), then
    so does DualP P. The biconditional structure is self-dual.
-/
theorem dual_satisfies_A1 {W ι : Type}
    {P : (ι → W → Prop) → W → Prop}
    (hA1 : ∀ w : W, ∀ φ : ι → W → Prop, (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    (¬ DualP P φ w ↔ DualP P (fun x v => ¬ φ x v) w) := by
  intro w φ; exact hA1 w (fun x v => ¬ φ x v)

/-
**A4 transfers to the dual**: If positive properties are necessarily positive,
    then dual-positive properties are necessarily dual-positive.
-/
theorem dual_satisfies_A4 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (hA4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    DualP P φ w → ∀ v, R w v → DualP P φ v := by
  exact fun w φ hφ v hv => hA4 w _ hφ v hv

/-
**A2 does NOT transfer to the dual**: There exists a model satisfying all of
    Scott's axioms where the dual predicate fails A2 (entailment closure).

    This is the critical asymmetry: A2 says positivity is closed *upward* under
    entailment. The dual reverses the entailment direction, requiring *downward*
    closure — which is not a filter property.

    **Countermodel**: W = Unit, ι = Fin 2, P(φ) = φ(0, ()) (principal filter
    at individual 0). DualP P(φ) = ¬φ(0, ()). Taking φ(x) = (x ≠ 0) and
    ψ = ⊤: DualP P(φ) holds, φ entails ψ, but DualP P(ψ) = ¬⊤ = False.
-/
theorem dual_fails_A2 :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    ScottAxioms W' ι R' E' P' ∧
    ∃ (φ ψ : ι → W' → Prop) (w : W'),
      DualP P' φ w ∧
      (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) ∧
      ¬ DualP P' ψ w := by
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact PUnit;
  exact Fin 2;
  exact fun _ _ => True;
  exact fun _ _ => True;
  exact fun φ _ => φ 0 PUnit.unit;
  · constructor <;> norm_num;
    · exact fun φ ψ hφ hψ => hψ PUnit.unit |>.1 hφ;
    · exact fun φ hφ => hφ;
    · intro φ hφ v hv;
      exact ⟨ 0, trivial, hφ.1 ⟩;
  · exists fun x v => x = 1, fun x v => True, PUnit.unit;
    simp +decide [ DualP ]

/-! ## Part 3: Scott Is Vulnerable to the Parody -/

/-
**No anti-God exists (Scott)**: Under Scott's axioms, no entity can be
    anti-God-like at any world. An anti-God-like entity would need to have
    ALL non-positive properties, including the absurd property (λx.⊥), which
    is non-positive by PosTop. But having the absurd property is impossible.

    This is the core of why the parody "should work" logically (the same axiom
    structure would produce such an entity) but "can't work" semantically (the
    entity is self-contradictory).
-/
theorem scott_no_anti_god {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ (x : ι) (w : W), ¬ AntiGodlike P x w := by
  intro x w hAnti
  have : (fun (_ : ι) (_ : W) => False) x w :=
    hAnti _ ((SA.A1 w (fun _ _ => False)).mp (NegBot SA w))
  exact this

/-
**Parody forces contradiction (Scott)**: If the dual predicate DualP P
    also satisfies Scott's axioms (in the same frame), then any world with
    an existing entity leads to `False`. This is because T3 for DualP P would
    produce an anti-God-like entity, which `scott_no_anti_god` forbids.

    This formalizes Oppy's insight: the parody axiom system (same logical form,
    dual interpretation) is **jointly inconsistent** with the original system.
-/
theorem scott_parody_joint_inconsistent {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA_P : ScottAxioms W ι R E P)
    (SA_Q : ScottAxioms W ι R E (DualP P))
    (w : W) : False := by
  obtain ⟨x, hx⟩ := T3 SA_Q w w (SA_P.R_refl w);
  exact scott_no_anti_god SA_P x w hx.2

/-- **Parody is structurally symmetric**: Scott's T3 works for ANY predicate
    satisfying the axioms — the conclusion □(∃ᴱx. Godlike Q x) follows from
    `ScottAxioms W ι R E Q` regardless of what Q "means" philosophically.
    This is the formal content of Oppy's observation that the logical structure
    alone cannot distinguish God from anti-God. -/
theorem parody_structural_symmetry {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Q : (ι → W → Prop) → W → Prop}
    (SA_Q : ScottAxioms W ι R E Q) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ Godlike Q x v :=
  T3 SA_Q

/-! ## Part 4: Pruss Resists the Parody -/

/-
**Dual predicate fails F2 for Pruss**: We exhibit a concrete model where
    Pruss's axioms (F1, F2, N1) hold for P, but the dual predicate DualP P
    fails F2 (closure under necessary entailment).

    The key asymmetry: F2 says positive properties are closed *upward* under
    entailment (if φ is positive and φ entails ψ, then ψ is positive). But the
    dual reverses the entailment direction, requiring *downward* closure.

    **Model**: W = Unit, ι = Fin 2, R = total, P(φ) = φ(0, ()).
    - P satisfies F1, F2, N1 (principal filter at individual 0).
    - DualP P(φ) = ¬φ(0, ()). Taking φ = (fun x _ => x ≠ 0) and ψ = (fun _ _ => True):
      DualP P(φ) = ¬(0 ≠ 0) = True, and φ entails ψ, but
      DualP P(ψ) = ¬True = False. So F2 fails for DualP P.
-/
theorem pruss_dual_fails_F2 :
    ∃ (W' ι : Type) (R' : W' → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    PrussAxioms W' ι R' P' ∧
    ∃ (φ ψ : ι → W' → Prop) (w : W'),
      DualP P' φ w ∧
      (∀ v, R' w v → ∀ y, φ y v → ψ y v) ∧
      ¬ DualP P' ψ w := by
  refine' ⟨ _, _, _, _, _, _ ⟩;
  exact ULift ℕ;
  exact ULift ℕ;
  exact fun _ _ => True;
  exact fun φ w => φ 0 w;
  · constructor <;> norm_num;
    · aesop;
    · exact fun x => ⟨ fun y _ => y = 0, by aesop ⟩;
  · refine' ⟨ fun x v => x ≠ 0, fun _ _ => True, 0, _, _, _ ⟩ <;> simp +decide [ DualP ]

/-
**Pruss admits multiple predicates**: Unlike Scott's system, Pruss's axioms
    can be simultaneously satisfied by two *distinct* positivity predicates in
    the same frame. This structural flexibility prevents the parody from gaining
    traction — there is no forced "duality" between the predicates.

    **Model**: W = Unit, ι = Fin 2, R = total.
    - P₁(φ) = φ(0, ()) (principal filter at individual 0).
    - P₂(φ) = φ(1, ()) (principal filter at individual 1).
    Both satisfy PrussAxioms, but P₁ ≠ P₂ (they disagree on φ(x) = (x = 0)).
-/
theorem pruss_admits_distinct_predicates :
    ∃ (W' ι : Type) (R' : W' → W' → Prop)
      (P₁ P₂ : (ι → W' → Prop) → W' → Prop),
    PrussAxioms W' ι R' P₁ ∧
    PrussAxioms W' ι R' P₂ ∧
    ∃ (φ : ι → W' → Prop) (w : W'), P₁ φ w ∧ ¬ P₂ φ w := by
  fconstructor;
  exact ULift ℕ;
  use Fin 2, fun _ _ => True; (
  refine' ⟨ _, _, _, _, _ ⟩;
  exact fun φ _ => φ 0 0;
  exact fun φ _ => φ 1 0;
  · constructor <;> norm_num;
    · exact fun φ ψ hφ hψ => hψ 0 |>.1 hφ;
    · exact ⟨ fun x _ => x = 0, by simp +decide ⟩;
  · constructor <;> norm_num;
    · exact fun φ ψ hφ hψ => hψ 0 |>.2 hφ;
    · exact ⟨ fun x _ => x = 1, by aesop ⟩;
  · exact ⟨ fun i j => i = 0, 0, by simp +decide ⟩);
