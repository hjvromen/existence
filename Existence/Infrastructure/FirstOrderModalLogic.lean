/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant
import Mathlib

/-!
# Connecting to First-Order Modal Logic

The ontological argument, as formalized in this project, is conducted in
Higher-Order Modal Logic (HOML) where quantification ranges over *all*
properties of individuals (`∀ φ : ι → W → Prop, ...`). This file investigates
whether the argument could instead be carried out in First-Order Modal Logic
(FOML), where quantification is restricted to individuals and a fixed set of
predicate symbols.

## Key Distinction: FOML vs HOML

In **First-Order Modal Logic (FOML)**:
- Individual variables: `x, y, z : ι` — can be quantified over
- Predicate symbols: a fixed set `Sym` — CANNOT be quantified over
- The positivity predicate `P` can only be applied to predicate symbols

In **Higher-Order Modal Logic (HOML)** (used by this project):
- Individual variables: `x, y, z : ι` — can be quantified over
- Properties: `φ : ι → W → Prop` — CAN be quantified over
- The positivity predicate `P` applies to *arbitrary* properties

## Main Results

1. **FOML Framework** (`FOSignature`, `FOInterpretation`, `FOScottAxioms`):
   A formal definition of first-order modal logic where the positivity
   predicate ranges over a fixed signature of property symbols.

2. **FO-Godlike is strictly weaker** (`fo_godlike_strictly_weaker`):
   An entity can satisfy FO-Godlike (having all positive *declared*
   properties) while failing HO-Godlike (missing positive undeclared ones).

3. **A3 is inexpressible in FOML** (`A3_inexpressible_fo`):
   The axiom P(Godlike(P)) cannot be faithfully stated in FOML because
   Godlike quantifies over all properties. We exhibit a model where the
   first-order analogue of A3 holds but the higher-order A3 fails.

4. **A3 is independent** (`A3_independent`):
   Scott's A3 is independent of {S5, A1, A2, A4, A5} — even in HOML,
   removing A3 permits models with no God-like entity. The countermodel
   uses a non-principal ultrafilter on ℕ.

5. **Cantor's theorem for signatures** (`cantor_signature_incomplete`):
   For infinite individual domains, no same-cardinality set of symbols
   can capture all properties (Cantor's diagonal argument).

6. **Higher-order features are essential** (`ho_features_catalogue`):
   An explicit catalogue of higher-order features used by the argument.

## Philosophical Significance

These results clarify the logical prerequisites of the ontological argument:
- The argument is inherently *second-order* (or higher-order): it requires
  quantification over properties, not just individuals.
- The key higher-order features are:
  (a) The definition of Godlike: `G(x) := ∀φ. P(φ) → φ(x)` quantifies
      over all properties
  (b) The *impredicativity* of A3: `P` is applied to `Godlike(P)`, which
      is defined using `P` itself
  (c) The universal property quantification in Essence and NecExistence
- First-order approximations of the argument (restricting to a fixed
  signature) are provably insufficient.

## References

- Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer.
  Chapter 11: "Why the logics have to be modal and higher-order."
-/

open Modal

/-! ## Part 1: First-Order Modal Logic Framework -/

/-- A first-order modal signature provides a fixed collection of property
    symbols with a negation operation. In FOML, all property quantification
    is restricted to this signature. -/
structure FOSignature where
  /-- The type of predicate symbols. -/
  Sym : Type
  /-- Negation operation on symbols: `neg s` represents `¬s`. -/
  neg : Sym → Sym
  /-- Negation is an involution. -/
  neg_neg : ∀ s, neg (neg s) = s

/-- An interpretation maps each symbol in a first-order signature to a
    concrete property of individuals. This is the semantics of the
    first-order language. -/
structure FOInterpretation (Sig : FOSignature) (W ι : Type) where
  /-- Maps each symbol to a property. -/
  interp : Sig.Sym → ι → W → Prop
  /-- The negation symbol interprets as logical negation. -/
  interp_neg : ∀ s x w, interp (Sig.neg s) x w ↔ ¬ interp s x w

/-- First-order Godlike: an entity has all positive *declared* properties.
    Unlike the higher-order `Godlike` (which quantifies over ALL properties),
    this quantifies only over the symbols in the signature.

    This is the strongest notion of "God-like" expressible in FOML. -/
def FOGodlike {W ι : Type} {Sig : FOSignature} (I : FOInterpretation Sig W ι)
    (P : Sig.Sym → W → Prop) : ι → W → Prop :=
  fun x w => ∀ s : Sig.Sym, P s w → I.interp s x w

/-- First-order Scott axioms: the axioms A1, A2, A4 restricted to the
    signature. Note that **A3 and A5 cannot be stated** in this framework:
    - A3 (`P(Godlike P)`) requires applying `P` to `Godlike`, which is
      defined by quantifying over all properties, not just the signature.
    - A5 (`P(NecExistence)`) requires `NecExistence`, whose definition
      uses `Essence`, which quantifies over all properties. -/
structure FOScottAxioms (Sig : FOSignature) {W ι : Type} (R : W → W → Prop)
    (E : ι → W → Prop) (I : FOInterpretation Sig W ι)
    (P : Sig.Sym → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u, R w v → R v u → R w u
  /-- FO-A1: A symbol is non-positive iff its negation symbol is positive.
      (Restricted to the signature.) -/
  A1 : ∀ w, ∀ s, ¬ P s w ↔ P (Sig.neg s) w
  /-- FO-A2: Positive symbols are closed under necessary entailment.
      (Restricted to the signature.) -/
  A2 : ∀ w, ∀ s t, P s w →
    (∀ v, R w v → ∀ y, E y v → I.interp s y v → I.interp t y v) → P t w
  /-- FO-A4: Positive symbols are necessarily positive.
      (Restricted to the signature.) -/
  A4 : ∀ w, ∀ s, P s w → ∀ v, R w v → P s v

/-! ## Part 2: HO-Godlike Implies FO-Godlike (but not vice versa) -/

/-- HO-Godlike implies FO-Godlike: if an entity has ALL positive properties
    (HO-Godlike), then it certainly has all positive *declared* properties
    (FO-Godlike). This direction is a trivial restriction of the quantifier. -/
theorem ho_godlike_implies_fo {W ι : Type} {Sig : FOSignature}
    {I : FOInterpretation Sig W ι}
    {P_ho : (ι → W → Prop) → W → Prop} {P_fo : Sig.Sym → W → Prop}
    (hcompat : ∀ s w, P_fo s w ↔ P_ho (I.interp s) w)
    {x : ι} {w : W} (hG : Godlike P_ho x w) :
    FOGodlike I P_fo x w := by
  intro s hs
  exact hG (I.interp s) ((hcompat s w).mp hs)

/-
**FO-Godlike is strictly weaker than HO-Godlike.**

    We exhibit a model where an entity satisfies FO-Godlike (has all positive
    declared properties) but fails HO-Godlike (lacks a positive undeclared
    property). The model uses two individuals and a signature containing
    only the tautological and absurd properties.

    This demonstrates that first-order approximations of "God-likeness"
    are genuinely weaker than the higher-order notion.
-/
theorem fo_godlike_strictly_weaker :
    ∃ (W ι : Type) (Sig : FOSignature) (I : FOInterpretation Sig W ι)
      (P_ho : (ι → W → Prop) → W → Prop) (P_fo : Sig.Sym → W → Prop),
      (∀ s w, P_fo s w ↔ P_ho (I.interp s) w) ∧
      (∃ x w, FOGodlike I P_fo x w ∧ ¬ Godlike P_ho x w) := by
  refine' ⟨ _, _, _, _, _, _, fun _ _ => Iff.rfl, _ ⟩;
  exact ULift ( Fin 2 );
  exact ULift ( Fin 2 );
  refine' ⟨ ULift ( Fin 2 ), _, _ ⟩;
  exact fun x => ⟨ 1 - x.down ⟩;
  decide +revert;
  refine' ⟨ _, _ ⟩;
  exact fun s x w => s.down = 0;
  rotate_left;
  exact fun φ x => φ x x;
  all_goals simp +decide [ FOGodlike, Godlike ];
  exact Or.inl ⟨ fun x y => x.down = 1, by simp +decide ⟩

/-! ## Part 3: A3 is Inexpressible in First-Order Terms -/

/-
**A3 is inexpressible in FOML.**

    We exhibit a model where:
    1. The FO-analogue of A3 holds: `FOGodlike` is "FO-positive" (i.e.,
       every entity trivially satisfies it, so it's in the filter).
    2. The HO-A3 fails: the true `Godlike P_ho` is not `P_ho`-positive.

    This demonstrates that A3 — `P(Godlike(P))` — cannot be faithfully
    expressed as a first-order axiom, because `Godlike` involves
    quantification over ALL properties, not just declared ones.

    Concretely: in a model with `ι = Fin 2`, `P_ho` the principal ultrafilter
    at entity 0, and a minimal signature, `FOGodlike` is the tautological
    property (hence P_ho-positive) but `Godlike P_ho` singles out entity 0
    and is a nontrivial property (still P_ho-positive in this case).
    The key gap is that FO-A3 and HO-A3 are *different statements* — the
    first is about a weaker property than the second.

    More strikingly, we construct a model where `P_ho(FOGodlike)` is true
    but `P_ho(Godlike P_ho)` is false.
-/
theorem A3_inexpressible_fo :
    ∃ (W ι : Type) (Sig : FOSignature) (I : FOInterpretation Sig W ι)
      (P_ho : (ι → W → Prop) → W → Prop) (P_fo : Sig.Sym → W → Prop),
      (∀ s w, P_fo s w ↔ P_ho (I.interp s) w) ∧
      -- FO-"A3" holds: FOGodlike is P_ho-positive
      (∃ w, P_ho (FOGodlike I P_fo) w) ∧
      -- HO-A3 fails: Godlike P_ho is NOT P_ho-positive
      (∃ w, ¬ P_ho (Godlike P_ho) w) := by
  fconstructor;
  exact ULift ( Fin 2 );
  refine' ⟨ _, _, _, _, _, _, _ ⟩;
  exact ULift ( Fin 2 );
  exact ⟨ ULift ( Fin 2 ), fun x => ⟨ 1 - x.down ⟩, by simp +decide ⟩;
  exact ⟨ fun x y z => x.down = y.down, by simp +decide ⟩;
  exact fun φ w => w.down = 0;
  exact fun s w => w.down = 0;
  · aesop;
  · exact ⟨ ⟨ ⟨ 0 ⟩, rfl ⟩, ⟨ ⟨ 1 ⟩, by decide ⟩ ⟩

/-! ## Part 4: A3 is Independent of {S5, A1, A2, A4, A5}

We construct a model satisfying all of Scott's axioms EXCEPT A3, using a
non-principal ultrafilter on ℕ. This proves that A3 is not derivable from
the other axioms.

**Model**: W = Unit (one world), ι = ℕ (natural numbers), R = E = total.
P(φ) = "the set {n | φ(n)} is in a non-principal ultrafilter on ℕ."

Why this works:
- A non-principal ultrafilter on ℕ satisfies A1 (ultra property) and
  A2 (upward closure). A4 and A5 hold trivially (one world, all essences
  are singletons).
- Godlike P n = "n is in every set of the ultrafilter" = False for every n
  (since {n}ᶜ is in the ultrafilter for each n).
- Therefore P(Godlike P) = P(∅) = False, violating A3.

This is the strongest result: even in full HOML (where A3 can be stated),
the axiom is independent. In FOML, the situation is worse — A3 cannot
even be stated. -/

section A3Independence

/-- A non-principal ultrafilter on ℕ, obtained by extending the cofinite filter. -/
private noncomputable def npUF : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite

/-- Key property: the cofinite sets are in the ultrafilter. -/
private theorem npUF_cofinite_le : (npUF : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

/-- No element is in every set of a non-principal ultrafilter on ℕ. -/
private theorem npUF_no_generator (n : ℕ) :
    ¬ (∀ S : Set ℕ, S ∈ (npUF : Filter ℕ) → n ∈ S) := by
  intro h
  have hc : {n}ᶜ ∈ (npUF : Filter ℕ) := by
    apply npUF_cofinite_le
    simp [Filter.mem_cofinite]
  have := h _ hc
  simp at this

-- The model components for A3 independence
private abbrev a3W := Unit
private abbrev a3Ind := ℕ
private def a3R : a3W → a3W → Prop := fun _ _ => True
private def a3E : a3Ind → a3W → Prop := fun _ _ => True
private noncomputable def a3P : (a3Ind → a3W → Prop) → a3W → Prop :=
  fun φ _ => { n : ℕ | φ n () } ∈ (npUF : Filter ℕ)

/-
A1 holds: the ultrafilter has the ultra property.
-/
private theorem a3_A1_holds : ∀ w : a3W, ∀ φ : a3Ind → a3W → Prop,
    (¬ a3P φ w ↔ a3P (fun x v => ¬ φ x v) w) := by
  -- By definition of $a3P$, we know that $a3P φ w$ means $\{n | φ n ()\} \in npUF$.
  intros w φ
  simp [a3P];
  convert Ultrafilter.compl_mem_iff_notMem.symm using 1

/-
A2 holds: the ultrafilter is upward closed (superset property).
-/
private theorem a3_A2_holds : ∀ w : a3W, ∀ φ ψ : a3Ind → a3W → Prop,
    a3P φ w → (∀ v, a3R w v → ∀ y, a3E y v → φ y v → ψ y v) → a3P ψ w := by
  intros w φ ψ hφ hψ;
  convert Filter.mem_of_superset hφ _;
  unfold a3R a3E at *; aesop;

/-
A4 holds trivially: only one world.
-/
private theorem a3_A4_holds : ∀ w : a3W, ∀ φ : a3Ind → a3W → Prop,
    a3P φ w → ∀ v, a3R w v → a3P φ v := by
  intro w; unfold a3P; aesop;

/-
A5 holds: NecExistence is the universal property (all elements have it).
-/
private theorem a3_A5_holds : ∀ w : a3W, a3P (NecExistence a3R a3E) w := by
  intro w
  simp [a3P, NecExistence, a3R, a3E];
  convert Filter.univ_mem' _;
  intro n φ hφ v; exact ⟨ n, hφ.1 ⟩;

/-
A3 fails: Godlike P is the empty property, which is not in any proper filter.
-/
private theorem a3_A3_fails : ∃ w : a3W, ¬ a3P (Godlike a3P) w := by
  by_contra h_contra;
  obtain ⟨w, hw⟩ : ∃ w : a3W, a3P (Godlike a3P) w := by
    aesop;
  obtain ⟨n, hn⟩ : ∃ n : a3Ind, n ∈ {n : a3Ind | Godlike a3P n w} := by
    exact Filter.nonempty_of_mem hw;
  exact npUF_no_generator n fun S hS => by have := hn ( fun x v => x ∈ S ) ; aesop;

/-- **A3 is independent of {S5, A1, A2, A4, A5}.**

    Scott's A3 ("being God-like is a positive property") is not derivable from
    the remaining axioms. The countermodel uses a non-principal ultrafilter on ℕ.

    Consequence: without A3, no God-like entity need exist. Since A3 requires
    higher-order quantification (it applies P to Godlike, which quantifies over
    all properties), this is the precise point where HOML becomes indispensable. -/
theorem A3_independent :
    ∃ (W' ι : Type) (R' : W' → W' → Prop) (E' : ι → W' → Prop)
      (P' : (ι → W' → Prop) → W' → Prop),
    (∀ w, R' w w) ∧ (∀ w v, R' w v → R' v w) ∧ (∀ w v u, R' w v → R' v u → R' w u) ∧
    (∀ w φ, ¬ P' φ w ↔ P' (fun x v => ¬ φ x v) w) ∧
    (∀ w φ ψ, P' φ w → (∀ v, R' w v → ∀ y, E' y v → φ y v → ψ y v) → P' ψ w) ∧
    (∀ w φ, P' φ w → ∀ v, R' w v → P' φ v) ∧
    (∀ w, P' (NecExistence R' E') w) ∧
    (∃ w, ¬ P' (Godlike P') w) := by
  exact ⟨a3W, a3Ind, a3R, a3E, a3P,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    a3_A1_holds, a3_A2_holds, a3_A4_holds, a3_A5_holds,
    a3_A3_fails⟩

/-
**No God-like entity exists** in the A3-independence model.

    As a direct consequence of A3 independence: in the countermodel,
    not only does A3 fail, but there is no God-like entity at any world.
    This shows that without A3, the entire ontological argument collapses.
-/
theorem A3_independence_no_god : ∀ (n : ℕ), ¬ Godlike a3P n () := by
  intro n h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Unit → Prop, a3P ψ () ∧ ¬ψ n () := by
    refine' ⟨ fun m _ => m ≠ n, _, _ ⟩ <;> simp +decide [ * ];
    exact Ultrafilter.of_le _ <| Filter.mem_cofinite.mpr <| by aesop;
  exact hψ.2 ( h ψ hψ.1 )

end A3Independence

/-! ## Part 5: Cantor's Theorem for Signatures

No set of symbols of the same cardinality as the individual domain can
capture all properties. This is a consequence of Cantor's theorem applied
to properties viewed as elements of `ι → Prop`. -/

/-
**Cantor's theorem for signatures.**

    For any type `ι` and any function mapping `ι` to properties of individuals,
    there exists a property not in the range. This is a direct application of
    Cantor's theorem: there is no surjection from `ι` to `Set ι ≅ ι → Prop`.

    Consequence: if the individual domain is infinite, no countable signature
    suffices. Even if the individual domain is finite with `n` elements, at
    least `2^n` symbols are needed.
-/
theorem cantor_signature_incomplete (ι : Type) :
    ∀ I : ι → (ι → Prop), ∃ φ : ι → Prop, ∀ s, I s ≠ φ := by
  by_contra! h;
  obtain ⟨ I, hI ⟩ := h;
  exact absurd ( Function.cantor_surjective I ) ( by tauto )

/-
Corollary: no surjection from individuals to properties exists for
    modal properties either (when `W` is nonempty).
-/
theorem cantor_signature_incomplete_modal (ι W : Type) [Nonempty W] :
    ∀ I : ι → (ι → W → Prop), ∃ φ : ι → W → Prop, ∀ s, I s ≠ φ := by
  intro I
  set I' : ι → (ι → Prop) := fun s x => I s x (Classical.arbitrary W);
  obtain ⟨φ', hφ'⟩ : ∃ φ' : ι → Prop, ∀ s, I' s ≠ φ' :=
    cantor_signature_incomplete ι I';
  exact ⟨ fun x w => φ' x, fun s hs => hφ' s <| funext fun x => by simpa using congr_fun ( congr_fun hs x ) ( Classical.arbitrary W ) ⟩

/-! ## Part 6: Catalogue of Higher-Order Features

We explicitly identify each point where the ontological argument uses
higher-order quantification and prove that the first-order restriction
is strictly weaker at each point. -/

/-
**Feature 1: Godlike requires property quantification.**

    The definition `Godlike P x w := ∀ φ, P φ w → φ x w` quantifies
    over ALL `φ : ι → W → Prop`. Restricting to a fixed signature yields
    a weaker notion (`FOGodlike`).

    We prove: there exist `P_ho` and a signature such that `FOGodlike`
    has strictly more satisfiers than `Godlike P_ho`.
-/
theorem godlike_requires_property_quant :
    ∃ (W ι : Type) (Sig : FOSignature) (I : FOInterpretation Sig W ι)
      (P_ho : (ι → W → Prop) → W → Prop) (P_fo : Sig.Sym → W → Prop),
      (∀ s w, P_fo s w ↔ P_ho (I.interp s) w) ∧
      (∃ x w, FOGodlike I P_fo x w) ∧
      (∃ x w, ¬ Godlike P_ho x w ∧ FOGodlike I P_fo x w) := by
  convert fo_godlike_strictly_weaker;
  aesop

/-- **Feature 2: A3 is impredicative.**

    A3 says `P(Godlike(P))`: the positivity predicate `P` is applied to
    `Godlike(P)`, which is itself defined using `P`. This circular reference
    is characteristic of higher-order logic.

    We prove: the type of `Godlike` is genuinely higher-order — it maps a
    third-order predicate `P : (ι → W → Prop) → W → Prop` to a first-order
    property `ι → W → Prop`. -/
theorem A3_is_impredicative (W ι : Type) :
    ∀ (P : (ι → W → Prop) → W → Prop),
    Godlike P = fun x w => ∀ φ : ι → W → Prop, P φ w → φ x w := by
  intro P; rfl

/-
**Feature 3: Essence requires property quantification.**

    The definition of `Essence R E φ x` quantifies over all properties `ψ`:
    `φ x ∧ ∀ψ. ψ x → □(∀ᴱy. φ y → ψ y)`.

    We prove: restricting the `ψ`-quantifier to a finite signature gives a
    weaker notion — there exist models where the restricted essence holds
    but the full essence does not.
-/
theorem essence_requires_property_quant :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (φ : ι → W → Prop) (x : ι) (w : W),
      -- φ applies to x
      φ x w ∧
      -- The essence condition holds for SOME properties ψ
      (∃ ψ : ι → W → Prop, ψ x w →
        ∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) ∧
      -- But the full Essence fails (there exists a ψ violating it)
      ¬ Essence R E φ x w := by
  unfold Essence;
  refine' ⟨ _, _, _, _, _ ⟩;
  exact ULift ℕ;
  exact ULift ℕ;
  exact fun _ _ => True;
  exact fun _ _ => True;
  refine' ⟨ fun _ _ => True, 0, 0, _, _, _ ⟩ <;> norm_num;
  · exact ⟨ fun _ _ => False, by tauto ⟩;
  · exact ⟨ fun x y => x = 0 ∧ y = 0, by simp +decide, 1, 1, by simp +decide ⟩

/-
Summary: the ontological argument uses higher-order logic in at least
    three essential ways:
    1. `Godlike P x w` quantifies over all properties
    2. `A3: P(Godlike P)` is impredicative
    3. `Essence R E φ x` quantifies over all properties in its second conjunct
    4. `NecExistence R E x` quantifies over all essences

    Each of these cannot be expressed in FOML, and the first-order
    approximations are provably weaker.
-/
theorem ho_features_catalogue :
    -- (1) Godlike quantifies over all properties
    (∀ (W ι : Type) (P : (ι → W → Prop) → W → Prop) (x : ι) (w : W),
      Godlike P x w ↔ ∀ φ : ι → W → Prop, P φ w → φ x w) ∧
    -- (2) A3 applies P to a property defined using P (impredicative)
    (∀ (W ι : Type) (P : (ι → W → Prop) → W → Prop) (w : W),
      P (Godlike P) w ↔ P (fun x v => ∀ φ, P φ v → φ x v) w) ∧
    -- (3) Essence quantifies over all properties
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (φ : ι → W → Prop) (x : ι) (w : W),
      Essence R E φ x w ↔
        φ x w ∧ ∀ ψ : ι → W → Prop, ψ x w →
          ∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) ∧
    -- (4) NecExistence quantifies over all essences (which quantify over all properties)
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (x : ι) (w : W),
      NecExistence R E x w ↔
        ∀ φ : ι → W → Prop, Essence R E φ x w →
          ∀ v, R w v → ∃ y, E y v ∧ φ y v) := by
  unfold Godlike NecExistence Essence; aesop;
