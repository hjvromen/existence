/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.ScottVariant

/-!
# A one-sided reading of Anderson's emendation

This file formalizes a **one-sided** reading of C. Anthony Anderson's (1990)
emendation of Gödel's argument. It is *not* Anderson's system: Anderson defines a
God-like being as one that has essentially **all and only** the positive
properties, `G*(x) ↔ ∀φ. P(φ) ↔ □φ(x)`, and uses a matching notion of essence.
That system is formalized in `Anderson1990.lean` (`Anderson1990Axioms`), where it
proves the necessary existence of a God-like being without modal collapse.

The reading kept here retains only the "all" half, `G(x) ≡ □(∀φ. P(φ) → φ(x))`,
together with Anderson's weakened A1, `P(φ) → ¬P(¬φ)`. On this reading T2, and
hence T3, need Scott's full biconditional A1, and with it modal collapse returns.
That is a fact about the one-sided reading, not about Anderson's argument.

## Main Results

- **T1**: Positive properties are possibly exemplified (uses only weak A1). ✓
- **Coro**: An Anderson-Godlike entity possibly exists. ✓
- **Godlike → □Godlike**: Anderson-Godlike implies Scott-Godlike (by reflexivity). ✓
- **□G(x) → □□G(x)**: Anderson-Godlike is necessarily necessary (S5 property). ✓
- **T2 (with full A1)**: Anderson's Godlike is an essence under Scott's full A1.
- **T3 (with full A1)**: □(∃ᴱx. G x) under Scott's full A1.
- **Modal Collapse (with full A1)**: Modal collapse follows from full A1.
- **Consistency**: Anderson's axioms are satisfiable.

## Historical Note

Anderson's own definition is `G*(x) ↔ ∀φ. P(φ) ↔ □φ(x)`: x has essentially all
and only the positive properties (Anderson 1990; Hazen 1998, pp. 371–372). It is
neither the one-sided definition of this file nor the non-modal biconditional
`∀φ. P(φ) ↔ φ(x)` sometimes attributed to him. See `Anderson1990.lean`.

## References

- Anderson, C. A. (1990). "Some emendations of Gödel's ontological proof."
  *Faith and Philosophy*, 7(3), 291–303.
- Benzmüller, C. & Scott, D. (2025). "Notes on Gödel's and Scott's variants of
  the ontological argument." *Monatshefte für Mathematik*.
- Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer.
-/

open Modal

/-! ## Definitions -/

/-- **Anderson's God-like (1990)**: An entity x is God-like if it *necessarily* has
    all positive properties. This wraps Scott's `Godlike` in a necessity operator (□):

    G(x) := □(∀φ. P(φ) → φ(x))

    In the shallow modal embedding, □φ at world w means φ holds at all worlds v
    accessible from w. So `AndersonGodlike R P x w` means: for all v with R(w,v),
    for all φ, P(φ) at v implies φ(x) at v.

    Key differences from Scott's Godlike:
    - **Scott**: G(x) := ∀φ. P(φ) → φ(x)  (current world only)
    - **Anderson**: G(x) := □(∀φ. P(φ) → φ(x))  (all accessible worlds)

    In S5, by reflexivity, Anderson-Godlike implies Scott-Godlike.
    In S5, by □ → □□, Anderson-Godlike is necessarily Anderson-Godlike. -/
def AndersonGodlike {W ι : Type} (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : ι → W → Prop :=
  fun x w => ∀ v, R w v → ∀ φ : ι → W → Prop, P φ v → φ x v

/-- **Anderson's Essence (1990)**: φ is an essence of x if φ applies to x and
    necessarily, every property ψ of x necessarily entails that any y with φ also has ψ:

    Ess_A(φ, x) := φ(x) ∧ □(∀ψ. ψ(x) → □∀y. φ(y) → ψ(y))

    This differs from Scott's `Essence` in three ways:
    1. The property quantifier ∀ψ and the test ψ(x) live inside □, so they are
       evaluated at accessible worlds rather than the current world.
    2. There is a double necessity: □(… → □…).
    3. No existence predicate E appears — Anderson works in standard (non-free) logic.

    In the shallow embedding, the outer □ introduces world v (accessible from w) and
    the inner □ introduces world u (accessible from v). -/
def AndersonEssence {W ι : Type} (R : W → W → Prop)
    (φ : ι → W → Prop) (x : ι) : W → Prop :=
  fun w => φ x w ∧ ∀ v, R w v → ∀ ψ : ι → W → Prop, ψ x v →
    ∀ u, R v u → ∀ y, φ y u → ψ y u

/-- **Anderson's Necessary Existence**: x necessarily exists if every
    Anderson-essence of x is necessarily exemplified.

    NE_A(x) := ∀φ. Ess_A(φ, x) → □∃y. φ(y)

    This uses `AndersonEssence` (not Scott's `Essence`) and the conclusion
    is possibilist (no existence predicate E). -/
def AndersonNecExistence {W ι : Type} (R : W → W → Prop) : ι → W → Prop :=
  fun x w => ∀ φ : ι → W → Prop, AndersonEssence R φ x w →
    ∀ v, R w v → ∃ y, φ y v

/-! ## Anderson's Axiom System -/

/-- **Anderson's axiom system** (1990). Differs from Scott's in:
    - A1 is weakened: `¬(P(φ) ∧ P(¬φ))` instead of `¬P(φ) ↔ P(¬φ)`
    - A3 uses the necessitated God-like definition `□(∀φ. P(φ) → φ(x))`
    - A2, A4, A5 are the same as Scott's -/
structure AndersonOneSidedAxioms (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Anderson's A1**: No property and its negation are both positive.
      This is weaker than Scott's biconditional `¬P(φ) ↔ P(¬φ)`. -/
  A1 : ∀ w : W, ∀ φ : ι → W → Prop, ¬(P φ w ∧ P (fun x v => ¬ φ x v) w)
  /-- **A2**: Positive properties are closed under necessary entailment (same as Scott). -/
  A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  /-- **A3**: Anderson's God-like (necessitated) is a positive property. -/
  A3 : ∀ w : W, P (AndersonGodlike R P) w
  /-- **A4**: Positive properties are necessarily positive (same as Scott). -/
  A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v
  /-- **A5**: Necessary existence is a positive property (same as Scott). -/
  A5 : ∀ w : W, P (NecExistence R E) w

/-- **One-sided axiom system with Anderson's Essence** using Anderson's own Essence and
    NecExistence definitions. The only difference from `AndersonOneSidedAxioms` is A5,
    which refers to `AndersonNecExistence` instead of Scott's `NecExistence`. -/
structure AndersonOneSidedPossibilistAxioms (W : Type) (ι : Type) (R : W → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- **Anderson's A1**: No property and its negation are both positive. -/
  A1 : ∀ w : W, ∀ φ : ι → W → Prop, ¬(P φ w ∧ P (fun x v => ¬ φ x v) w)
  /-- **A2**: Positive properties are closed under necessary entailment
      (possibilist version — no E, matching Anderson's non-free logic). -/
  A2 : ∀ w : W, ∀ φ ψ : ι → W → Prop,
    P φ w → (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w
  /-- **A3**: Anderson's God-like (necessitated) is a positive property. -/
  A3 : ∀ w : W, P (AndersonGodlike R P) w
  /-- **A4**: Positive properties are necessarily positive. -/
  A4 : ∀ w : W, ∀ φ : ι → W → Prop, P φ w → ∀ v, R w v → P φ v
  /-- **A5**: Anderson's necessary existence is a positive property. -/
  A5 : ∀ w : W, P (AndersonNecExistence R) w

/-! ## Basic Properties -/

/-- **Anderson-Godlike implies Scott-Godlike**: By reflexivity, if an entity
    necessarily has all positive properties, it has them at the current world.
    This is constructive. -/
theorem AndersonGodlike_implies_Godlike {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_refl : ∀ w : W, R w w)
    (x : ι) (w : W) :
    AndersonGodlike R P x w → Godlike P x w :=
  fun hAG φ hP => hAG w (R_refl w) φ hP

/-- **Anderson-Godlike is necessarily Anderson-Godlike** (S5 property):
    If G(x) holds at w, then G(x) holds at all accessible worlds.
    This follows from the S5 property □φ → □□φ (transitivity of R).
    This is constructive. -/
theorem AndersonGodlike_necessary {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u)
    (x : ι) (w : W) :
    AndersonGodlike R P x w → ∀ v, R w v → AndersonGodlike R P x v :=
  fun hAG v hv u hu => hAG u (R_trans w v u hv hu)

/-! ## Theorems -/

/-
**Theorem T1 (Anderson)**: Positive properties are possibly exemplified.

The proof only uses the direction `P(φ) → ¬P(¬φ)` from A1, which follows from
Anderson's weaker conjunction form. Hence the proof works with Anderson's A1.
-/
theorem Anderson_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  by_contra h;
  -- By assumption, there exists a world $w$ and a property $\varphi$ such that $P \varphi w$ but $\varphi$ is not exemplified in any accessible world.
  obtain ⟨w, φ, hP, h_not_exemplified⟩ : ∃ w : W, ∃ φ : ι → W → Prop, P φ w ∧ ∀ v, R w v → ∀ x, E x v → ¬φ x v := by
    push_neg at h; exact h;
  -- By A2, since P φ w and φ entails ¬φ (vacuously — actually φ entails ⊥ via the assumption), we get P(¬φ) w.
  have hP_neg : P (fun _ _ => False) w := by
    exact AA.A2 w φ _ hP fun v hv x hx hx' => False.elim <| h_not_exemplified v hv x hx hx';
  have := AA.A1 w ( fun _ _ => False ) ; simp_all +decide ;
  have := AA.A2 w ( fun _ _ => False ) ( fun _ _ => True ) ; simp_all +decide ;

/-
**Corollary (Anderson)**: An Anderson-God-like entity possibly exists.
-/
theorem Anderson_Coro {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ AndersonGodlike R P x v := by
  intro w
  exact Anderson_T1 AA w (AndersonGodlike R P) (AA.A3 w)

/-! ## T2 and T3 under Scott's Full A1

Anderson's proof of T2 (Godlike is an essence) requires deriving `P(ψ)` from `ψ(x)`
for a Godlike entity x. This step uses the *contrapositive* of A1: if ¬P(ψ), then
P(¬ψ), hence ¬ψ(x) by Godlike, contradicting ψ(x). This contrapositive direction
is precisely what Anderson's weak A1 (`P(φ) → ¬P(¬φ)`) does *not* provide —
it requires Scott's full biconditional `¬P(φ) ↔ P(¬φ)`.

Below we prove T2 and T3 under the additional hypothesis of Scott's full A1.
This shows the logical structure is sound, but the full A1 also brings back
modal collapse (see the Modal Collapse section below). -/

/-
**Theorem T2 (with full A1)**: Anderson's God-like is an essence of any
    Anderson-God-like entity, assuming Scott's full biconditional A1.

    The proof proceeds as follows: given `ψ(x)` at world w and G(x) (hence
    Godlike(x) at w by reflexivity), we derive P(ψ) at w via contraposition
    of A1 (if ¬P(ψ) then P(¬ψ), then ¬ψ(x), contradiction). Then A4 gives
    P(ψ) at all accessible worlds, and any Anderson-Godlike entity y at v
    (being Godlike at v) satisfies ψ.
-/
theorem Anderson_T2 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ w : W, ∀ x : ι,
    AndersonGodlike R P x w → Essence R E (AndersonGodlike R P) x w := by
  have := AA.R_refl;
  intro w x hx;
  have h_essence : ∀ ψ : ι → W → Prop, ψ x w → P ψ w := by
    intros ψ hψxw
    by_contra hψneg;
    exact absurd ( hx w ( this w ) ( fun x v => ¬ψ x v ) ( hA1_full w ψ |>.1 hψneg ) ) ( by tauto );
  exact ⟨ hx, fun ψ hψ v hv y hy hy' => by have := AA.A4 w ψ ( h_essence ψ hψ ) v hv; exact (by
  exact hy' v ( by tauto ) ψ this) ⟩

/-
**Theorem T3 (with full A1, Main Theorem)**: Necessarily, an Anderson-God-like
    entity exists, assuming Scott's full biconditional A1.
-/
theorem Anderson_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ AndersonGodlike R P x v := by
  intro w v hv;
  obtain ⟨ v₀, hv₀ ⟩ := Anderson_Coro AA w;
  -- By NecExistence with the essence, for any v accessible from v₀, ∃y with AndersonGodlike.
  obtain ⟨x₀, hx₀⟩ := hv₀.right
  have hNec : NecExistence R E x₀ v₀ := by
    have hNec : P (NecExistence R E) v₀ := by
      exact AA.A5 v₀;
    have hNec : ∀ ψ : ι → W → Prop, ψ x₀ v₀ → P ψ v₀ := by
      intros ψ hψ
      by_contra hψ_neg;
      have := hx₀.2 v₀ ( AA.R_refl v₀ ) ( fun x v => ¬ψ x v ) ; simp_all +decide ;
    exact hx₀.2 v₀ (AA.R_refl v₀) (NecExistence R E) (AA.A5 v₀);
  have hRoy : Essence R E (AndersonGodlike R P) x₀ v₀ := by
    apply Anderson_T2 AA hA1_full v₀ x₀ hx₀.right;
  have := AA.R_symm _ _ hv₀.1; have := AA.R_trans _ _ _ this hv; aesop;

/-! ## Modal Collapse

Anderson's emendation was intended to avoid modal collapse. The key question is
whether the necessitated Godlike definition, combined with his axioms, still
entails `φ → □φ` for arbitrary propositions.

**With full A1**: Modal collapse still follows. The proof is essentially the same
as Scott's: given `φ(w)`, encode it as a property `ψ(x,u) := φ(u)`, derive
`P(ψ)` using full A1 + Godlike (from T3), transport to v via A4, and apply
Godlike at v.

**With weak A1**: The step `ψ(x) → P(ψ)` is blocked, since weak A1 does not
provide the contrapositive `¬P(ψ) → P(¬ψ)`. This is precisely the mechanism
by which Anderson intended to avoid modal collapse. However, as shown above,
this same blockage also prevents proving T2 and T3. -/

/-
**Modal Collapse (with full A1)**: Despite the necessitated Godlike definition,
    modal collapse still follows when Scott's full biconditional A1 is assumed.
-/
theorem Anderson_ModalCollapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  have := @Anderson_T3 W ι R E P AA hA1_full;
  cases AA;
  rename_i hR h1 h2 h3 h4 h5 h6 h7;
  contrapose! h3;
  obtain ⟨ φ, w, hw, v, hv, hv' ⟩ := h3;
  specialize hA1_full v ( fun _ _ => φ ‹_› ) ; simp_all +decide [ AndersonGodlike ];
  exfalso
  obtain ⟨g', _, hg'⟩ := this v v (hR v)
  have hnotP : ¬P (fun x x_1 => φ x_1) v := fun hp => hv' (hg' v (hR v) _ hp)
  have hPneg := hA1_full.mp hnotP
  obtain ⟨g, _, hg⟩ := this w w (hR w)
  exact absurd hw (hg w (hR w) _ (h6 v _ hPneg w (h1 w v hv)))

/-! ## Relationship to Scott's System -/

/-- **Scott implies Anderson A1**: Scott's A1 (biconditional) implies
    Anderson's A1 (conjunction). -/
theorem Scott_implies_Anderson_A1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop, ¬(P φ w ∧ P (fun x v => ¬ φ x v) w) :=
  fun w φ ⟨hP, hPneg⟩ => (SA.A1 w φ).mpr hPneg hP

/-! ## Consistency -/

/-- **Consistency**: Anderson's axiom system is satisfiable.
    The model has one world and one individual; positivity is truth of that
    individual. The proof is constructive. -/
theorem AndersonOneSidedAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ AndersonOneSidedAxioms W ι R E P := by
  refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _ h
    exact h.2 h.1
  · intro w _ _ h hent
    exact hent w trivial () trivial h
  · intro w v _ φ h
    exact h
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

/-! ## Discussion: Biconditional vs. Necessitated Godlike

### Fitting's Biconditional Interpretation

Some authors, notably Fitting (2002), interpret Anderson's Godlike using a
biconditional: `G(x) ≡ ∀φ. P(φ) ↔ φ(x)`. This different definition has
importantly different properties:

1. **A1 Recovery**: The biconditional directly gives `φ(x) → P(φ)` (backward
   direction), allowing recovery of Scott's full A1 from any Godlike entity.
2. **T2 with weak A1**: The backward direction makes T2 provable even with
   Anderson's weak A1.
3. **Monotheism**: Two biconditional-Godlike entities at the same world share
   all properties (by transitivity of ↔).
4. **Modal Collapse**: Follows immediately from A1 recovery + T3.

### The one-sided reading (this file)

The definition `G(x) ≡ □(∀φ. P(φ) → φ(x))` keeps only the forward direction of
Anderson's `G*`. It does not allow deriving `P(φ)` from `□φ(x)`, and T2 needs that
step. With Anderson's own `G*` (all *and only* the positive properties) the step is
available, and T2 and T3 hold without collapse: see `Anderson1990.lean`. -/

/-! ## One-sided reading with Anderson's essence

The theorems above use Scott's `Essence` (imported from `ScottVariant.lean`).
Below we reprove the key results using Anderson's own `AndersonEssence` and
`AndersonNecExistence`, together with the possibilist `AndersonOneSidedPossibilistAxioms`
that drops the existence predicate E from A2 and A5.

This is still the one-sided reading: the God-like predicate keeps only the
"all" half of Anderson's definition. -/

/-
**T1 (one-sided, Anderson's essence)**: Positive properties are possibly exemplified.
    Uses only Anderson's weak A1. Possibilist quantification (no E).
-/
theorem Anderson_T1_oneSided {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AF : AndersonOneSidedPossibilistAxioms W ι R P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ∃ v, R w v ∧ ∃ x, φ x v := by
  obtain ⟨ R_refl, R_symm, R_trans, A1, A2, A3, A4, A5 ⟩ := AF;
  intro w φ hP
  by_contra h
  push_neg at h
  have hPbot : P (fun (_ : ι) (_ : W) => False) w :=
    A2 w φ _ hP (fun v hv y hy => absurd hy (h v hv y))
  have hPnegBot : P (fun (_ : ι) (_ : W) => ¬False) w :=
    A2 w _ _ hPbot (fun _ _ _ hf => hf.elim)
  exact A1 w (fun _ _ => False) ⟨hPbot, hPnegBot⟩

/-- **Corollary (one-sided, Anderson's essence)**: An Anderson-Godlike entity possibly exists. -/
theorem Anderson_Coro_oneSided {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AF : AndersonOneSidedPossibilistAxioms W ι R P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, AndersonGodlike R P x v := by
  intro w
  exact Anderson_T1_oneSided AF w (AndersonGodlike R P) (AF.A3 w)

/-
**T2 (one-sided, with full A1)**: Anderson's Godlike is an Anderson-essence of
    any Anderson-Godlike entity, using Anderson's own `AndersonEssence`.

    The proof: given `ψ(x)` at world v (with R w v) and G(x) at w, we derive P(ψ)
    at v via contraposition of full A1: if ¬P(ψ) at v then P(¬ψ) at v, then
    by Anderson-Godlike ¬ψ(x) at v, contradicting ψ(x). Then A4 transports P(ψ)
    to u, and Anderson-Godlike of y at u (by reflexivity) gives ψ(y) at u.
-/
theorem Anderson_T2_oneSided {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AF : AndersonOneSidedPossibilistAxioms W ι R P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ w : W, ∀ x : ι,
    AndersonGodlike R P x w → AndersonEssence R (AndersonGodlike R P) x w := by
  intros w x hx
  constructor
  exact hx w (AF.R_refl w) (AndersonGodlike R P) (AF.A3 w);
  -- By contradiction, assume ¬ψ y u.
  by_contra h_contra;
  obtain ⟨v, hv₁, ψ, hv₂, u, hu₁, y, hy₁, hy₂⟩ : ∃ v, R w v ∧ ∃ ψ : ι → W → Prop, ψ x v ∧ ∃ u, R v u ∧ ∃ y, AndersonGodlike R P y u ∧ ¬ψ y u := by
    push_neg at h_contra; exact h_contra
  -- By contradiction, assume ¬P ψ v.
  by_cases hPψv : P ψ v;
  · have hPψu : P ψ u := by
      exact AF.A4 v ψ hPψv u hu₁;
    exact hy₂ ( hy₁ u ( AF.R_refl u ) ψ hPψu );
  · have := hA1_full v ψ; simp_all +decide [ AndersonGodlike ] ;
    exact absurd hv₂ (hx v hv₁ _ hPψv)

/-
**T3 (one-sided, with full A1)**: Necessarily, an Anderson-Godlike entity exists.
    Uses Anderson's own `AndersonEssence` and `AndersonNecExistence`.
-/
theorem Anderson_T3_oneSided {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AF : AndersonOneSidedPossibilistAxioms W ι R P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ w : W, ∀ v, R w v → ∃ x, AndersonGodlike R P x v := by
  intro w v hv;
  obtain ⟨ v₀, hv₀ ⟩ := Anderson_Coro_oneSided AF w;
  obtain ⟨ x, hx ⟩ := hv₀.2;
  -- From x₀ being Anderson-Godlike at v₀, it has all positive properties at v₀ (by reflexivity). In particular, A5 gives P(AndersonNecExistence R) v₀, so AndersonNecExistence R x₀ v₀.
  have hAndersonNecExistence : AndersonNecExistence R x v₀ := by
    have hAndersonNecExistence : P (AndersonNecExistence R) v₀ := by
      exact AF.A5 v₀;
    exact hx v₀ ( AF.R_refl v₀ ) _ hAndersonNecExistence;
  obtain ⟨ y, hy ⟩ := hAndersonNecExistence ( AndersonGodlike R P ) ( Anderson_T2_oneSided AF hA1_full v₀ x hx ) v ( AF.R_symm _ _ hv₀.1 |> fun h => AF.R_trans _ _ _ h hv );
  use y

/-
**Modal Collapse (one-sided, with full A1)**: Despite Anderson's modifications,
    modal collapse still follows when full A1 is assumed. Uses Anderson's own
    definitions throughout.
-/
theorem Anderson_ModalCollapse_oneSided {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AF : AndersonOneSidedPossibilistAxioms W ι R P)
    (hA1_full : ∀ w : W, ∀ φ : ι → W → Prop, ¬ P φ w ↔ P (fun x v => ¬ φ x v) w) :
    ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v := by
  intros φ w hw v hv
  by_contra h_contra;
  -- From Anderson_T3_oneSided, at w there exists x with AndersonGodlike R P x w.
  obtain ⟨x, hx⟩ : ∃ x, AndersonGodlike R P x w := by
    exact Anderson_T3_oneSided AF hA1_full w w ( AF.R_refl w );
  -- Define ψ := fun _ u => φ u. We need P ψ w.
  set ψ : ι → W → Prop := fun _ u => φ u
  have hPψw : P ψ w := by
    by_cases hPψw : P ψ w <;> simp_all +decide [ AndersonGodlike ];
    specialize hx w (AF.R_refl w) (fun x v => ¬ψ x v) hPψw; aesop;
  -- By Anderson_T3_oneSided, at v there exists y with AndersonGodlike R P y v.
  obtain ⟨y, hy⟩ : ∃ y, AndersonGodlike R P y v := by
    exact Anderson_T3_oneSided AF hA1_full w v hv;
  exact h_contra ( hy v ( AF.R_refl v ) ψ ( AF.A4 w ψ hPψw v hv ) )

/-
**Consistency (one-sided, Anderson's essence)**: Anderson's faithful axiom system is satisfiable.
-/
theorem AndersonOneSidedPossibilistAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ AndersonOneSidedPossibilistAxioms W ι R P := by
  refine ⟨Unit, Unit, fun _ _ => True, fun φ w => φ () w, ⟨()⟩, ⟨()⟩,
    fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _ h
    exact h.2 h.1
  · intro w _ _ h hent
    exact hent w trivial () h
  · intro w v _ φ h
    exact h
  · intro w _ h v _
    cases v
    cases w
    exact h
  · intro w
    show AndersonNecExistence (fun _ _ => True) () w
    intro _ hφ v _
    cases v
    cases w
    obtain ⟨h1, _⟩ := hφ
    exact ⟨(), h1⟩