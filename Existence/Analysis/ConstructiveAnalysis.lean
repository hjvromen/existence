import Existence.Variants.GoedelVariant
import Existence.Variants.PrussVariant
import Existence.Variants.AndersonVariant

/-!
# Constructive Analysis of the Ontological Arguments

**Step 3.3j**: Interaction with Type-Theoretic Foundations.

This file investigates which results of the formalized ontological arguments hold
in **constructive** type theory — i.e., without the law of excluded middle (LEM)
or the axiom of choice (`Classical.choice`). In Lean 4's shallow embedding of
modal logic, classical reasoning enters primarily through `by_contra`, `by_cases`,
`Classical.em`, and tactics that invoke them.

## Summary of Findings

### Results that hold constructively

The following results can be proved using only `propext` and `Quot.sound` — no
`Classical.choice`:

| Result | File | Why constructive |
|--------|------|-----------------|
| S5 axiom schemes (M, B, 4, 5) | `ModalLogic.lean` | Pure ∀/∃ reasoning over accessibility |
| `empty_essence_lemma` | `GoedelVariant.lean` | Vacuous truth (False → anything) |
| `NecEx_absurd` | `GoedelVariant.lean` | Derives ⊥ from hypothesis |
| `Goedel_inconsistent` | `GoedelVariant.lean` | Derives ⊥ from axiom system |
| `NegBot` | `ScottVariant.lean` | Derives ⊥ from P(⊥) |
| `PosTop` | `ScottVariant.lean` | From NegBot via A1 |
| `ScottAxioms_consistent` | `ScottVariant.lean` | One-world model |
| `PrussAxioms_consistent` | `PrussVariant.lean` | One-world model |
| `Pruss_L3` (NE → □NE) | `PrussVariant.lean` | Just S4 transitivity |
| `EssHas_invariant_S5` | `PrussVariant.lean` | S5 frame properties |
| `EssHas_entails_EssEssHas` | `PrussVariant.lean` | Transitivity |
| `Pruss_no_modal_collapse` | `PrussVariant.lean` | Explicit countermodel |
| `AndersonOneSidedAxioms_consistent` | `AndersonVariant.lean` | One-world model |
| `AndersonGodlike_implies_Godlike` | `AndersonVariant.lean` | Reflexivity of R |
| `AndersonGodlike_necessary` | `AndersonVariant.lean` | Transitivity of R |
| `Scott_implies_Anderson_A1` | `AndersonVariant.lean` | Direct from A1 biconditional |
| `T1` (double-negation form) | This file | ¬¬∃ from ¬∃ → contradiction |
| `Pruss_L1` (double-negation form) | This file | ¬¬Compossible from contradiction |

### Results for which we only have a classical proof

| Result | File | Classical ingredient |
|--------|------|---------------------|
| `T1` (positive → possibly exemplified) | `ScottVariant.lean` | Proof by contradiction extracts ∃ from ¬¬∃ |
| `T2` (God-like is an essence) | `ScottVariant.lean` | `by_contra` for entailment |
| `T3` (□∃ᴱx. G x) | `ScottVariant.lean` | Depends on T1, T2 |
| `ModalCollapse` | `ScottVariant.lean` | `by_contra` |
| `Monotheism` (Scott) | `ScottVariant.lean` | `by_cases` on P φ |
| `ultra` | `AdditionalResults.lean` | `by_cases` on P φ |
| `intersection_closure` | `AdditionalResults.lean` | Uses T1, Godlike |
| `Pruss_L1` (compossibility) | `PrussVariant.lean` | `by_contra` extracts ∃ from ¬¬∃ |
| `Anderson_T1` | `AndersonVariant.lean` | Proof by contradiction |
| `Anderson_T2` (with full A1) | `AndersonVariant.lean` | Needs full A1 + by_contra |
| `Anderson_T3` (with full A1) | `AndersonVariant.lean` | Depends on T2 |
| `Anderson_ModalCollapse` (with full A1) | `AndersonVariant.lean` | Depends on T3 |

### Key Insight

The **negative** results (inconsistency of Gödel's axioms, consistency in one-world models,
countermodels to modal collapse, absurdity of ⊥ being positive) are constructive. The
**positive** existence results (possible exemplification of positive properties, existence
of God-like entities, modal collapse) were proved only classically — the proofs rely on the
contrapositive of A1 or on proof by contradiction to convert "not impossible" into
"possible."

**Anderson's T2**: Anderson (1990) defines God-like as `G*(x) ↔ ∀φ. P(φ) ↔ □φ(x)`.
With this definition, T2 is constructive (`anderson1990_T2` in `Anderson1990.lean`).
The table above is about the *one-sided reading* `G(x) := □(∀φ. P(φ) → φ(x))`, which
is not Anderson's definition. There, T2 needs full A1 (Scott's biconditional) to derive
`P(ψ)` from `ψ(x)`, and our proof is classical. The basic properties of this reading
(`AndersonGodlike_implies_Godlike`, `AndersonGodlike_necessary`) are constructive.

The systems that have the possibility of the being as a premise (Anselm, Malcolm,
Hartshorne, Plantinga, Spinoza, Descartes) prove its existence constructively. The
systems that derive this possibility, such as Scott's, do so classically here. For
Scott's T1 and T3, classical logic cannot be avoided (Section 10). For the other
results, failing to find a constructive proof is not a proof that there is none.

## Verification

Each constructive re-proof below is followed by `#print axioms` confirming that only
`propext` and `Quot.sound` appear (no `Classical.choice`).
-/

open Modal

/-! ## Section 1: Constructive Re-proofs of Modal Logic Infrastructure

The S5 axiom schemes are purely constructive — they follow directly from
reflexivity, symmetry, and transitivity of the accessibility relation. -/

/-- Axiom M (reflexivity / T axiom): □φ → φ. Constructive. -/
theorem constructive_axiom_M (F : S5Frame) :
    ∀ (φ : F.W → Prop) (w : F.W), Modal.box F.R φ w → φ w :=
  fun _ w h => h w (F.R_refl w)

#print axioms constructive_axiom_M
-- Expected: does not depend on any axioms

/-- Axiom B (symmetry): φ → □◇φ. Constructive. -/
theorem constructive_axiom_B (F : S5Frame) :
    ∀ (φ : F.W → Prop) (w : F.W),
    φ w → Modal.box F.R (Modal.dia F.R φ) w :=
  fun _ w hw _ hv => ⟨w, F.R_symm _ _ hv, hw⟩

#print axioms constructive_axiom_B
-- Expected: does not depend on any axioms

/-- Axiom 4 (transitivity): □φ → □□φ. Constructive. -/
theorem constructive_axiom_4 (F : S5Frame) :
    ∀ (φ : F.W → Prop) (w : F.W),
    Modal.box F.R φ w → Modal.box F.R (Modal.box F.R φ) w :=
  fun _ _ hφ _ hv u hu => hφ u (F.R_trans _ _ _ hv hu)

#print axioms constructive_axiom_4
-- Expected: does not depend on any axioms

/-- Axiom 5: ◇φ → □◇φ. Constructive. -/
theorem constructive_axiom_5 (F : S5Frame) :
    ∀ (φ : F.W → Prop) (w : F.W),
    Modal.dia F.R φ w → Modal.box F.R (Modal.dia F.R φ) w :=
  fun _ _ ⟨v, hv₁, hv₂⟩ _ hu => ⟨v, F.R_trans _ _ _ (F.R_symm _ _ hu) hv₁, hv₂⟩

#print axioms constructive_axiom_5
-- Expected: does not depend on any axioms

/-! ## Section 2: Constructive Re-proofs of Gödel's Inconsistency

Gödel's inconsistency proof is entirely constructive: it derives `False` from
the axioms, which requires no excluded middle. -/

/-- The empty essence lemma: `λx.⊥` is a Gödel-essence of every entity.
    Constructive (vacuous implication). -/
theorem constructive_empty_essence {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (x : ι) (w : W) :
    GoedelEssence R E (fun (_ : ι) (_ : W) => False) x w :=
  fun _ _ _ _ _ _ h => absurd h id

#print axioms constructive_empty_essence
-- Expected: does not depend on any axioms

/-- NecEx is absurd under Gödel's definition. Constructive. -/
theorem constructive_NecEx_absurd {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (R_refl : ∀ w : W, R w w) (x : ι) (w : W) :
    GoedelNecExistence R E x w → False := by
  intro h
  have h_ess := constructive_empty_essence R E x w
  obtain ⟨y, _, hf⟩ := h _ h_ess w (R_refl w)
  exact hf

#print axioms constructive_NecEx_absurd
-- Expected: does not depend on any axioms

/-- Gödel's 1970 axioms are inconsistent. Constructive proof.

    The proof derives `False` without using excluded middle:
    1. `NE x w → False` for all x, w (from empty essence + reflexivity)
    2. By Ax4 (entailment closure), `P(⊥)` follows from `P(NE)` and `NE → ⊥`
    3. From `P(⊥)`, by Ax4 again (⊥ → ¬⊥ vacuously), `P(¬⊥)` follows
    4. By Ax2a, `P(¬⊥) → ¬P(⊥)`, giving `¬P(⊥)`, contradicting step 2. -/
theorem constructive_Goedel_inconsistent {W : Type} {ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (GA : GoedelAxioms W ι R E P) (w : W) : False := by
  -- Step 1: P(NE) by Ax3
  have hPNE := GA.Ax3 w
  -- Step 2: P(⊥) from P(NE) and NE → ⊥ via Ax4
  have hPbot : P (fun (_ : ι) (_ : W) => False) w :=
    GA.Ax4 w _ _ hPNE (fun v _ y _ hy =>
      absurd (constructive_NecEx_absurd GA.R_refl y v hy) id)
  -- Step 3: P(¬⊥) from P(⊥) and ⊥ → ¬⊥ via Ax4
  have hPnegBot : P (fun (_ : ι) (_ : W) => ¬False) w :=
    GA.Ax4 w _ _ hPbot (fun _ _ _ _ hf => hf.elim)
  -- Step 4: Ax2a gives P(¬⊥) → ¬P(⊥). Contradiction.
  exact (GA.Ax2a w (fun _ _ => False)).mpr hPnegBot hPbot

#print axioms constructive_Goedel_inconsistent
-- Expected: does not depend on any axioms

/-! ## Section 3: Constructive Consistency Proofs

Consistency is witnessed by models with one world and one individual. The
proofs use no classical reasoning. -/

/-- Scott's axioms are consistent, in the one-world model; that proof uses no
    classical reasoning. -/
theorem constructive_ScottAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ ScottAxioms W ι R E P :=
  ScottAxioms_consistent

#print axioms constructive_ScottAxioms_consistent
-- Expected: does not depend on any axioms

/-- Pruss's axioms are consistent, in the one-world model; that proof uses no
    classical reasoning. -/
theorem constructive_PrussAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PrussAxioms W ι R P :=
  PrussAxioms_consistent

#print axioms constructive_PrussAxioms_consistent
-- Expected: does not depend on any axioms

/-- Anderson's axioms are consistent, in the one-world model; that proof uses no
    classical reasoning. -/
theorem constructive_AndersonOneSidedAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ AndersonOneSidedAxioms W ι R E P :=
  AndersonOneSidedAxioms_consistent

#print axioms constructive_AndersonOneSidedAxioms_consistent
-- Expected: does not depend on any axioms

/-! ## Section 4: Constructive Re-proofs of Pruss's Frame Lemmas

Several of Pruss's lemmas depend only on the frame properties (transitivity,
symmetry) and are constructive. -/

/-- Pruss L3: NE → □NE. Constructive (just transitivity). -/
theorem constructive_Pruss_L3 {W ι : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (x : ι) (w : W), PrussNE R x w → ∀ v, R w v → PrussNE R x v := by
  intro x w ⟨F, hF₁, hF₂, hF₃⟩ v hv
  exact ⟨F,
    fun u hu => hF₁ u (R_trans _ _ _ hv hu),
    fun u hu => hF₂ u (R_trans _ _ _ hv hu),
    fun u hu => hF₃ u (R_trans _ _ _ hv hu)⟩

#print axioms constructive_Pruss_L3
-- Expected: does not depend on any axioms

/-- EssHas is invariant across S5-accessible worlds. Constructive. -/
theorem constructive_EssHas_invariant {W ι : Type} {R : W → W → Prop}
    (R_symm : ∀ w v : W, R w v → R v w)
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (A : ι → W → Prop) (x : ι) (w v : W),
    R w v → (EssHas R A x w ↔ EssHas R A x v) :=
  fun _A _x _ _ hR =>
    ⟨fun h u hu => h u (R_trans _ _ _ hR hu),
     fun h u hu => h u (R_trans _ _ _ (R_symm _ _ hR) hu)⟩

#print axioms constructive_EssHas_invariant
-- Expected: does not depend on any axioms

/-- □A(x) → □□A(x) (S4 property). Constructive. -/
theorem constructive_EssHas_entails_EssEssHas {W ι : Type} {R : W → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) :
    ∀ (A : ι → W → Prop) (x : ι) (w : W),
    EssHas R A x w → EssHas R (EssHas R A) x w :=
  fun _A _x _w h _ hv u hu => h u (R_trans _ _ _ hv hu)

#print axioms constructive_EssHas_entails_EssEssHas
-- Expected: does not depend on any axioms

/-! ## Section 5: Constructive Countermodel to Modal Collapse

The countermodel showing Pruss's axioms don't entail modal collapse is
constructive — it's an explicit finite model. -/

/-- Pruss's axioms don't entail modal collapse. Constructive countermodel.

    Model: W = Bool, ι = Unit, R = fun _ _ => True (total), P φ w = φ () true. -/
theorem constructive_Pruss_no_modal_collapse :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    PrussAxioms W ι R P ∧
    ∃ (φ : W → Prop) (w v : W), R w v ∧ φ w ∧ ¬ φ v := by
  refine ⟨Bool, Unit, fun _ _ => True, fun φ _ => φ () true, ?_, ?_⟩
  · exact {
      R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      F1 := fun _ φ h1 h2 => h2 h1
      F2 := fun _ _ _ hφ hent => hent true trivial () hφ
      N1 := fun _ => ⟨fun _ _ => True, fun _ _ => trivial,
        fun v _ => ⟨(), trivial⟩, fun _ _ _ _ => Subsingleton.elim _ _⟩
    }
  · exact ⟨fun w => w = true, true, false, trivial, rfl, Bool.noConfusion⟩

#print axioms constructive_Pruss_no_modal_collapse
-- Expected: propext (from Bool/Subsingleton reasoning), no Classical.choice

/-! ## Section 6: Anderson's Constructive Results

This section is about the one-sided reading `G(x) := □(∀φ. P(φ) → φ(x))` of
Anderson's definition (see `AndersonVariant.lean`). Its basic structural properties
are constructive. The deeper results, such as T2, need full A1 on this reading, and
our proofs of them are classical. For Anderson's own definition,
`G*(x) ↔ ∀φ. P(φ) ↔ □φ(x)`, see `Anderson1990.lean`: there T2 is constructive, and
T1 and T3 are proved classically.

The following properties ARE constructive:
- `AndersonGodlike_implies_Godlike`: By reflexivity, □Godlike(x) → Godlike(x).
- `AndersonGodlike_necessary`: By transitivity (S5), □Godlike(x) → □□Godlike(x).
- `AndersonOneSidedAxioms_consistent`: one-world model.
- `Scott_implies_Anderson_A1`: Scott's biconditional A1 implies Anderson's weak A1. -/

/-- Anderson-Godlike implies Scott-Godlike. Constructive (just reflexivity). -/
theorem constructive_AndersonGodlike_implies_Godlike {W ι : Type}
    {R : W → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (R_refl : ∀ w : W, R w w) (x : ι) (w : W) :
    AndersonGodlike R P x w → Godlike P x w :=
  fun hAG φ hP => hAG w (R_refl w) φ hP

#print axioms constructive_AndersonGodlike_implies_Godlike
-- Expected: does not depend on any axioms

/-- Anderson-Godlike is necessarily Anderson-Godlike (S5). Constructive. -/
theorem constructive_AndersonGodlike_necessary {W ι : Type}
    {R : W → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (R_trans : ∀ w v u : W, R w v → R v u → R w u) (x : ι) (w : W) :
    AndersonGodlike R P x w → ∀ v, R w v → AndersonGodlike R P x v :=
  fun hAG v hv u hu => hAG u (R_trans w v u hv hu)

#print axioms constructive_AndersonGodlike_necessary
-- Expected: does not depend on any axioms

/-! ## Section 7: Constructive NegBot and PosTop

These results can be proved constructively: P(⊥) leads to contradiction
from the axioms alone, and PosTop follows from NegBot via A1. -/

/-- P(⊥) is absurd under Scott's axioms. Constructive.

    Proof: Assume P(⊥). By A2 (entailment closure), since ⊥ entails anything
    vacuously, P(¬⊥) follows. By A1, P(¬⊥) → ¬P(⊥). Contradiction. -/
theorem constructive_NegBot {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ¬ P (fun (_ : ι) (_ : W) => False) w :=
  fun w hPbot =>
    -- From P(⊥) and A2, get P(¬⊥) since ⊥ → ¬⊥ vacuously
    have hPnegBot : P (fun (_ : ι) (_ : W) => ¬False) w :=
      SA.A2 w _ _ hPbot (fun _ _ _ _ hf => hf.elim)
    -- A1 applied to ⊥: P(¬⊥) → ¬P(⊥)
    (SA.A1 w (fun _ _ => False)).mpr hPnegBot hPbot

#print axioms constructive_NegBot
-- Expected: does not depend on any axioms

/-- P(⊤) holds under Scott's axioms. Constructive.

    Proof: By A1 applied to ⊥, ¬P(⊥) → P(¬⊥). We have ¬P(⊥) from NegBot.
    So P(¬⊥). Then A2 converts P(¬⊥) to P(⊤) since ¬⊥ → ⊤. -/
theorem constructive_PosTop {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (fun (_ : ι) (_ : W) => True) w :=
  fun w =>
    have hPnegBot : P (fun (_ : ι) (_ : W) => ¬False) w :=
      (SA.A1 w (fun _ _ => False)).mp (constructive_NegBot SA w)
    SA.A2 w _ _ hPnegBot (fun _ _ _ _ _ => trivial)

#print axioms constructive_PosTop
-- Expected: does not depend on any axioms

/-- Scott A1 implies Anderson A1 (no property and its negation are both positive).
    Constructive. -/
theorem constructive_Scott_implies_Anderson_A1 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop, ¬(P φ w ∧ P (fun x v => ¬ φ x v) w) :=
  fun w φ ⟨hP, hPneg⟩ => (SA.A1 w φ).mpr hPneg hP

#print axioms constructive_Scott_implies_Anderson_A1
-- Expected: does not depend on any axioms

/-! ## Section 8: Where the Existence Theorems Use Classical Logic

The central existence results (T1, T3 in Scott's and Anderson's variants,
L1 in Pruss's variant) all share a common classical pattern:

**Pattern**: To show `∃ v, R w v ∧ ∃ x, φ x v` (possible exemplification),
assume for contradiction that no such witness exists. This gives
`∀ v, R w v → ∀ x, ¬φ x v`, i.e., φ necessarily entails ⊥. By axiom A2/F2
(entailment closure), P(¬φ). But P(φ) and P(¬φ) contradict A1/F1.

This argument is a textbook use of **proof by contradiction** to extract an
existential witness — exactly the pattern that fails constructively. In
constructive logic, `¬¬(∃ x, P x)` does not imply `∃ x, P x`.

The modal collapse theorem is also classical: it constructs a property
`ψ(z,u) := φ(u)` and uses contradiction to show `P(ψ)`, then applies
the existence of God-like entities.

### Anderson's T2 and Scott's T2

Both **Scott's T2** and the T2 of the **one-sided reading of Anderson**
(`G(x) := □(∀φ. P(φ) → φ(x))`) are proved classically. Anderson's own T2, with
`G*(x) ↔ ∀φ. P(φ) ↔ □φ(x)`, is constructive (`anderson1990_T2` in `Anderson1990.lean`). The first two derive
`P(ψ)` from `ψ(x)`, which uses the contrapositive of A1. The
one-sided Godlike definition does not provide a backward direction
`ψ(x) → P(ψ)`, so full A1 is used — the same step as in Scott's proof.

### The Philosophical Point

Constructive mathematics demands that existence claims come with explicit
witnesses. Scott's argument deduces existence from axioms about positivity, and
the proof given here provides no witness for a God-like entity: it is an argument
from the *impossibility of non-existence*. Section 10 shows that this is not an
accident of the proof: a constructive proof of T1 or T3 would yield excluded middle
from its double negation.
-/

/-- **Double-negation translation of T1**: Scott's T1 in ¬¬-form holds
    constructively. We can prove ¬¬∃ (the impossibility of non-existence)
    but our proof of ∃ (actual existence) uses LEM. -/
theorem constructive_T1_double_negation {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ : ι → W → Prop,
    P φ w → ¬¬(∃ v, R w v ∧ ∃ x, E x v ∧ φ x v) :=
  fun w φ hP h_not =>
    -- ¬∃ gives us: φ → ⊥ necessarily (for existing entities)
    have h_entail : ∀ v, R w v → ∀ y, E y v → φ y v → False :=
      fun v hv y hE hφ => h_not ⟨v, hv, y, hE, hφ⟩
    -- By A2, P(⊥)
    have hPbot : P (fun (_ : ι) (_ : W) => False) w :=
      SA.A2 w φ _ hP h_entail
    -- Contradicts NegBot
    constructive_NegBot SA w hPbot

#print axioms constructive_T1_double_negation
-- Expected: does not depend on any axioms

/-- **Double-negation translation of Pruss L1**: Positive properties are
    not-not-compossible. Constructive. -/
theorem constructive_Pruss_L1_dn {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ w : W, ∀ A B : ι → W → Prop,
    P A w → P B w → ¬¬(Compossible R A B w) :=
  fun w A B hA hB h_not =>
    have h_entail : ∀ v, R w v → ∀ x, A x v → ¬B x v :=
      fun v hv x hAx hBx => h_not ⟨v, hv, x, hAx, hBx⟩
    PA.F1 w B hB (PA.F2 w A _ hA h_entail)

#print axioms constructive_Pruss_L1_dn
-- Expected: does not depend on any axioms

/-! ## Section 9: Pruss L5 — Constructive

The lemma that EA is strongly positive when A is strongly positive is
constructive: it relies only on transitivity of the accessibility relation. -/

/-- Pruss L5: If A is strongly positive, so is EssHas R A. Constructive. -/
theorem constructive_Pruss_L5 {W ι : Type} {R : W → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (PA : PrussAxioms W ι R P) :
    ∀ (A : ι → W → Prop) (w : W),
    StronglyPositive R P A w → StronglyPositive R P (EssHas R A) w :=
  fun A _w hA v hv =>
    have hEA := hA v hv
    PA.F2 v (EssHas R A) (EssHas R (EssHas R A)) hEA
      (fun _u _hu _y hy _w' hw' w'' hw'' => hy w'' (PA.R_trans _ _ _ hw' hw''))

#print axioms constructive_Pruss_L5
-- Expected: does not depend on any axioms

/-! ## Section 10: T1 and T3 Have No Constructive Proof

A constructive proof of T1, or of T3, from Scott's axioms would give a constructive
proof of excluded middle from its own double negation. The model below has one world
and one possible individual, which exists iff excluded middle holds. A property is
positive iff it is impossible that the individual lacks it.

That `¬¬ExcludedMiddle → ExcludedMiddle` is not provable in intuitionistic
higher-order logic is shown by a Kripke model with two stages, in which every
proposition is decided at the second stage but not at the first. That part is in
`NoConstructiveProof.lean`. -/

/-- The law of excluded middle, as a proposition. -/
def ExcludedMiddle : Prop := ∀ p : Prop, p ∨ ¬ p

/-- From the double negation of excluded middle, a model of Scott's axioms in which
    the only possible individual exists iff excluded middle holds. -/
theorem scott_model_of_not_not_em (h : ¬¬ ExcludedMiddle) :
    ScottAxioms Unit Unit (fun _ _ => True) (fun _ _ => ExcludedMiddle)
      (fun φ _ => ¬¬ φ () ()) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => Iff.rfl
  A2 := fun _ _ _ hφ hent hψ => h fun hl => hφ fun hx => hψ (hent () trivial () hl hx)
  A3 := fun _ hG => h fun hl => hG fun φ hφ =>
    (hl (φ () ())).elim id fun hn => (hφ hn).elim
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ hN => h fun hl => hN fun _ hess _ _ => ⟨(), hl, hess.1⟩

#print axioms scott_model_of_not_not_em
-- Expected: does not depend on any axioms

/-- If T1 follows from Scott's axioms, then excluded middle follows from its double
    negation. -/
theorem T1_implies_em_stable
    (hT1 : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
      ∀ w φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v) :
    ¬¬ ExcludedMiddle → ExcludedMiddle := fun h =>
  let ⟨_, _, _, hl, _⟩ := hT1 _ _ _ _ _ (scott_model_of_not_not_em h) ()
    (fun _ _ => True) (fun hn => hn trivial)
  hl

#print axioms T1_implies_em_stable
-- Expected: does not depend on any axioms

/-- If T3 follows from Scott's axioms, then excluded middle follows from its double
    negation. -/
theorem T3_implies_em_stable
    (hT3 : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v) :
    ¬¬ ExcludedMiddle → ExcludedMiddle := fun h =>
  let ⟨_, hl, _⟩ := hT3 _ _ _ _ _ (scott_model_of_not_not_em h) () () trivial
  hl

#print axioms T3_implies_em_stable
-- Expected: does not depend on any axioms

/-- If the possible existence of a God-like being follows from Scott's axioms, then
    excluded middle follows from its double negation. -/
theorem possible_existence_implies_em_stable
    (hC : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
      ∀ w, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v) :
    ¬¬ ExcludedMiddle → ExcludedMiddle := fun h =>
  let ⟨_, _, _, hl, _⟩ := hC _ _ _ _ _ (scott_model_of_not_not_em h) ()
  hl

#print axioms possible_existence_implies_em_stable
-- Expected: does not depend on any axioms

/-- The propositions that are equal to `True` or to excluded middle. -/
def TrueOrEM : Type := {p : Prop // p = True ∨ p = ExcludedMiddle}

/-- The element `True`. -/
def TrueOrEM.top : TrueOrEM := ⟨True, Or.inl rfl⟩
/-- The element excluded middle. -/
def TrueOrEM.em : TrueOrEM := ⟨ExcludedMiddle, Or.inr rfl⟩

/-- If excluded middle holds, there is only one such proposition. -/
theorem TrueOrEM.eq_of_em (h : ExcludedMiddle) (a b : TrueOrEM) : a = b := by
  have he : ExcludedMiddle = True := propext ⟨fun _ => trivial, fun _ => h⟩
  have key : ∀ c : TrueOrEM, c.1 = True := fun c => c.2.elim id fun hc => hc.trans he
  exact Subtype.ext ((key a).trans (key b).symm)

/-- One world; the individuals are `True` and excluded middle; a property is positive iff
    every individual has it. -/
theorem scott_model_T2 (h : ¬¬ ExcludedMiddle) :
    ScottAxioms Unit TrueOrEM (fun _ _ => True) (fun _ _ => True)
      (fun φ _ => ∀ x, φ x ()) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => ⟨fun hn x hx => h fun em => hn fun y => TrueOrEM.eq_of_em em x y ▸ hx,
    fun hn hp => hn .top (hp .top)⟩
  A2 := fun _ _ _ hφ hent x => hent () trivial x trivial (hφ x)
  A3 := fun _ x _ hφ => hφ x
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ x _ hess _ _ => ⟨x, trivial, hess.1⟩

/-- If T2 follows from Scott's axioms, then excluded middle follows from its double
    negation. -/
theorem T2_implies_em_stable
    (hT2 : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
      ∀ w x, Godlike P x w → Essence R E (Godlike P) x w) :
    ¬¬ ExcludedMiddle → ExcludedMiddle := fun h =>
  have he := (hT2 _ _ _ _ _ (scott_model_T2 h) () .top (fun _ hφ => hφ .top)).2
    (fun y _ => y = .top) rfl () trivial .em trivial (fun _ hφ => hφ .em)
  (congrArg Subtype.val he : ExcludedMiddle = True).mpr trivial

/-- The worlds are `True` and excluded middle; one individual exists at every world; a
    property is positive iff it is impossible that the individual lacks it. -/
theorem scott_model_collapse (h : ¬¬ ExcludedMiddle) :
    ScottAxioms TrueOrEM Unit (fun _ _ => True) (fun _ _ => True)
      (fun φ w => ¬¬ φ () w) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => Iff.rfl
  A2 := fun w _ _ hφ hent hψ => hφ fun hx => hψ (hent w trivial () trivial hx)
  A3 := fun _ hG => h fun em => hG fun _ hφ => (em _).elim id fun hn => (hφ hn).elim
  A4 := fun w _ hφ v _ hn => h fun em => hφ fun hx => hn (TrueOrEM.eq_of_em em w v ▸ hx)
  A5 := fun w hN => h fun em => hN fun _ hess v _ =>
    ⟨(), trivial, TrueOrEM.eq_of_em em w v ▸ hess.1⟩

/-- If modal collapse follows from Scott's axioms, then excluded middle follows from its
    double negation. -/
theorem collapse_implies_em_stable
    (hMC : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
      ∀ (p : W → Prop) w v, R w v → p w → p v) :
    ¬¬ ExcludedMiddle → ExcludedMiddle := fun h =>
  have he := hMC _ _ _ _ _ (scott_model_collapse h) (fun v => v = .top) .top .em trivial rfl
  (congrArg Subtype.val he : ExcludedMiddle = True).mpr trivial

#print axioms T2_implies_em_stable
#print axioms collapse_implies_em_stable
-- Expected: propext only, no Classical.choice

/-! ## Section 11: Other Formulations of A1 and of Possibility

Formulas that are equivalent classically need not be equivalent constructively. If A1 is
written as a disjunction, T2 has a constructive proof, but T1, T3 and modal collapse
still have none. If possibility is defined as `¬□¬`, T1 has a constructive proof.

That excluded middle does not follow from weak excluded middle together with
`¬¬ExcludedMiddle` is shown by the same Kripke model with two stages as in Section 10.
That part is in `NoConstructiveProof.lean`. -/

/-- A1 as an exclusive disjunction: a property or its negation is positive, but not
    both. -/
def A1Disjunctive {W ι : Type} (P : (ι → W → Prop) → W → Prop) : Prop :=
  ∀ (w : W) (φ : ι → W → Prop),
    (P φ w ∨ P (fun x v => ¬ φ x v) w) ∧ ¬ (P φ w ∧ P (fun x v => ¬ φ x v) w)

/-- The disjunctive form of A1 implies Scott's equivalence. So adding `A1Disjunctive` to
    Scott's axioms is the same as replacing A1 by it. -/
theorem A1Disjunctive_implies_A1 {W ι : Type} {P : (ι → W → Prop) → W → Prop}
    (h : A1Disjunctive P) (w : W) (φ : ι → W → Prop) :
    ¬ P φ w ↔ P (fun x v => ¬ φ x v) w :=
  ⟨fun hn => (h w φ).1.elim (fun hp => absurd hp hn) id, fun hn hp => (h w φ).2 ⟨hp, hn⟩⟩

/-- With the disjunctive form of A1, T2 has a constructive proof. -/
theorem constructive_T2_of_A1Disjunctive {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (hA1 : A1Disjunctive P) (w : W) (x : ι)
    (hG : Godlike P x w) : Essence R E (Godlike P) x w :=
  ⟨hG, fun ψ hψ v hv _ _ hGy => (hA1 w ψ).1.elim
    (fun hP => hGy ψ (SA.A4 w ψ hP v hv)) (fun hN => absurd hψ (hG _ hN))⟩

/-- If possibility is defined as `¬□¬`, T1 has a constructive proof. -/
theorem constructive_T1_dual_possibility {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) (w : W) (φ : ι → W → Prop) (hP : P φ w) :
    ¬ ∀ v, R w v → ¬ ∃ x, E x v ∧ φ x v := fun h =>
  constructive_T1_double_negation SA w φ hP fun ⟨v, hv, hx⟩ => h v hv hx

/-- Weak excluded middle, as a proposition. -/
def WeakExcludedMiddle : Prop := ∀ p : Prop, ¬ p ∨ ¬¬ p

/-- If `P φ w` says that it is impossible that a given individual lacks `φ`, the
    disjunctive form of A1 follows from weak excluded middle. -/
theorem A1Disjunctive_of_weak_em (hW : WeakExcludedMiddle) {W ι : Type} (a : ι) :
    A1Disjunctive (fun (φ : ι → W → Prop) w => ¬¬ φ a w) := fun w φ =>
  ⟨(hW (φ a w)).elim (fun hn => Or.inr fun hnn => hnn hn) Or.inl, fun h => h.2 h.1⟩

/-- If T1 follows from Scott's axioms with the disjunctive form of A1, then excluded
    middle follows from weak excluded middle and its own double negation. -/
theorem T1_disjunctive_implies_em
    (hT1 : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ w φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v) :
    WeakExcludedMiddle → ¬¬ ExcludedMiddle → ExcludedMiddle := fun hW h =>
  let ⟨_, _, _, hl, _⟩ := hT1 _ _ _ _ _ (scott_model_of_not_not_em h)
    (A1Disjunctive_of_weak_em hW ()) () (fun _ _ => True) (fun hn => hn trivial)
  hl

/-- The same for T3. -/
theorem T3_disjunctive_implies_em
    (hT3 : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v) :
    WeakExcludedMiddle → ¬¬ ExcludedMiddle → ExcludedMiddle := fun hW h =>
  let ⟨_, hl, _⟩ := hT3 _ _ _ _ _ (scott_model_of_not_not_em h)
    (A1Disjunctive_of_weak_em hW ()) () () trivial
  hl

/-- The same for modal collapse. -/
theorem collapse_disjunctive_implies_em
    (hMC : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ (p : W → Prop) w v, R w v → p w → p v) :
    WeakExcludedMiddle → ¬¬ ExcludedMiddle → ExcludedMiddle := fun hW h =>
  have he := hMC _ _ _ _ _ (scott_model_collapse h) (A1Disjunctive_of_weak_em hW ())
    (fun v => v = .top) .top .em trivial rfl
  (congrArg Subtype.val he : ExcludedMiddle = True).mpr trivial

#print axioms constructive_T2_of_A1Disjunctive
#print axioms constructive_T1_dual_possibility
#print axioms T1_disjunctive_implies_em
#print axioms T3_disjunctive_implies_em
#print axioms collapse_disjunctive_implies_em
-- Expected: at most propext, no Classical.choice
