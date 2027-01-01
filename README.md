# Formalizing the Ontological Proof of the Existence of God in Lean 4

[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25865135-blue.svg)](https://doi.org/10.5281/zenodo.25865135)


A complete, machine-verified Lean 4 formalization of Gödel's ontological argument
and fourteen variants (Scott as the reference variant together with thirteen
others, counting Pruss's 2009 and 2012 systems separately, Gödel's original as
an inconsistent precursor, and Fitting's extensional variant), together with substantial metatheoretic analysis —
independence results, modal strength classification, constructive/classical boundary
analysis, ultrafilter connections, parody arguments, cross-variant comparison, and
automated reasoning infrastructure.

**21,640 lines of Lean 4 across 56 files. Zero `sorry` statements. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).**

## Overview

This project uses a **shallow embedding** of Higher-Order Modal Logic (HOML) into
Lean 4's type theory to formalize several variants of the ontological argument.
Modal propositions are functions `W → Prop`, modal connectives are pointwise
liftings, and validity is universal quantification over worlds. S5 is axiomatized
via an equivalence relation on worlds.

### Formalized Variants

| # | Variant | File | Key Result |
|---|---------|------|------------|
| 1 | **Scott (c. 1972)** | `ScottVariant.lean` | □(∃ᴱx. G x) — Necessarily, a God-like entity exists |
| 2 | **Gödel (1970)** | `GoedelVariant.lean` | Gödel's original axioms derive `False` (inconsistent) |
| 3 | **Anderson (1990)** | `Anderson1990.lean`, `AndersonVariant.lean` | Own definitions (G*: all and only positive properties essentially): □∃ᴱ G*, no modal collapse; one-sided reading needs full A1 and collapses |
| 4 | **Pruss (2009)** | `PrussVariant.lean` | Necessary beings with strongly positive essential properties |
| 5 | **Pruss (2012)** | `Pruss2012Variant.lean` | Necessary being with *all* strongly positive properties |
| 6 | **Leibniz (1676)** | `LeibnizVariant.lean`, `LeibnizQuodEns.lean` | Core system (Gödel-style L1–L3): compossibility of perfections; □(∃ᴱx. G x) via extended axioms. The note's own two premises: ◇∃ᴱx. EP x only, same frames as the core system (tier 0) |
| 7 | **Plantinga (1974)** | `PlantingaVariant.lean` | Maximal greatness/excellence; □(∃ᴱx. MaxExcellent x) |
| 8 | **Anselm (1078)** | `AnselmVariant.lean` | □(∃ᴱx. G x) via TTWNGCBC; Proslogion II–III; ↔ Malcolm ↔ Hartshorne |
| 9 | **Malcolm (1960)** | `MalcolmVariant.lean` | □(∃ᴱx. G x) via necessary-or-impossible dichotomy |
| 10 | **Hartshorne (1962)** | `HartshorneVariant.lean` | □(∃ᴱx. G x) via conditional necessity; equivalent to Malcolm |
| 11 | **Maydole (2009)** | `MaydoleMPA.lean`, `MaydoleVariant.lean` | Own premises M1–M3: □(∃ᴱx. Supreme x) via Barcan, no modal collapse; Gödelised reading equivalent to Scott |
| 12 | **Descartes (1641)** | `DescartesVariant.lean`, `DescartesMaydole.lean` | Classical + modal reconstructions; world collapse; modal collapse. Maydole's reconstruction (2009, pp. 566–567): □∃x(Rx ∧ Ex), no modal collapse, frames of tier 2 |
| 13 | **Spinoza (1677)** | `SpinozaVariant.lean` | □(∃ᴱx. SpinozaGod x) via substance theory; monism; no modal collapse |
| 14 | **Fitting (2002)** | `FittingExtensional.lean` | Fitting's own variant (ch. 11, §9): positivity over extensional properties; □(∃ᴱx. G x); no modal collapse; frames of tier 2 |
| 15 | **Oppy Parody (1996)** | `OppyParody.lean` | Parody constructions; Scott vulnerability; Pruss resistance |
| 16 | **Sobel (1987, 2004) & Hájek (2002)** | `SobelHajekObjections.lean` | Modal triviality; argument "proves too much" |
| 17 | **Gaunilo, Kant & Rowe** | `AdditionalObjections.lean` | Lost Island parody; existence not a predicate; S5 question-begging |

### Metatheoretic Analyses

| File | Description |
|------|-------------|
| `HistoricalComparison.lean` | Cross-variant comparison; translations between variants; constructive classification |
| `Separations.lean` | Frame-level separations from four two-world models |
| `FrameClassification.lean` | Classification of the eleven comparable systems into five tiers as one theorem |
| `FrameCharacterisation.lean` | Each tier as a class of frames |
| `FrameClassificationExt.lean` | The classification extended to fourteen systems (adds Fitting's variant, Maydole's Descartes, Leibniz's 1676 premises) |
| `InvariantTranslations.lean` | Translations of primitives between the fourteen systems: explicit translations, pointed systems, and the symmetry obstruction for the two Descartes systems |
| `DefinableTranslations.lean` | The language of definitions as terms, the invariance lemma, and the classification of definable interpretations between the fourteen systems |
| `HenkinSemantics.lean` | The modal object language as terms, Henkin models with comprehension, and the frames of Scott's system in this semantics |
| `HenkinCountermodels.lean` | Two Henkin models: `A4` does not follow from Scott's other axioms, and Descartes's system with `D3` is supported by a frame of tier 0 |
| `HenkinTiers.lean` | The frames of the other systems in Henkin semantics, and the resulting ordering |
| `HenkinDescartesFrames.lean` | The frames of Descartes's system with `D3` in Henkin semantics |
| `HenkinTranslations.lean` | In Henkin semantics, Scott's system interprets Maydole's, but not conversely; Descartes's system with `D3` does not entail collapse |
| `ModalStrength.lean` | Which results need K, S4, or S5; countermodels |
| `FirstOrderModalLogic.lean` | FOML framework; argument requires HOML; A3 independence |
| `ConstructiveAnalysis.lean` | Constructive re-proofs; classical/constructive boundary |
| `ClassicalStrength.lean` | T1, T2, T3 and modal collapse are each equivalent to excluded middle; their double negations have constructive proofs |
| `NoConstructiveProof.lean` | Intuitionistic higher-order logic as an object, with a soundness proof for two-stage Kripke models: T1, T2, T3 and modal collapse cannot be derived from Scott's axioms |
| `BenzmullerScottAnalysis.lean` | Axiom numbering correspondence; Kanckos–Lethen analysis; flattening |
| `IndependenceResults.lean` | Independence of axioms via countermodels |
| `UltrafilterResults.lean` | Positive properties form a Mathlib `Ultrafilter` |
| `CategoryTheoreticPerspective.lean` | Boolean algebra homomorphism; Galois connection; Stone duality |
| `FittingIntensionalLogic.lean` | An intensional system after Fitting (abstract intensions with an extension map; not Fitting's own variant, for which see `FittingExtensional.lean`); no general modal collapse; extensional adequacy |
| `ModalCosmologicalArguments.lean` | Pruss's BCCF argument; Koons's causal axioms; connection to ontological argument |
| `ModalProver.lean` | `modal_prover` tactic; bounded model search for propositional S5 |
| `ModalProverBenchmark.lean` | Benchmark of `modal_prover`: 36 goals in six categories |
| `Tutorial.lean` | Step-by-step tutorial for formalizing new ontological argument variants |
| `SobelHajekObjections.lean` | Sobel's modal triviality; Hájek's "proves too much" |
| `AdditionalObjections.lean` | Gaunilo's Lost Island; Kant's existence objection; Rowe's modal objection |

## File Structure

| File | Lines | Description |
|------|-------|-------------|
| `Existence/Infrastructure/ModalLogic.lean` | 160 | Shallow embedding of HOML: modal connectives, S5 axioms, quantifiers |
| `Existence/Variants/ScottVariant.lean` | 239 | Scott's axioms A1–A5, theorems T1–T3, modal collapse, monotheism, consistency |
| `Existence/Variants/GoedelVariant.lean` | 107 | Gödel's 1970 axioms and proof of inconsistency |
| `Existence/Variants/AndersonVariant.lean` | 495 | One-sided reading of Anderson: G(x) := □(∀φ. P(φ) → φ(x)); needs full A1, then collapses |
| `Existence/Variants/Anderson1990.lean` | 197 | Anderson (1990) with his own G*, Ess*, NE* and his quantifiers (p. 301, n. 14: possibilist except in NE* and the conclusion): T1–T3, uniqueness, necessary being, no modal collapse |
| `Existence/Variants/PrussVariant.lean` | 450 | Pruss (2009): axioms F1–F4, theorems T1–T3, consistency, no modal collapse |
| `Existence/Variants/Pruss2012Variant.lean` | 218 | Pruss (2012): uniqualizing properties, Theorem 2.1, negative properties |
| `Existence/Variants/LeibnizVariant.lean` | 356 | Leibniz (1676), Gödel-style core system L1–L3: compossibility of perfections; extended system, equivalence with Scott |
| `Existence/Variants/LeibnizQuodEns.lean` | 162 | Leibniz's 1676 note with its own two premises (all perfections can be in one subject; existence is a perfection): possible existence, partly empty model, frames of tier 0 |
| `Existence/Variants/PlantingaVariant.lean` | 254 | Plantinga (1974): maximal greatness/excellence, T1–T2, uniqueness, consistency |
| `Existence/Analysis/OppyParody.lean` | 255 | Oppy's parody arguments: dual positivity, anti-God-like, Pruss resistance |
| `Existence/Analysis/ModalStrength.lean` | 510 | Modal strength analysis: K/S4/S5 requirements, countermodels |
| `Existence/Infrastructure/FirstOrderModalLogic.lean` | 489 | First-order modal logic, HOML necessity proof, A3 independence |
| `Existence/Analysis/ConstructiveAnalysis.lean` | 684 | Constructive re-proofs and classical/constructive boundary; a constructive proof of T1, T2, T3 or modal collapse would give excluded middle from its double negation |
| `Existence/Analysis/ClassicalStrength.lean` | 226 | `T2_double_negation`, `T3_double_negation`, `collapse_double_negation`; `T1_iff_em`, `T2_iff_em`, `T3_iff_em`, `possible_existence_iff_em`, `collapse_iff_em`; the reduction for the disjunctive A1 |
| `Existence/Analysis/NoConstructiveProof.lean` | 1076 | Terms and proof rules of intuitionistic higher-order logic with extensionality, soundness for two-stage Kripke models, and three models; `no_constructive_proof`, `no_constructive_proof_disjunctive`, `em_not_derivable` |
| `Existence/Analysis/BenzmullerScottAnalysis.lean` | 493 | Benzmüller–Scott paper analysis: axiom correspondence, flattening |
| `Existence/Analysis/IndependenceResults.lean` | 696 | Independence of A1, A2, A5; A4 from A2+A5 on symmetric frames; modal collapse from A2+A5 and half of A1; A4 independent in S4; without A3 no ultrafilter; Anderson A1 strictly weaker; in Anderson's own system A4 redundant and A5 independent; A2, A3, A4 and A5 each equivalent to T3, given the other axioms; Scott's axioms equivalent to A1, A4 and T3 |
| `Existence/Analysis/UltrafilterResults.lean` | 220 | Connection to Mathlib's `Filter` and `Ultrafilter` types; rigidity of positivity is equivalent to modal collapse |
| `Existence/Analysis/AdditionalResults.lean` | 111 | Ultrafilter properties, No Evil theorem, double negation |
| `Existence/Infrastructure/ModalProver.lean` | 491 | `modal_prover` tactic; bounded S5 model search (frames of size 1–3, no adequacy lemma) |
| `Existence/Analysis/SobelHajekObjections.lean` | 320 | Sobel's modal triviality; Hájek's "proves too much" |
| `Existence/Variants/MalcolmVariant.lean` | 199 | Malcolm (1960): necessary-or-impossible dichotomy, T1, consistency, no modal collapse |
| `Existence/Variants/HartshorneVariant.lean` | 307 | Hartshorne (1962): conditional necessity, T1, consistency, no modal collapse, ↔ Malcolm |
| `Existence/Variants/MaydoleVariant.lean` | 382 | Maydole (2009): modal perfection argument, T1–T3, ↔ Scott, modal collapse, consistency |
| `Existence/Variants/MaydoleMPA.lean` | 245 | Maydole's own MPA (M1–M3, supremity from greater-than, Barcan); possibilist reading |
| `Existence/Variants/DescartesVariant.lean` | 653 | Descartes (1641): classical + modal reconstructions, world collapse, modal collapse |
| `Existence/Variants/SpinozaVariant.lean` | 355 | Spinoza (1677): substance/attribute ontology, Prop. 11, Prop. 14, consistency, no modal collapse |
| `Existence/Variants/AnselmVariant.lean` | 449 | Anselm (1078): TTWNGCBC, Proslogion II–III, consistency, no modal collapse, Gaunilo's objection |
| `Existence/Infrastructure/HistoricalUtils.lean` | 260 | Shared utilities for historical variants: NecessaryBeing, S5 lemmas, SupremeBeing, Spinoza primitives |
| `Existence/Analysis/HistoricalComparison.lean` | 475 | Cross-variant comparison, translations between variants, modal collapse classification, constructive analysis |
| `Existence/Tutorial.lean` | 235 | Step-by-step tutorial for formalizing new variants |
| `Existence/Analysis/ModalProverBenchmark.lean` | 306 | Benchmark of `modal_prover` (36 goals) |
| `Existence/Analysis/AdditionalObjections.lean` | 538 | Gaunilo's Lost Island parody; Kant's existence objection; Rowe's modal objection |
| `Existence/Analysis/CategoryTheoreticPerspective.lean` | 261 | Boolean algebra homomorphism; representability; Galois connection; Stone duality |
| `Existence/Analysis/FittingIntensionalLogic.lean` | 571 | Intensional system after Fitting (abstract intensions with an extension map): T1–T3, no general modal collapse, extensional adequacy |
| `Existence/Variants/DescartesMaydole.lean` | 241 | Maydole's reconstruction of Descartes's argument (2009, pp. 566–567): D1–D4 with containment in a concept and `Ex ⊃ □Ex`; DC, necessary being, consistency, no modal collapse; frames are those of tier 2 (`descartesMaydole_iff_tier_two`) |
| `Existence/Variants/FittingExtensional.lean` | 305 | Fitting (2002, ch. 11, §9): his own extensional variant; T1–T3, uniqueness, consistency, no modal collapse; frames are those of tier 2 (`fittingExt_iff_tier_two`) |
| `Existence/Analysis/FrameExclusions.lean` | 173 | Frames of the systems left out of the classification theorem (Pruss 2009 and 2012, one-sided Anderson) |
| `Existence/Analysis/ModalCosmologicalArguments.lean` | 461 | Pruss's BCCF argument; Koons's causal axioms; ontological–cosmological connection |
| `Existence/Analysis/Separations.lean` | 654 | Frame-level separations: four separating consequences (necessary existence de dicto, necessary being de re, constant domain, modal collapse), four two-world models (partly empty, de dicto, contingent, de re); frame-level separations |
| `Existence/Analysis/FrameClassification.lean` | 617 | Frame-level classification of the eleven comparable systems into five tiers; `frame_classification` |
| `Existence/Analysis/FrameCharacterisation.lean` | 232 | Each tier as a class of frames (`tierFrame_iff_class`, `systemFrame_iff_class`) |
| `Existence/Analysis/FrameClassificationExt.lean` | 97 | The classification for fourteen systems: `frame_classification_fourteen`, `comparedFrame_iff_tier`, `comparedFrame_iff_class` |
| `Existence/Analysis/InvariantTranslations.lean` | 702 | Translations of primitives: `Pointed`, `*_pointed`, `*_of_pointed`, frame-only translations, `sym_descartes`, `no_invariant_*` |
| `Existence/Analysis/DefinableTranslations.lean` | 650 | Terms of simple type theory over worlds and individuals, `invariance` (the invariance lemma), `System.Interprets`, `interprets_iff`, `eleven_pairs` |
| `Existence/Analysis/HenkinSemantics.lean` | 394 | Terms of the modal object language, `Comprehensive`, `HenkinScott`, `henkinScott_collapse`, `henkinScott_iff_tier_three`, `henkin_not_standard` |
| `Existence/Analysis/HenkinCountermodels.lean` | 435 | Henkin models on the infinite sequences of bits: `supportDomains_comprehensive`, `no_essence`, `henkin_A4_independent`, `HenkinDescartes`, `henkin_descartes_not_tier_one`, `henkin_descartes_conclusion_fails`, `henkin_A4_not_from_T3`, `henkin_T3_needs_A4` |
| `Existence/Analysis/HenkinTiers.lean` | 1001 | Henkin versions of the systems of Leibniz, Spinoza, Anderson, Maydole and Fitting; `henkinFrame_iff_class`, `henkin_classification`; the place of Descartes's system with `D3`; `henkinScott_iff_A1_A4_T3`; `A1`, `A2`, `A3` and `A5` are independent in Henkin semantics; `henkin_A4_of_worldNaming` (`A4` is redundant if every world has an admitted world-naming proposition) |
| `Existence/Analysis/HenkinDescartesFrames.lean` | 692 | The frames of Descartes's system with `D3` in Henkin semantics, if only finitely many different domains occur in each cluster: `DescartesFrame`, `henkinDescartes_iff_descartesFrame`, `henkinDescartes_iff_tier_three` |
| `Existence/Analysis/HenkinTranslations.lean` | 177 | Translations that keep the domains of a Henkin model: `maydole_of_henkinScott`, `scott_not_of_henkinMaydole`; `henkin_descartes_no_collapse` |
| `Existence/Analysis/ShallowSafety.lean` | 176 | The world-indexed embedding meets the collapse condition harmlessly; one- and two-world models of Scott's axioms |
| `Existence/Main.lean` | 27 | Top-level import aggregator |
| `AxiomAuditShallowSafety.lean` | 30 | Axiom audit for `ShallowSafety.lean` |
| `AxiomAudit.lean` | 1058 | Runs `#print axioms` over every key declaration; certifies the trust basis and locates the classical boundary per theorem |
| `Existence.lean` | 73 | Top-level library root aggregating all modules |
| **Total** | **21640** | **56 files** |

## Catalogue of Formally Verified Results

### Scott's Variant (15 results)
- **T1**: Positive properties are possibly exemplified
- **Corollary**: ◇(∃ᴱx. G x) — a God-like entity possibly exists
- **T2**: God-likeness is an essence of any God-like entity
- **T3 (main theorem): □(∃ᴱx. G x)** — necessarily, a God-like entity exists
- **Modal Collapse**: φ → □φ
- **Monotheism**: God-like entities share all properties
- **PosTop**: ⊤ is positive
- **NegBot**: ⊥ is not positive
- **Consistency**: Scott's axioms are satisfiable (explicit model)
- **Ultra**: For every property, either it or its negation is positive
- **Superset closure**: If P(φ) and φ entails ψ pointwise, then P(ψ)
- **Intersection closure**: If P(φ) and P(ψ), then P(φ ∧ ψ)
- **Non-triviality**: ⊥ is not positive (filter non-degeneracy)
- **No Evil**: No entity has all non-positive properties
- **Double negation preservation**: P(φ) → P(¬¬φ)

### Gödel's Variant (3 results)
- **Empty Essence Lemma**: λx.⊥ is vacuously an essence of every entity
- **NecEx_absurd**: Necessary existence is impossible under Gödel's definitions
- **Goedel_inconsistent: Gödel's 1970 axioms derive `False`**

### Anderson's Variant
**Anderson's own system** (`Anderson1990.lean`), with G*(x) ↔ ∀φ. P(φ) ↔ □φ(x):
- **anderson1990_T1**: positive properties are possibly exemplified, with a possibilist quantifier as in Anderson's A2 (classical)
- **anderson1990_T2**: G* is an essence (Ess*) of every G*-individual (axiom-free)
- **anderson1990_T3**: at every world a G*-individual exists
- **anderson1990_unique**, **anderson1990_gstar_forward**: G* is unique and necessary (axiom-free)
- **anderson1990_necessary_being**: the G*-individual is a necessary being de re
- **anderson1990_no_modal_collapse**: a two-world model without collapse
- **anderson1990_consistent**: consistent on a nonempty frame

**One-sided reading** (`AndersonVariant.lean`, `AndersonOneSidedAxioms`), keeping only the "all" half of G*:
- **AndersonGodlike_implies_Godlike**, **AndersonGodlike_necessary** (constructive)
- **T1**, **Corollary** with Anderson's weak A1
- **T2, T3, modal collapse** only with Scott's full A1
- **Scott → Anderson A1**: Scott's biconditional A1 implies Anderson's weak A1

### Pruss 2009 (13 results)
- **L1**: Positive properties are pairwise compossible
- **L2**: Positive properties are possibly exemplified
- **L3**: Strongly positive properties entail existence essentially
- **EssHas_invariant_S5**: Essential having is invariant across S5-accessible worlds
- **stronglyPositive_is_positive**: Every strongly positive property is positive
- **L5**: Strongly positive essential properties are necessarily exemplified (S4)
- **EssHas_entails_EssEssHas**: Essential having iterates
- **L6**: Strongly positive properties are necessarily essentially had
- **T1**: For any strongly positive A, ∃ necessary being essentially having A
- **T2** (with F3): Extended existence result with additional axiom
- **T3** (with F4): Extended existence result with closure axiom
- **Consistency**: Pruss's axioms are satisfiable (explicit model)
- **No modal collapse**: Contingent propositions can exist (countermodel)

### Pruss 2012 (5 results)
- **Theorem 2.1**: Necessary being essentially having every strongly positive property
- **Consistency**: Pruss 2012 axioms are satisfiable, in a model with one world and one individual
- **No modal collapse**: `PrussN3_no_modal_collapse` (two-world model)
- **Uniqualizing properties**: unique_with_U characterization
- **Negative-to-positive axiom equivalence**: negative_to_positive_axioms

### Leibniz (13 results)
- **Compossibility Theorem**: Any two perfections are compossible
- **Possible Exemplification**: Each perfection is possibly exemplified
- **Possible Existence**: ◇∃ᴱx. G(x)
- **NegBot**: ⊥ is not a perfection
- **PosTop**: ⊤ is a perfection
- **Consistency** (base): Leibniz's base axioms are satisfiable
- **Scott → LeibnizExt**: Scott's axioms entail extended Leibniz axioms
- **LeibnizExt → Scott**: Extended Leibniz axioms entail Scott's
- **LeibnizExt ↔ Scott equivalence**: Logical equivalence of the two axiom systems
- **Essence Theorem**: God-likeness is an essence under Leibniz's axioms
- **Necessary Existence**: □∃ᴱx. G(x) (under extended axioms)
- **Modal Collapse**: φ → □φ (under extended axioms)
- **Consistency** (extended): Extended Leibniz axioms are satisfiable

### Leibniz, the 1676 Note's Own Premises (7 results)
- **leibniz1676_possible_existence**: ◇∃ᴱx. EP(x) from (Q1) all perfections can be in one subject and (Q2) existence is a perfection
- **leibniz1676_compossibility**: at some accessible world any two perfections are jointly exemplified
- **leibnizCore_implies_leibniz1676**: the core system L1–L3 proves both premises
- **leibniz1676_partly_empty**: a model of the premises with a world at which nothing exists
- **Leibniz1676Axioms_consistent**: the premises are satisfiable
- **leibniz1676_frame_iff**: a frame supports the premises iff it is S5 and possibly something exists
- **leibniz1676_iff_tier_zero**: same frames as the core system (tier 0)

### Descartes' Variant (22 results)

#### Classical (Non-Modal) Version
- **Classical existence**: `∃ x, SupremelyPerfectC Perfection x` — immediate from DC1–DC3
- **Consistency**: Descartes' classical axioms are satisfiable
- **Non-emptiness**: DC3 forces the domain to be non-empty
- **Empty domain unsatisfiable**: Classical axioms can't be satisfied with empty domain

#### Modal Version
- **NecExistence from perfection**: Supremely perfect entities have necessary existence
- **Supreme perfection is a perfection**: Supremely perfect is itself a perfection
- **Essence with necessary perfections**: Supreme perfection is an essence (with A1, A4)
- **T1 (via Maydole)**: □(∃ᴱx. SupremelyPerfect x) via reduction to Maydole/Scott
- **T1 (direct)**: □(∃ᴱx. SupremelyPerfect x)
- **Consistency**: Descartes' modal axioms are satisfiable
- **World Collapse**: R w v → w = v — D1–D3 force all accessible worlds to be identical
- **Modal Collapse**: φ → □φ — follows from world collapse
- **Leibniz → Descartes**: Extended Leibniz axioms entail Descartes'
- **Scott → Descartes**: Scott's axioms entail Descartes'
- **Maydole → Descartes**: Maydole's axioms entail Descartes'
- **Descartes ↛ Leibniz**: Descartes does not entail Leibniz (countermodel)
- **Descartes ↛ Maydole**: Descartes does not entail Maydole (countermodel)
- **Descartes → Malcolm**: With A1+A2+A4, Descartes entails Malcolm
- **Descartes → Hartshorne**: With A1+A2+A4, Descartes entails Hartshorne
- **Descartes → Plantinga**: With A1+A2+A4, Descartes entails Plantinga
- **Possible existence**: ◇(∃ᴱx. SupremelyPerfect x) from D3 alone
- **NecExistence from essence**: Supremely perfect entities have all essences necessarily exemplified

### Descartes, Maydole's Reconstruction (9 results)
- **descartesMaydole_nec_exists**: A supremely perfect being that exists, exists at every accessible world
- **descartesMaydole_DC**: At every world a supremely perfect being exists (Maydole's DC)
- **descartesMaydole_necessary_being**: One individual is supremely perfect and exists at every accessible world
- **DescartesMaydoleAxioms_consistent**: Maydole's premises D1–D4 are satisfiable
- **descartesMaydole_no_modal_collapse**: D1–D4 do NOT entail modal collapse
- **descartesMaydole_frame_plantinga**: Every frame that supports D1–D4 supports Plantinga's system
- **plantinga_frame_descartesMaydole**: Every frame that supports Plantinga's system supports D1–D4
- **descartesMaydole_iff_plantinga**: The two systems have the same frames
- **descartesMaydole_iff_tier_two**: The frames of Maydole's reconstruction are exactly the frames of tier 2

### Maydole's Variant (18 results)
- **SupremelyPerfect = Godlike**: supremely_perfect_eq_godlike — the two definitions coincide
- **T1**: Perfections are possibly exemplified
- **P6 Redundancy**: P6 (possible exemplification) follows from P1–P5 alone
- **T2**: Supreme perfection is an essence of any supremely perfect entity
- **T3 (main theorem): □(∃ᴱx. SupremelyPerfect x)** — necessarily, a supremely perfect entity exists
- **Consistency**: Maydole's axioms are satisfiable (explicit model)
- **Modal Collapse**: φ → □φ (inherited from Scott equivalence)
- **Monotheism**: Supremely perfect entities share all properties
- **Scott → Maydole**: Scott's axioms entail Maydole's
- **Maydole → Scott**: Maydole's axioms entail Scott's
- **Scott ↔ Maydole equivalence**: The two axiom systems are logically equivalent
- **Maydole → Malcolm**: Maydole entails Malcolm's axioms
- **Maydole → Hartshorne**: Maydole entails Hartshorne's axioms
- **Maydole → Plantinga**: Maydole entails Plantinga's axioms
- **Malcolm ↛ Maydole**: Malcolm does not entail Maydole (countermodel)
- **NegBot**: ⊥ is not a perfection
- **PosTop**: ⊤ is a perfection
- **Necessary existence**: God-like entities are necessary beings

### Anselm's Proslogion (22 results)
- **Proslogion II** (`anselm_proslogion_II`): ∃x. E x w ∧ G x w — TTWNGCBC exists in reality
- **Proslogion III** (`anselm_proslogion_III`): □(∃ᴱx. G x) — TTWNGCBC necessarily exists
- **Consistency** (`AnselmAxioms_consistent`): Anselm's axioms are satisfiable (explicit model)
- **No modal collapse** (`anselm_no_modal_collapse`): Contingent propositions can exist
- **Anselm → Hartshorne**: Direct axiom correspondence (A1=H2, A2=H1)
- **Hartshorne → Anselm**: Direct axiom correspondence
- **Anselm ↔ Hartshorne** (`anselm_iff_hartshorne`): Logically equivalent axiom systems
- **Anselm → Malcolm**: Via Hartshorne
- **Malcolm → Anselm**: Via Hartshorne
- **Anselm ↔ Malcolm** (`anselm_iff_malcolm`): Logically equivalent axiom systems
- **Plantinga → Anselm**: Plantinga's axioms entail Anselm's
- **Anselm ↛ Plantinga**: Anselm does not entail Plantinga (countermodel)
- **Scott → Anselm**: Scott's axioms entail Anselm's
- **Anselm ↛ Scott**: Anselm does not entail Scott (via modal collapse)
- **Maydole → Anselm**: Maydole's axioms entail Anselm's
- **Gaunilo's parody structure**: The argument is valid for *any* predicate
- **Gaunilo not entailed**: Anselm's axioms for God don't entail axioms for arbitrary predicates
- **S5 bridge**: Explicit ◇□-collapse structure underlying the argument
- **God necessary**: TTWNGCBC entities are necessary beings
- **Constructive Proslogion III**: Axiom-free (no `Classical.choice`)
- **Constructive Proslogion II**: Axiom-free (no `Classical.choice`)
- **Constructive consistency**: Axiom-free model construction

### Malcolm's Variant (7 results)
- **T1**: □(∃ᴱx. G x) — Necessarily, God exists
- **Consistency**: Malcolm's axioms are satisfiable (explicit model)
- **No modal collapse**: Contingent propositions can exist under Malcolm's axioms
- **Plantinga → Malcolm**: Plantinga's axioms entail Malcolm's
- **Malcolm ↛ Plantinga**: Malcolm does not entail Plantinga (countermodel)
- **God-like entities are necessary beings**
- **Iff conclusion**: The axioms M1+M2 are equivalent to the conclusion

### Hartshorne's Variant (12 results)
- **S5_dia_box**: ◇□φ → □φ in S5 (local proof)
- **S5_dia_box_collapse**: ◇□φ → φ in S5 (local proof)
- **T1**: □(∃ᴱx. G x) — Necessarily, God exists
- **Consistency**: Hartshorne's axioms are satisfiable (explicit model)
- **No modal collapse**: Contingent propositions can exist under Hartshorne's axioms
- **Hartshorne → Malcolm**: Hartshorne's axioms entail Malcolm's
- **Malcolm → Hartshorne**: Malcolm's axioms entail Hartshorne's
- **Hartshorne ↔ Malcolm**: The two axiom systems are logically equivalent
- **Plantinga → Hartshorne**: Plantinga's axioms entail Hartshorne's
- **Hartshorne ↛ Plantinga**: Hartshorne does not entail Plantinga (countermodel)
- **S5 bridge principle**: Alternative proof of T1 via S5 bridge
- **Necessary existence**: God-like entities are necessary beings

### Plantinga (6 results)
- **T1**: □(∃ᴱx. MaxExcellent x) — Necessarily, a maximally excellent being exists
- **T2**: □(∃ᴱx. MaxGreat x)
- **Uniqueness**: Maximal excellence identity implies uniqueness
- **Consistency**: Plantinga's axioms are satisfiable (explicit model)
- **No modal collapse**: Contingent propositions can exist (countermodel)
- **Scott → Plantinga**: Scott's axioms imply Plantinga's

### Spinoza's Variant (14 results)
- **Proposition 11** (`spinoza_prop11`): □(∃ᴱx. SpinozaGod x) — God necessarily exists
- **Proposition 14** (`spinoza_prop14`): Substance monism — at most one substance per world
- **God is self-caused** (`spinoza_god_self_caused`): God is a necessary being (causa sui)
- **God is ontologically independent** (`spinoza_god_independent`)
- **Substance is necessary** (`spinoza_substance_is_necessary`, `spinoza_substance_necessary`)
- **Unique God** (`spinoza_unique_god`): God-like entities are identical
- **God at actual world** (`spinoza_god_actual`): God exists at the actual world
- **Consistency** (`SpinozaAxioms_consistent`): Explicit model construction
- **No modal collapse** (`spinoza_no_modal_collapse`): Unlike Scott, contingent truths are possible
- **Scott → Spinoza** (`scott_implies_spinoza`): Scott's axioms entail Spinoza's (Attribute := P)
- **Spinoza ↛ Scott** (`spinoza_not_implies_scott`): Spinoza does not entail Scott (no modal collapse)
- **Spinoza → Malcolm conclusion** (`spinoza_implies_malcolm_conclusion`)
- **Spinoza → Hartshorne conclusion** (`spinoza_implies_hartshorne_style`)

### Oppy's Parody Arguments (11 results)
- **antiGodlike_eq_godlike_dual**: Anti-God-like = God-like with dual positivity
- **dualP_iff_not_pos**: Dual positivity is negation of positivity
- **antiGodlike_has_all_negative**: Anti-God-like entities have all negative properties
- **dual_satisfies_A1**: Dual positivity satisfies A1
- **dual_satisfies_A4**: Dual positivity satisfies A4
- **dual_fails_A2**: A2 does NOT transfer — countermodel pinpointing where the parody breaks
- **scott_no_anti_god**: No anti-God-like entity can exist under Scott's axioms
- **scott_parody_joint_inconsistent**: Scott's and parody axioms are jointly inconsistent
- **parody_structural_symmetry**: Structural symmetry between God-like and anti-God-like
- **pruss_dual_fails_F2**: Pruss's dual fails F2 — parody cannot get off the ground
- **pruss_admits_distinct_predicates**: Pruss admits multiple predicates simultaneously

### Modal Strength Analysis (12 results)
- T1, T2, NegBot, PosTop, Coro hold in **logic K** (no frame conditions)
- Pruss L1, L2 hold in **K**; L5 holds in **S4**
- **scott_T3_fails_without_symmetry**: T3 fails under S4 (countermodel)
- **pruss_T1_in_KB4**: Pruss T1 needs only symmetry and transitivity
- **prussNE_of_identity**: Every individual has necessary existence in Pruss's sense
- **pruss_T1_fails_without_symmetry**: Pruss T1 fails under S4 (countermodel)

### First-Order Modal Logic (11 results)
- **ho_godlike_implies_fo**: HO-Godlike implies FO-Godlike
- **fo_godlike_strictly_weaker**: FO-Godlike does NOT imply HO-Godlike
- **A3_inexpressible_fo**: A3 cannot be faithfully expressed in FOML
- **A3_independent**: A3 is independent of {S5, A1, A2, A4, A5}
- **A3_independence_no_god**: Independence via no-god model family
- **cantor_signature_incomplete**: Cantor's theorem for signatures
- **cantor_signature_incomplete_modal**: Modal Cantor's theorem for signatures
- **godlike_requires_property_quant**: God-likeness requires property quantification
- **A3_is_impredicative**: A3 involves impredicative quantification
- **essence_requires_property_quant**: Essence requires property quantification
- **ho_features_catalogue**: Catalogue of higher-order features used

### Independence Results (6 results)
- **A1 independent** of {S5, A2, A3, A4, A5} (`A1_independent`)
- **A2 independent** of {S5, A1, A3, A4, A5} (`A2_independent`)
- **A3 independent** of {S5, A1, A2, A4, A5} (`A3_independent`, in `FirstOrderModalLogic.lean`)
- **A4 independent** of {S5, A1, A2, A3} (`A4_independent`)
- **A5 independent** of {S5, A1, A2, A3, A4} (`A5_independent`)
- **Anderson's A1 is strictly weaker than Scott's A1** (`Anderson_A1_strictly_weaker`)

#### Axioms equivalent to the conclusion (11 results)
- **positive_of_godlike**: By A1, every property of a God-like individual is positive
- **A2_from_A1_T3**, **A3_from_A1_T3**, **A5_from_A1_A4_T3**: T3 gives back A2, A3 and A5
- **A2_iff_T3**, **A3_iff_T3**, **A4_iff_T3**, **A5_iff_T3**: Given the other four axioms, each is equivalent to T3 (for A4, only in standard semantics; see `henkin_A4_not_from_T3`)
- **scott_iff_A1_A4_T3**: In S5, Scott's axioms are equivalent to A1, A4 and T3 (`henkinScott_iff_A1_A4_T3` in Henkin semantics)
- **A1_not_from_T3**: A1 is not: A2 to A5 and T3 hold in a model in which A1 fails
- **A5_not_from_A1_A2_A3_T3**: Without A4, A5 is not equivalent to T3 either: A1, A2, A3 and T3 hold in a model in which A4 and A5 fail
- **A1_half_iff_T3**: One half of A1 is, given A2, A3 and A5: that a property and its negation are not both positive

### Sobel's and Hájek's Objections (13 results)
- **sobel_box_iff**: □φ ↔ φ — necessity is equivalent to truth
- **sobel_dia_iff**: ◇φ ↔ φ — possibility is equivalent to truth
- **sobel_no_contingency**: ¬(φ w ∧ ∃ v, R w v ∧ ¬φ v) — no contingent truths
- **sobel_modal_trivial**: □φ ↔ ◇φ — necessity and possibility coincide
- **sobel_T3_deflated**: ∃ᴱx. G x at every world — T3 without the □
- **hajek_god_properties_necessary**: God's properties are necessary
- **hajek_all_positive_necessary**: Every positive property is necessarily exemplified
- **hajek_proves_too_much**: Every true proposition is necessary (= modal collapse)
- **hajek_property_rigidity**: God-like entities have identical properties across worlds
- **hajek_no_divine_freedom**: God-like entities have no contingent properties
- **hajek_cross_world_identity**: God-like entities in different worlds share all properties
- **sobel_hajek_worlds_identical**: All accessible worlds are propositionally identical
- **T3_iff_exists**: □(∃ᴱx. G x) ↔ (∃ᴱx. G x) — the □ adds nothing

### Additional Objections: Gaunilo, Kant, Rowe (20 results)

#### Gaunilo's Lost Island (6 results)
- **gaunilo_generalized_parody**: Any predicate satisfying Anselmian axioms yields necessary existence
- **gaunilo_any_anselmian**: The parody works for any `AnselmAxioms` instance
- **gaunilo_scott_parody**: Scott's argument is also a parody template
- **gaunilo_nontrivial_parody**: Distinct predicates can simultaneously satisfy Anselm's axioms
- **gaunilo_response_axioms_not_entailed**: Anselm's axioms for God don't entail axioms for islands
- **gaunilo_conceivability_challenge**: Conceivability (A1) is not a logical triviality

#### Kant's "Existence Is Not a Predicate" (6 results)
- **kant_existence_is_positive**: Existence is automatically positive under Scott's axioms
- **kant_existence_redundant_in_godlike**: Godlike entities automatically exist
- **kant_existence_entailed_by_godlike**: Existence adds no distinguishing information
- **kant_no_type_distinction**: The shallow embedding makes no type distinction between existence and other properties
- **kant_positive_beyond_existence**: Positive properties beyond existence exist
- **kant_existence_not_privileged**: There exist models where existence is trivially universal

#### Rowe's Modal Objection (8 results)
- **rowe_S5_collapse**: ◇□φ → □φ in S5 — possible necessity collapses
- **rowe_S5_equiv**: ◇□φ ↔ □φ — full S5 equivalence
- **rowe_possibility_equiv_necessity**: ◇(∃x. G x) ↔ □(∃x. G x) under A2 in S5
- **rowe_dual_argument**: ◇(¬∃x. G x) → □(¬∃x. G x) — the atheist's mirror argument
- **rowe_dialectical_symmetry**: Theistic and atheistic possibility premises are jointly inconsistent
- **rowe_fails_without_S5**: The argument fails in K (countermodel)
- **rowe_needs_symmetry**: The argument fails in S4 without symmetry (countermodel)
- **rowe_S5_sufficient**: S5 + A2 suffices for ◇∃x.Gx → □∃x.Gx

### Historical Utilities (15 results)
- **NecessaryBeing**: Modal predicate for entities existing in all accessible worlds
- **ContingentBeing**: Modal predicate for entities existing in some but not all worlds
- **ImpossibleBeing**: Modal predicate for entities existing in no accessible world
- **S5_possible_necessary_implies_necessary**: ◇□φ → □φ in S5
- **S5_possible_implies_necessarily_possible**: ◇φ → □◇φ in S5 (axiom 5)
- **S5_necessary_iterates**: □φ → □□φ in S5 (axiom 4)
- **S5_necessary_implies_true**: □φ → φ in S5 (axiom T)
- **S5_true_implies_necessarily_possible**: φ → □◇φ in S5 (axiom B)
- **necessary_or_contingent**: Every existing entity is necessary or contingent
- **necessary_not_contingent**: Necessary beings are not contingent
- **necessary_not_impossible**: Necessary beings are not impossible
- **godlike_is_supreme**: Under Scott's axioms, God-like entities are supreme beings
- **self_caused_iff_necessary**: Self-caused ↔ necessary being
- **independent_implies_self_caused**: Ontological independence implies self-causation
- **godlike_existence_propagates**: Under Scott's axioms, God-like existence propagates to all worlds

### Cross-Variant Comparison

Fourteen axiom systems drawn from the variants are compared at the level of frames. A frame `(W, R, E)`
*supports* a system when some interpretation of its primitive satisfies its axioms;
`s` *frame-entails* `t` when every frame supporting `s` supports `t`. The comparison
falls into five tiers, each strictly stronger than the one below:

    Scott = Leibniz(ext) = Descartes             (modal collapse)
      > Maydole (own premises, MaydoleMPA)        (constant domain, via Barcan)
      > Plantinga = Spinoza = Anderson
          = Fitting = Descartes (Maydole)         (a de re necessary being)
      > Anselm = Malcolm = Hartshorne             (necessary existence de dicto)
      > Leibniz (core system L1–L3)
          = Leibniz (1676 premises)               (possibly something exists)

The Gödelised reading of Maydole (`MaydoleAxiomsGoedelised`, Scott's axioms
relabelled) is not among the eleven; `maydole_goedelised_distance` shows it is strictly
stronger than Maydole's own argument.

- **frame_classification**: `s` frame-entails `t` iff `t.tier.rank ≤ s.tier.rank`; certifies all 121 entries for the eleven systems of `Reconstruction` at once
- **frame_classification_fourteen** (`FrameClassificationExt.lean`): the same statement for the fourteen systems of `ComparedSystem`, which adds Fitting's variant, Maydole's reconstruction of Descartes and Leibniz's 1676 premises; certifies all 196 entries. This is the theorem the paper states
- **Translations of primitives** (`InvariantTranslations.lean`, 39 results): a finer comparison than frame-entailment. (1) Six of the seven systems that are not pointed (Maydole's reconstruction of Descartes, Anselm, Malcolm, Hartshorne, Leibniz's core system and his 1676 premises) are satisfied on every frame of their tier by primitives defined from `R` and `E` alone (`leibnizCore_of_frame`, `leibniz1676_of_frame`, `hartshorne_of_frame`, `anselm_of_frame`, `malcolm_of_frame`, `descartesMaydole_of_frame`). The seventh, Descartes's system with `D3`, follows from Scott's axioms under the identity translation (`scott_implies_descartes`). (2) Each of the seven pointed systems defines a distinguished individual (`scott_pointed`, `leibnizExt_pointed`, `maydole_pointed`, `plantinga_pointed`, `spinoza_pointed`, `anderson_pointed`, `fitting_pointed`) and is conversely satisfied by primitives defined from any distinguished individual (`scott_of_pointed`, `leibnizExt_of_pointed`, `maydole_of_pointed`, `plantinga_of_pointed`, `spinoza_of_pointed`, `anderson_of_pointed`, `fitting_of_pointed`). (3) On the frame with one world and two existing individuals, both Descartes systems have a model fixed by the swap (`sym_descartes`, `sym_descartesMaydole`), and no swap-invariant interpretation satisfies a pointed system (`no_invariant_pointed`, `no_invariant_scott`, `no_invariant_leibnizExt`, `no_invariant_maydole`, `no_invariant_plantinga`, `no_invariant_spinoza`, `no_invariant_anderson`, `no_invariant_fitting`). The step from (3) to "no definable translation" uses that definable translations commute with symmetries; this is the invariance lemma of the paper (Lemma 4.7), proved in `DefinableTranslations.lean`. (4) Without the uniqueness constraint, Plantinga's system is satisfied on every frame of tier 2 by a primitive defined from the frame alone (`plantinga_of_frame`), and it has a swap-invariant model on the symmetric frame (`sym_plantinga`); so it is pointed only because of the added constraint.
- **Definable translations** (`DefinableTranslations.lean`): `invariance` (a symmetry that preserves `R`, `E` and the primitives preserves the value of every closed term); `pointed_defines`, `pointed_defined`, `frame_defined` (the translations of `InvariantTranslations.lean` as closed terms); `interprets_iff` (`s` interprets `t` by closed terms iff the tier of `t` is at most the tier of `s` and, if `t` is pointed, so is `s`); `eleven_pairs` (in 11 of the 196 pairs, `s` frame-entails `t` without interpreting it)
- **Henkin semantics** (`HenkinSemantics.lean`): `henkinScott_iff_tier_three` (with quantifiers over any domains that satisfy comprehension for the object language, a frame supports Scott's system iff it is a frame of tier 3); `henkinScott_collapse`, `henkinScott_constant_domain`; `henkin_not_standard`
- **Henkin countermodels** (`HenkinCountermodels.lean`): `henkin_A4_independent` (a Henkin model of `A1`, `A2`, `A3` and `A5` in which `A4` and modal collapse fail); `henkin_descartes_not_tier_one` (Descartes's system with `D3` is supported by a frame of tier 0 that is not a frame of tier 1); `henkin_descartes_conclusion_fails`; `henkinDescartes_full_iff` (with full domains, the axioms are those of `DescartesAxioms`); `henkin_A4_not_from_T3` and `henkin_T3_needs_A4` (without `A4`, `T3` may be true or false)
- **Henkin ordering** (`HenkinTiers.lean`): `henkinFrame_iff_class` (tiers 0 to 3 keep their frames; Scott's and Leibniz's extended system move to tier 3); `henkin_classification`; `henkinDescartes_of_tier_three`, `henkinDescartes_tier_zero`, `henkin_tier_two_not_descartes` (Descartes's system with `D3` is strictly between tiers 0 and 3, and incomparable with tiers 1 and 2)
- **Descartes's frames in Henkin semantics** (`HenkinDescartesFrames.lean`): `henkinDescartes_iff_descartesFrame` (if only finitely many different domains occur in each cluster, a frame supports Descartes's system with `D3` iff every cluster has a constant nonempty domain, or infinitely many worlds with one and the same nonempty domain); `henkinDescartes_of_descartesFrame` (sufficiency, without the assumption on the number of domains); `henkinDescartes_iff_descartesFrame_of_finite` (finitely many individuals); `henkinDescartes_iff_tier_three` (if all clusters are finite, these are the frames of tier 3)
- **Translations in Henkin semantics** (`HenkinTranslations.lean`): `maydole_of_henkinScott` (in every Henkin model of Scott's system, notions defined in the object language satisfy Maydole's axioms, with the same domains); `scott_not_of_henkinMaydole` (some Henkin model of Maydole's system has domains with which no positivity satisfies Scott's axioms); `henkin_descartes_no_collapse` (Descartes's system with `D3` does not entail modal collapse)
- **systemFrame_iff_tier**, **tierFrame_down**, **tier_separation**: the three ingredients of the classification
- **Tier classes** (`FrameCharacterisation.lean`): `tierFrame_iff_class`, `systemFrame_iff_class` — tier 0: S5 and possibly something exists; 1: S5 and something exists at every world; 2: S5 and a necessary being is possible; 3: S5, constant domain, nonempty domains; 4: R is the identity, nonempty domains. Standard (not Henkin) models
- **Separating consequences**: `scott_collapse`, `leibnizExt_collapse`, `descartes_collapse` (modal collapse on the frame); `mpa_domain` (constant domain); `plantinga_necessary_being`, `spinoza_necessary_being`, `mpa_necessary_being` (a de re necessary being is possible)
- **Partly empty model** (two worlds, one individual existing at one of them): `pe_leibnizCore`, `pe_nothing_at_false`
- **De dicto model** (two worlds, each individual exists only at its own world): `dd_anselm`, `dd_malcolm`, `dd_hartshorne`, `dd_no_necessary_being`, `dd_no_collapse`
- **Contingent model** (two worlds; one individual at both, one at one world only): `ct_plantinga`, `ct_not_constant`
- **De re model** (two worlds, one individual existing at both): `dr_plantinga`, `dr_spinoza`, `dr_maydole`, `dr_no_collapse`
- **Frame-level separations** `*_not_frame_*`: tier one ↛ Plantinga, Spinoza, Maydole, Scott; Plantinga, Spinoza ↛ Maydole, Scott, Leibniz(ext), Descartes; Maydole ↛ Scott, Leibniz(ext), Descartes. The six tier-one/tier-two separations are axiom-free
- **Equivalences within tiers**: `LeibnizExt_iff_Scott`, `scott_implies_descartes` + `descartes_frame_scott`; `plantinga_frame_spinoza`, `spinoza_frame_plantinga`; `anselm_iff_malcolm`, `anselm_iff_hartshorne`, `hartshorne_iff_malcolm`
- **Downward entailments**: `scott_frame_mpa`, `mpa_frame_plantinga`, `scott_implies_plantinga`, `scott_implies_spinoza`, `plantinga_implies_malcolm`; `descartes_implies_{plantinga,anselm,malcolm,hartshorne}_direct` (through world collapse, no extra hypotheses)
- **Under the shared predicate**: Descartes ↛ Leibniz (`descartes_not_implies_leibniz`); the Descartes–Scott equivalence holds at frame level only
- **Leibniz's core system**: `leibnizCore_frame_iff` (a frame supports L1–L3 iff it is S5 and possibly something exists); `leibnizCore_not_frame_anselm`, `leibnizCore_not_frame_scott`, `leibnizCore_not_frame_leibnizExt` (everything from ◇ to □ comes from the extension)
- **Anderson's own system** (`Anderson1990.lean`): G* (essentially all and only the positive properties), Ess*, NE*; `anderson1990_T1`–`T3`, `anderson1990_unique`, `anderson1990_necessary_being`, `anderson1990_no_modal_collapse`; `anderson1990_frame_plantinga`, `plantinga_frame_anderson`. The one-sided reading in `AndersonVariant.lean` (`AndersonOneSidedAxioms`) needs full A1 for T2 and then collapses
- **Maydole's own argument** (`MaydoleMPA.lean`): M1–M3 with supremity defined from a greater-than relation; `mpa_possible`, `mpa_T3` (□∃ᴱ supreme, via Barcan), `maydole_premises_without_barcan` (without Barcan, M1–M3 do not give existence), `mpa_unique`, `mpa_no_modal_collapse`; possibilist reading `mpaP_T3`, `mpaP_supported` (only needs a nonempty domain)
- **Constructive Malcolm T1**, **Malcolm consistency**, **Spinoza Prop. 11 and 14**, **Hartshorne T1**: proved without classical logic
- **Constructive Plantinga → Malcolm**, **Constructive Hartshorne → Malcolm**: entailments proved constructively

### Constructive Analysis
- Constructive re-proofs, checked with `#print axioms`
- S5 axiom schemes, Gödel inconsistency, consistency proofs: **fully constructive**
- Anderson's basic properties (Godlike→Scott-Godlike, □G→□□G): **constructive**
- T1, T3, modal collapse: **proved classically** (our proofs use excluded middle)
- One-sided reading of Anderson, T2/T3/ModalCollapse (with full A1): **proved classically**
- Double-negation translations: constructive content is ¬¬∃ (impossibility of non-existence)
- `T1_implies_em_stable`, `T2_implies_em_stable`, `T3_implies_em_stable`, `possible_existence_implies_em_stable`, `collapse_implies_em_stable`: a constructive proof of T1, T2, T3, possible existence or modal collapse from Scott's axioms would give excluded middle from its double negation
- `constructive_T2_of_A1Disjunctive`: if A1 is written as an exclusive disjunction, T2 has a constructive proof
- `T1_disjunctive_implies_em`, `T3_disjunctive_implies_em`, `collapse_disjunctive_implies_em`: with the disjunctive A1, a constructive proof of T1, T3 or modal collapse would give excluded middle from weak excluded middle and its double negation
- `constructive_T1_dual_possibility`: if possibility is defined as `¬□¬`, T1 has a constructive proof
- `T2_double_negation`, `T3_double_negation`, `collapse_double_negation` (`ClassicalStrength.lean`): with a doubly negated conclusion, T2, T3 and modal collapse have constructive proofs, like T1
- `T1_iff_em`, `T2_iff_em`, `T3_iff_em`, `possible_existence_iff_em`, `collapse_iff_em` (`ClassicalStrength.lean`): each of these statements holds in all models of Scott's axioms if and only if excluded middle holds
- `no_constructive_proof`, `no_constructive_proof_disjunctive` (`NoConstructiveProof.lean`): T1, T2, T3 and modal collapse cannot be derived from Scott's axioms in intuitionistic higher-order logic with extensionality, and T1, T3 and modal collapse not even with the disjunctive A1. The logic is defined as an object, and the proof about it uses classical logic

### Ultrafilter Results (10 results)
- **positiveSets_univ**: The universal set is in the positive filter
- **positiveSets_superset**: Positive sets are closed under supersets
- **positiveSets_inter**: Positive sets are closed under intersection
- **positiveSets_not_empty**: The empty set is not positive
- **positiveSets_ultra**: For every set, either it or its complement is positive
- **positiveSets_compl_not_mem_iff**: Complement membership characterization
- **godlike_mem_of_positive**: God-like entities belong to positive sets
- **positive_of_godlike_mem**: Membership of God-like entities characterizes positivity
- **positiveFilter_eq_principal**: In the presence of a God-like entity g, the ultrafilter is the principal ultrafilter at g
- **rigid_iff_collapse_of_ultrafilter**: If positivity is given by an ultrafilter of sets of individuals at each world, A4 is equivalent to modal collapse (Benzmüller)

### Category-Theoretic Perspective (15 results)
- **positive_preserves_compl**: P preserves complementation: P(Sᶜ) ↔ ¬P(S)
- **positive_preserves_inf**: P preserves finite infimum: P(S ∩ T) ↔ P(S) ∧ P(T)
- **positive_preserves_sup**: P preserves finite supremum: P(S ∪ T) ↔ P(S) ∨ P(T)
- **positive_preserves_top**: P(Set.univ) holds
- **positive_preserves_bot**: ¬P(∅)
- **positive_is_boolean_hom**: P is a Boolean algebra homomorphism (combined statement)
- **positive_representable**: P(S) ↔ g ∈ S — P is representable by the God-like entity (Yoneda-style)
- **representing_object_unique**: Representing objects are unique up to property-indiscernibility
- **propsOf_indivsOf_gc**: Galois connection property for propsOf/indivsOf
- **godlike_in_kernel**: God belongs to the kernel of the positive sets
- **positive_sets_eq_propsOf**: Positive sets = properties of God
- **positive_sets_galois_closed**: Positive sets are Galois-closed
- **positive_ultrafilter_is_eval**: Positive ultrafilter = evaluation at g (Stone duality)
- **stone_point_characterization**: S ∈ ultrafilter ↔ g ∈ S (Stone space point)
- **stone_point_unique**: Stone-dual formulation of monotheism

### Benzmüller–Scott Analysis (18 results)
- **goedelAx_iff_scott**: Benzmüller–Scott numbering equivalent to Scott's axioms
- **GoedelAx_T3**: T3 under Benzmüller–Scott numbering
- **GoedelAx_ModalCollapse**: Modal collapse under Benzmüller–Scott numbering
- **Ax1 = A4**: Axiom numbering correspondence
- **Ax2 = A2**: Axiom numbering correspondence
- **Ax2a = A1**: Axiom numbering correspondence
- **Ax3 = A5**: Axiom numbering correspondence
- **Ax4 = A3**: Axiom numbering correspondence
- **nonpositivity_necessary**: Non-positivity is world-independent (from A1+A4)
- **positivity_world_independent** (flattening): P(φ,w) ↔ P(φ,v) under A1+A4+S5
- **monotheism_from_A1**: Monotheism from A1 alone
- **modal_collapse_from_T3**: Modal collapse from T3+A1+A4 alone
- **A2_from_A1_A4_T3**: A2 is conditionally redundant given T3 (`A2_from_A1_T3` does without A4)
- **godlike_backward**: God-like entities have only positive properties (A1-based)
- **godlike_iff_positive**: God-like ↔ having exactly the positive properties
- **essence_constant_domain**: Essence is domain-independent under constant domains
- **necexistence_constant_domain**: NecExistence under constant domains
- **GoedelAxNumbering_consistent**: Benzmüller–Scott numbering is consistent

### `modal_prover` Benchmark (36 results)
- **bench_K** through **bench_no_T_without_refl**: 36 benchmark goals across 6 categories
- Propositional S5 axioms (7), S5 theorems (8), duality/distribution (6),
  first-order modal (5), ontological argument (6), countermodels (4)
- `modal_prover` unfolds the modal definitions and then tries `tauto`, `aesop` and `simp_all`, alone and in combination; `modal_prover!` also tries to build a model with one world and one individual for consistency goals
- The goals, and the tactic that proves each of them, are in `ModalProverBenchmark.lean`

### Tutorial (5 results)
- **tutorial_main**: God necessarily exists under tutorial axioms
- **tutorial_actual_existence**: God exists in the actual world
- **TutorialAxioms_consistent**: Tutorial axioms are satisfiable
- **tutorial_no_modal_collapse**: Tutorial axioms do not entail modal collapse
- **scott_implies_tutorial**: Scott's axioms entail the tutorial axioms

### Fitting's Extensional Variant (12 results)
- **fittingExt_T1**: Positive (extensional) properties are possibly exemplified
- **fittingExt_posG**: The extension of God-likeness is positive (Fitting's Prop. 11.16; axiom-free proof)
- **fittingExt_T2**: The extension of God-likeness is an essence of any God-like individual
- **fittingExt_T3**: □(∃ᴱx. G x) — at every world a God-like individual exists
- **fittingExt_unique**: At most one individual is God-like at a world
- **fittingExt_necessary_being**: The God-like individual exists at every accessible world
- **FittingExtAxioms_consistent**: Fitting's axioms are satisfiable (axiom-free proof)
- **fittingExt_no_modal_collapse**: Fitting's axioms do NOT entail modal collapse (axiom-free proof)
- **fittingExt_frame_plantinga**: Every frame that supports Fitting's variant supports Plantinga's system
- **plantinga_frame_fittingExt**: Every frame that supports Plantinga's system supports Fitting's variant
- **fittingExt_iff_plantinga**: The two systems have the same frames
- **fittingExt_iff_tier_two**: The frames of Fitting's variant are exactly the frames of tier 2

### Intensional System after Fitting
- **fitting_T1**: Positive intensions are possibly exemplified
- **fitting_Coro**: A God-like entity possibly exists (intensional)
- **fitting_T2**: Godlike is an essence of any God-like entity (intensional)
- **fitting_T3**: □(∃ᴱx. G x) — Necessarily, a God-like entity exists (intensional)
- **fitting_monotheism**: God-like entities share all intension-extensions
- **fitting_intension_rigidity**: Intension-extensions of God-like entities are rigid across worlds
- **fitting_no_general_modal_collapse**: Intensional framework does NOT entail general modal collapse
- **fitting_collapse_of_constant**: A proposition for which there is a constant property is necessary wherever it is true
- **fitting_modal_collapse_surjective**: Modal collapse recovers with surjective extension map
- **fitting_NegBot**: Absurd intensions are not positive
- **FittingAxioms_consistent**: Intensional axioms are satisfiable (axiom-free proof)
- **extensional_adequacy**: Every Scott model lifts to a Fitting model
- **extensional_collapse**: Intensional Godlike = shallow-embedding Godlike under bijective ext
- **intensional_strict_enrichment**: Non-injective ext models exist (genuinely intensional)
- **godlike_intensional_sensitivity**: More intensions can make Godlike harder to satisfy

## Declarations behind the paper "Comparing Ontological Arguments"

Section-by-section list of the declarations and files behind the claims of *Comparing Ontological Arguments: A Machine-Checked Classification*. Section and theorem numbers refer to the manuscript of 1 January 2027. The declarations behind the numbered theorems are also listed in Appendix B of the paper.

- **§2 The embedding and the method.** `ScottAxioms`, `T1`, `Coro`, `T2`, `T3`, `ModalCollapse`, `Monotheism`, `ScottAxioms_consistent`, `ScottVariant.lean`.
- **§3 The variants.**
  - *Gödel's original version*: `Goedel_inconsistent`, `empty_essence_lemma`, `NecEx_absurd`, `GoedelVariant.lean`.
  - *Anderson*: `anderson1990_T3`, `anderson1990_consistent`, `anderson1990_no_modal_collapse`, `Anderson1990.lean`.
  - *Fitting*: `fittingExt_T3`, `FittingExtAxioms_consistent`, `fittingExt_no_modal_collapse`, `FittingExtensional.lean`.
  - *Pruss*: `Pruss_T1`, `PrussAxioms_consistent`, `Pruss_no_modal_collapse`, `PrussVariant.lean`, `Pruss2012_main`, `PrussAxiomsN3_consistent`, `PrussN3_no_modal_collapse`, `Pruss2012Variant.lean`.
  - *Descartes*: `descartesOwn_frame_iff`, `descartes_T1`, `DescartesAxioms_consistent`, `DescartesVariant.lean`; Maydole's reconstruction: `descartesMaydole_DC`, `DescartesMaydoleAxioms_consistent`, `descartesMaydole_no_modal_collapse`, `DescartesMaydole.lean`.
  - *Leibniz*: `Leibniz_Compossibility`, `Leibniz_PossibleExistence`, `LeibnizAxioms_consistent`, `LeibnizAxiomsExt_consistent`, `LeibnizVariant.lean`, `Leibniz1676Axioms_consistent`, `LeibnizQuodEns.lean`.
  - *Spinoza*: `spinoza_prop11`, `spinoza_prop14`, `SpinozaAxioms_consistent`, `spinoza_no_modal_collapse`, `SpinozaVariant.lean`.
  - *Maydole*: `mpa_T3`, `mpa_unique`, `mpa_no_modal_collapse`, `MaydoleMPA.lean`.
  - *Anselm, Malcolm, Hartshorne*: `AnselmAxioms_consistent`, `MalcolmAxioms_consistent`, `HartshorneAxioms_consistent`, `AnselmVariant.lean`, `MalcolmVariant.lean`, `HartshorneVariant.lean`.
  - *Plantinga*: `plantinga_T1`, `PlantingaAxioms_consistent`, `PlantingaUniqueAxioms`, `plantinga_frame_unique`, `PlantingaVariant.lean`.
- **§4.1 Comparing systems at the level of frames** (Definition 4.1). `SystemFrame`, `ComparedFrame`.
- **§4.2 What each tier asks of a frame** (Theorem 4.2). `comparedFrame_iff_class`, `comparedFrame_iff_tier`, `systemFrame_iff_tier`, `tierZero_iff`, `tierOne_iff`, `tierTwo_iff`, `tierThree_iff`, `tierFour_iff`, `FrameClassification.lean`, `FrameClassificationExt.lean`, `FrameCharacterisation.lean`.
  - *A system satisfies the condition of its tier*: `scott_collapse`, `leibnizExt_collapse`, `descartes_collapse`, `mpa_constantDomain`, `mpa_necessary_being`, `plantinga_necessary_being`, `spinoza_necessary_being`, `anderson1990_necessary_being`, `fittingExt_necessary_being`, `descartesMaydole_necessary_being`, `anselm_existsEverywhere`.
  - *A frame with the condition supports the system* (Table 2): `scott_of_pointed`, `leibnizExt_of_pointed`, `maydole_of_pointed`, `plantinga_of_pointed`, `spinoza_of_pointed`, `anderson_of_pointed`, `fitting_of_pointed`, `descartesMaydole_of_frame`, `anselm_of_frame`, `malcolm_of_frame`, `hartshorne_of_frame`, `leibnizCore_of_frame`, `leibniz1676_of_frame`, `descartes_frame_scott`, `fittingExt_iff_tier_two`, `descartesMaydole_iff_tier_two`.
  - *Equivalent axioms within a tier*: `LeibnizExt_iff_Scott`, `anselm_iff_malcolm`, `hartshorne_iff_malcolm`, `scott_implies_descartes`, `descartes_not_implies_leibniz`.
- **§4.3 Four models.** `pe_leibnizCore`, `pe_nothing_at_false`, `dd_anselm`, `dd_no_necessary_being`, `ct_plantinga`, `ct_not_constant`, `dr_plantinga`, `dr_maydole`, `dr_no_collapse`, `Separations.lean`.
- **§4.4 The classification theorem** (Theorem 4.3). `frame_classification_fourteen`, `tierFrame_down`, `tier_separation`, `malcolm_not_frame_plantinga`; systems outside the theorem: `Goedel_inconsistent`, `pruss_frame_iff`, `prussN3_frame_iff`, `pruss_below_tierZero`, `prussNE_of_identity`, `maydole_iff_scott`, `oneSided_collapse`, `oneSided_frame_iff`, `FrameExclusions.lean`.
- **§4.5 Modal collapse in Descartes's system** (Theorem 4.4). `descartes_worlds_collapse`, `descartes_modal_collapse`. The one-world example in which the perfections do not form an ultrafilter is argued in the paper and is not in Lean.
- **§4.6 Maydole's argument.** `mpa_possible`, `mpa_T3`, `mpa_unique`, `mpa_domain`, `mpa_no_modal_collapse`, `maydole_premises_without_barcan`, `mpaP_T3`, `mpaP_supported`, `MaydoleMPA.lean`.
- **§4.7 The Gödel-style core for Leibniz and his 1676 premises.** `Leibniz_Compossibility`, `Leibniz_PossibleExistence`, `leibnizCore_frame_iff`, `leibnizCore_not_frame_anselm`, `leibniz1676_possible_existence`, `leibniz1676_partly_empty`, `leibniz1676_iff_tier_zero`, `LeibnizQuodEns.lean`.
- **§4.8 Translations of primitives** (Definition 4.5, Theorem 4.6, Lemma 4.7, Proposition 4.8). `Pointed`, `System.Interprets`, `interprets_iff`, `eleven_pairs`, `scott_implies_plantinga`, `invariance`, `pointed_defines`, `pointed_defined`, `frame_defined`, `DefinableTranslations.lean`; `*_pointed`, `*_of_pointed`, `*_of_frame`, `sym_descartes`, `sym_descartesMaydole`, `sym_plantinga`, `no_invariant_*`, `InvariantTranslations.lean`.
- **§4.10 Standard and Henkin semantics** (Definition 4.9, Theorem 4.10, Proposition 4.11, Theorem 4.12).
  - *Henkin models*: `HTm`, `Domains`, `Comprehensive`, `FComprehensive`, `HenkinSemantics.lean`.
  - *Scott's system*: `henkinScott_iff_tier_three`, `henkinScott_collapse`, `henkinScott_constant_domain`, `henkin_not_standard`.
  - *The model on sequences of zeros and ones*: `supportDomains_comprehensive`, `no_essence`, `henkin_descartes_not_tier_one`, `henkin_descartes_conclusion_fails`, `HenkinCountermodels.lean`.
  - *The ordering*: `henkinFrame_iff_class`, `henkin_classification`, `henkinDescartes_of_tier_three`, `henkinDescartes_tier_zero`, `henkin_tier_two_not_descartes`, `HenkinTiers.lean`.
  - *Scott and Maydole*: `maydole_of_henkinScott`, `scott_not_of_henkinMaydole`, `HenkinTranslations.lean`.
  - *Collapse in Henkin semantics*: `henkinScott_collapse`, `henkin_descartes_no_collapse`.
  - *The frames of Descartes's system*: `henkinDescartes_iff_descartesFrame`, `henkinDescartes_of_descartesFrame`, `henkinDescartes_iff_tier_three`, `HenkinDescartesFrames.lean`.
- **§5 Objections.** `sobel_box_iff`, `sobel_no_contingency`, `T3_iff_exists`, `SobelHajekObjections.lean`; `rowe_possibility_equiv_necessity`, `AdditionalObjections.lean`. (That file also proves `rowe_dual_argument`, `rowe_dialectical_symmetry` and `rowe_needs_symmetry`, which the paper does not discuss.) That the possibility premise meets Rushby's criterion in all eight systems that have such a premise is argued in the paper and has not been stated as one theorem in Lean.

## Declarations behind the paper "The Axioms of Scott's Ontological Argument"

The same list for the companion paper, *The Axioms of Scott's Ontological Argument: Independence, Classical Logic and Modal Collapse*. Section and theorem numbers refer to the manuscript of 1 January 2027. The declarations behind the numbered theorems are also listed in Appendix A of the paper.

- **§2 Scott's system.** `ScottAxioms`, `T1`, `Coro`, `T2`, `T3`, `ModalCollapse`, `PosTop`, `NegBot`, `Monotheism`, `ScottAxioms_consistent`. (That `A3` is impredicative is not discussed in the paper: `fo_godlike_strictly_weaker`, `A3_inexpressible_fo`, `A3_is_impredicative`, `FirstOrderModalLogic.lean`.)
- **§3.1 Standard semantics** (Theorem 3.1). `A1_independent`, `A2_independent`, `A3_independent`, `A5_independent`, `npUF_no_generator`, `no_ultrafilter_without_A3`, `necExistence_isolates`, `A4_from_A2_A5`, `R_trivial_from_A1_half`, `no_collapse_without_A1_half`, `A4_independent_S4`, `A4_independent` (without `A5`), `IndependenceResults.lean`.
- **§3.2 Henkin semantics** (Definition 3.2, Theorem 3.3). `HTm`, `Comprehensive`, `henkinScott_full_iff`, `supportDomains`, `supportDomains_comprehensive`, `no_essence`, `henkin_A4_independent`, `henkin_A1_not_from_T3`, `henkin_A2_independent`, `henkin_A3_independent`, `henkin_A5_independent`, `henkin_A4_of_worldNaming`, `HenkinSemantics.lean`, `HenkinCountermodels.lean`, `HenkinTiers.lean`.
- **§3.3 Anderson's system** (Remark 3.4). `Anderson_A1_strictly_weaker`, `anderson1990_A4_redundant`, `anderson1990_A5_independent`, `R_trivial_from_A1_half`, `oneSided_collapse`.
- **§3.4 Modal strength: K, S4, S5.** `scott_T1_in_K`, `scott_Coro_in_K`, `scott_T2_in_K`, `scott_T3_in_KB`, `scott_T3_in_K5`, `scott_T3_fails_without_symmetry`, `pruss_L1_in_K`, `pruss_L2_in_K`, `pruss_T1_fails_without_symmetry`, `ModalStrength.lean`. (That file also proves `pruss_T1_in_KB4` and `prussNE_of_identity`, which this paper does not discuss.)
- **§4.2 What can be proved constructively** (Theorem 4.1). `constructive_anselm_proslogion_III`, `AnselmVariant.lean`; `plantinga_T2`, `PlantingaVariant.lean`; `constructive_axiom_M`, `constructive_axiom_B`, `constructive_axiom_4`, `constructive_axiom_5`, `constructive_ScottAxioms_consistent`, `constructive_Goedel_inconsistent`, `constructive_PosTop`, `constructive_NegBot`, `constructive_T1_double_negation`, `anderson1990_T2`, `ConstructiveAnalysis.lean`; `T2_double_negation`, `T3_double_negation`, `collapse_double_negation`, `ClassicalStrength.lean`.
- **§4.3 What cannot be proved constructively** (Theorem 4.2 and Remark 4.3). For part (1): `T1_iff_em`, `T2_iff_em`, `T3_iff_em`, `possible_existence_iff_em`, `collapse_iff_em`, with the models `model_exists`, `model_individuals`, `model_worlds`; for part (2): `A1Disjunctive_of_implied`, `T1_disjunctive`, `T3_disjunctive`, `collapse_disjunctive`, `ClassicalStrength.lean`. Earlier versions of these results, which start from the double negation of excluded middle: `ExcludedMiddle`, `scott_model_of_not_not_em`, `scott_model_T2`, `scott_model_collapse`, `T1_implies_em_stable`, `T2_implies_em_stable`, `T3_implies_em_stable`, `possible_existence_implies_em_stable`, `collapse_implies_em_stable`; for part (2): `A1Disjunctive`, `A1Disjunctive_implies_A1`, `WeakExcludedMiddle`, `A1Disjunctive_of_weak_em`, `T1_disjunctive_implies_em`, `T3_disjunctive_implies_em`, `collapse_disjunctive_implies_em`; for the remark: `constructive_T2_of_A1Disjunctive`, `constructive_T1_dual_possibility`. The theorem itself, about derivations in intuitionistic higher-order logic: `no_constructive_proof`, `no_constructive_proof_disjunctive`, `em_not_derivable`, with soundness (`sound_later`, `sound_now`), the check that the formulas mean the same as `ScottAxioms` (`scott_std`), and the derivation of T2 from the disjunctive A1 (`T2_derivable_disjunctive`), `NoConstructiveProof.lean`.
- **§5 The source of modal collapse: the ultrafilter.** `positiveUltrafilter`, `positive_ultrafilter_is_eval`, `positiveFilter_eq_principal`, `UltrafilterResults.lean`.
- **§5 The source of modal collapse: the generalised intensional system** (Theorem 5.1 and Remark 5.2). `fittingExt_no_modal_collapse`, `fitting_T1`, `fitting_T2`, `fitting_T3`, `fitting_no_general_modal_collapse`, `fitting_collapse_of_constant`, `fitting_modal_collapse_surjective`, `fitting_collapse_without_constant`, `FittingIntensionalLogic.lean`; `rigid_iff_collapse_of_ultrafilter`, `UltrafilterResults.lean`. Here `fitting_*` refers to the generalised intensional system, and `fittingExt_*` to Fitting's own system.
- **§6 Begging the question** (Proposition 6.1). `A2_iff_T3`, `A3_iff_T3`, `A4_iff_T3`, `A5_iff_T3`, `A1_not_from_T3`, `A2_from_A1_T3`, `A3_from_A1_T3`, `A5_not_from_A1_A2_A3_T3`, `A1_half_iff_T3`, `scott_iff_A1_A4_T3`, `henkinScott_iff_A1_A4_T3`, `henkin_A1_not_from_T3`, `henkin_A4_not_from_T3`, `henkin_T3_needs_A4`.

Neither paper discusses Oppy's parody (`OppyParody.lean`), Gaunilo's island and Kant's objection (`AdditionalObjections.lean`), the category-theoretic perspective (`CategoryTheoreticPerspective.lean`) or the cosmological arguments (`ModalCosmologicalArguments.lean`).

## Design Choices

### Shallow Embedding of Modal Logic
Modal propositions are `W → Prop`, not a deep syntax. This follows the
Benzmüller–Paulson methodology and allows direct use of Lean's higher-order
unification and tactic automation. Modal connectives are pointwise liftings
(e.g., `mAnd φ ψ = fun w => φ w ∧ ψ w`), and validity is `∀ w, φ w`.

**Trade-off:** Cannot state completeness/soundness of S5 internally. A deep
embedding would support this but at significantly higher formalization cost.

### S5 via Equivalence Relation
The accessibility relation `R : W → W → Prop` is required to be an equivalence
relation (reflexive, symmetric, transitive). S5 axiom schemes (M, B, 4, 5) are
verified as theorems.

### Free Logic with Actualist Quantifiers
An existence predicate `E : ι → W → Prop` supports actualist quantification,
avoiding the assumption that all entities exist in all worlds. Possibilist
quantifiers are also available for meta-level reasoning.

### Bundled Axiom Systems
Each variant's axioms are bundled into a Lean `structure` (e.g., `ScottAxioms`,
`PrussAxioms`). This provides clean interfaces and makes consistency proofs
natural — constructing an instance demonstrates satisfiability.

### Tactic Cascades Must Be All-or-Nothing
Inside `modal_prover`, `aesop` is invoked as `solve | aesop` rather than bare
`aesop`. The wrapper is load-bearing. Bare `aesop` can make *partial* progress —
introducing variables, splitting a goal — without closing it, and a `first`
combinator reads that partial progress as success, so the later and stronger
branches never run. Forcing `aesop` to close-or-fail with `solve` restores the
intended backtracking. The lesson generalises to any tactic cascade built on
automation that can rewrite a goal without finishing it: combinator-based
fallback is only sound if every branch is all-or-nothing.

### Mathlib Dependency
`ModalLogic.lean`, which defines the embedding, imports only `Mathlib.Tactic`.
Ten other files, among them `ScottVariant.lean`, import full Mathlib.

## Consistency vs. Inconsistency

**Scott's variant is consistent** — proved via `ScottAxioms_consistent` with
an explicit model satisfying all axioms.

**Gödel's original 1970 variant is inconsistent** — proved via
`Goedel_inconsistent`. The inconsistency arises because Gödel's essence
definition does not require that the essential property applies to the entity,
allowing `λx.⊥` to vacuously be an essence of every entity.

Scott's fix adds the conjunct `φ x` to the definition of essence.

## Dependencies

- **Lean**: 4.28.0
- **Mathlib**: v4.28.0 (`ModalLogic.lean` needs only `Mathlib.Tactic`; ten other
  files import full Mathlib)

## Building

```bash
lake exe cache get              # Download the compiled Mathlib files
lake build                      # Build the full project
lake env lean AxiomAudit.lean   # Report the axioms used by each result
```

## Future Directions

- **Deep Embedding**: Implement a deep embedding for soundness/completeness results
- **Computational Model Enumeration**: Systematically enumerate models over small finite frames
- **Non-Classical Logics**: Intuitionistic, paraconsistent, or many-valued modal logic
- **General Modal Logic Library**: Extract `ModalLogic.lean` and `ModalProver.lean` into a standalone library
- **Additional Historical Variants**: Further reconstructions (e.g., Duns Scotus, contemporary variants)

## Documentation

| Document | Contents |
|----------|----------|
| [`CITATION.cff`](CITATION.cff) | Citation metadata (CFF format) |
| [`CITATION.bib`](CITATION.bib) | Citation metadata (BibTeX format) |

## References

- Anselm of Canterbury (1078). *Proslogion*. Chapters II–III.
- Benzmüller, Christoph, and Dana Scott. 2025. “Notes on Gödel’s and Scott’s Variants of the Ontological Argument”. Monatshefte Für Mathematik 208 (4): 569-611. https://doi.org/10.1007/s00605-025-02078-x.
- Pruss, A. R. (2009). "A Gödelian Ontological Argument Improved." *Religious Studies*, 45, 347–353.
- Pruss, A. R. (2012). "A Gödelian Ontological Argument Improved Even More." In *Ontological Proofs Today*, ed. M. Szatkowski, Ontos Verlag, 203–212.
- Anderson, C. A. (1990). "Some emendations of Gödel's ontological proof." *Faith and Philosophy*, 7(3), 291–303.
- Leibniz, G. W. (1676). "Quod Ens Perfectissimum Existit."
- Malcolm, N. (1960). "Anselm's Ontological Arguments." *Philosophical Review*, 69(1), 41–62.
- Hartshorne, C. (1962). *The Logic of Perfection*. La Salle, IL: Open Court.
- Hartshorne, C. (1965). *Anselm's Discovery*. La Salle, IL: Open Court.
- Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to Natural Theology*, ed. W. L. Craig & J. P. Moreland, pp. 553–592.
- Descartes, R. (1641). *Meditations on First Philosophy*, Meditation V.
- Spinoza, B. (1677). *Ethics*. Part I: "Concerning God."
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press, Ch. X.
- Oppy, G. (1996). "Gödelian ontological arguments." *Analysis*, 56(4), 226–230.
- Sobel, J. H. (2004). *Logic and Theism*. Cambridge University Press.
- Hájek, P. (2002). "A new small emendation of Gödel's ontological proof." *Studia Logica*, 71, 149–164.
- Benzmüller, C. & Paulson, L. C. (2013). "Quantified multimodal logics in simple type theory." *Logica Universalis*, 7(1), 7–20.
- Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer.

## Citation

Vromen, H. (2027). *Formalizing the Ontological Proof of the Existence of God in Lean 4* (version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25865135

---

## License

Licensed under the Apache License, Version 2.0.
See [LICENSE](LICENSE) for details.