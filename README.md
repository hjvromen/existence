# Formalizing the Ontological Proof of the Existence of God in Lean 4

[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25865135-blue.svg)](https://doi.org/10.5281/zenodo.25865135)

A Lean 4 formalization of Scott's version of Gödel's ontological argument and of
thirteen other systems drawn from the literature, with results about the axioms of
Scott's system and a comparison of the fourteen systems at the level of frames.

**21,314 lines of Lean 4 in 55 files. No `sorry`. Standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`); `AxiomAudit.lean` prints the axioms of
815 declarations.**

## Main Results

The embedding is shallow: a modal proposition is a function `W → Prop`, a property of
individuals a function `ι → W → Prop`. Quantifiers over individuals are actualist, with
an existence predicate `E`. A system is a Lean `structure` that bundles its axioms.

**Scott's system** (`ScottVariant.lean`, `GoedelVariant.lean`)
- `T1`, `T2`, `T3`, `ModalCollapse`, `Monotheism`, `ScottAxioms_consistent`: the
  argument, modal collapse, and a model.
- `Goedel_inconsistent`: with Gödel's own definition of essence the axioms are
  inconsistent (Benzmüller and Woltzenlogel Paleo 2016).

**The axioms of Scott's system** (`IndependenceResults.lean`, `FirstOrderModalLogic.lean`,
`HenkinCountermodels.lean`, `HenkinTiers.lean`, `ModalStrength.lean`)
- `A1_independent`, `A2_independent`, `A3_independent`, `A5_independent`: each of A1,
  A2, A3 and A5 is independent of the other four axioms.
- `A4_from_A2_A5`: in standard semantics A4 follows from A2 and A5 on symmetric frames.
  `henkin_A4_independent`: in Henkin semantics A4 is independent, and without it modal
  collapse fails. `A4_independent_S4`: so it is in S4. (For A4 and for collapse from
  half of A1, see Lindheim 2026b under Related Work.)
- `A2_iff_T3`, `A3_iff_T3`, `A4_iff_T3`, `A5_iff_T3`, `scott_iff_A1_A4_T3`: given the
  other axioms, each of A2 to A5 is equivalent to the conclusion; `A1_not_from_T3`.
- `scott_T3_in_KB`, `scott_T3_in_K5`, `scott_T3_fails_without_symmetry`: the modal
  logic that T3 needs.

**Classical logic** (`ClassicalStrength.lean`, `NoConstructiveProof.lean`,
`ConstructiveAnalysis.lean`)
- `T1_iff_em`, `T2_iff_em`, `T3_iff_em`, `possible_existence_iff_em`, `collapse_iff_em`:
  each statement holds in all models of Scott's axioms iff excluded middle holds. The
  proofs do not use `Classical.choice`.
- `T2_double_negation`, `T3_double_negation`, `collapse_double_negation`,
  `constructive_T1_double_negation`: the doubly negated statements have constructive
  proofs.
- `no_constructive_proof`, `no_constructive_proof_disjunctive`: T1, T2, T3 and modal
  collapse cannot be derived from Scott's axioms in intuitionistic higher-order logic
  with extensionality. The logic is defined as an object; the proof about it is classical.

**Comparison of fourteen systems** (`FrameClassification.lean`,
`FrameClassificationExt.lean`, `FrameCharacterisation.lean`, `Separations.lean`,
`DefinableTranslations.lean`, `InvariantTranslations.lean`)
- `frame_classification_fourteen`: a frame `(W, R, E)` *supports* a system if some
  interpretation of its primitives satisfies its axioms. System `s` frame-entails `t`
  iff the tier of `t` is at most the tier of `s`, for five tiers:

      Scott = Leibniz (extended) = Descartes         (modal collapse)
        > Maydole (own premises)                      (constant domain)
        > Plantinga = Spinoza = Anderson
            = Fitting = Descartes (Maydole)           (a de re necessary being)
        > Anselm = Malcolm = Hartshorne               (necessary existence de dicto)
        > Leibniz (core) = Leibniz (1676 premises)    (possibly something exists)

- `comparedFrame_iff_class`: each tier as a class of frames.
- `interprets_iff`, `invariance`, `eleven_pairs`: when one system interprets another by
  closed terms; in 11 of the 196 pairs there is frame-entailment without interpretation.

**Henkin semantics** (`HenkinSemantics.lean`, `HenkinTiers.lean`,
`HenkinDescartesFrames.lean`, `HenkinTranslations.lean`)
- `henkinScott_iff_tier_three`, `henkin_classification`: with quantifiers over domains
  that satisfy comprehension, Scott's system moves from the top tier to the tier of a
  constant domain, and the ordering changes accordingly.
- `henkinDescartes_iff_descartesFrame`, `henkin_descartes_no_collapse`: the frames of
  Descartes's system, which then does not entail modal collapse.

[`CATALOGUE.md`](CATALOGUE.md) lists all files with their sizes and the other
declarations, by file. Much of that material is elementary: lemmas of S5,
restatements, and small models.

## The Fourteen Systems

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

Some files state further material that relates to objections in the literature:

| Objection | File | Content |
|---|---|---|
| **Oppy Parody (1996)** | `OppyParody.lean` | Parody constructions; Scott vulnerability; Pruss resistance |
| **Sobel (1987, 2004) & Hájek (2002)** | `SobelHajekObjections.lean` | Modal triviality; argument "proves too much" |
| **Gaunilo, Kant & Rowe** | `AdditionalObjections.lean` | Lost Island parody; existence not a predicate; S5 question-begging |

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
| `FirstOrderModalLogic.lean` | Positivity restricted to a signature of property symbols; independence of A3 |
| `ConstructiveAnalysis.lean` | Constructive re-proofs; classical/constructive boundary |
| `ClassicalStrength.lean` | T1, T2, T3 and modal collapse are each equivalent to excluded middle; their double negations have constructive proofs |
| `NoConstructiveProof.lean` | Intuitionistic higher-order logic as an object, with a soundness proof for two-stage Kripke models: T1, T2, T3 and modal collapse cannot be derived from Scott's axioms |
| `BenzmullerScottAnalysis.lean` | Axiom numbering correspondence; Kanckos–Lethen analysis; flattening |
| `IndependenceResults.lean` | Independence of axioms via countermodels |
| `UltrafilterResults.lean` | Positive properties form a Mathlib `Ultrafilter` |
| `BooleanStructure.lean` | Positivity of sets commutes with the Boolean operations; with a God-like individual `g`, a set is positive iff it contains `g` |
| `FittingIntensionalLogic.lean` | An intensional system after Fitting (abstract intensions with an extension map; not Fitting's own variant, for which see `FittingExtensional.lean`); no general modal collapse; extensional adequacy |
| `ModalCosmologicalArguments.lean` | Pruss's BCCF argument; Koons's causal axioms; connection to ontological argument |
| `ModalProver.lean` | `modal_prover` tactic; bounded model search for propositional S5 |
| `ModalProverBenchmark.lean` | Benchmark of `modal_prover`: 36 goals in six categories |
| `Tutorial.lean` | Step-by-step tutorial for formalizing new ontological argument variants |
| `SobelHajekObjections.lean` | Sobel's modal triviality; Hájek's "proves too much" |
| `AdditionalObjections.lean` | Statements related to Gaunilo's island, Kant's objection and Rowe's modal objection |


## Trust

`lake env lean AxiomAudit.lean` prints the axioms of 815 declarations; the output is
in [`ci/audit_output.txt`](ci/audit_output.txt), and the CI run fails if the output
differs from that file or names an axiom other than the three standard ones. Where this
README or a Lean file says that a proof is constructive, it means that the audit shows
no `Classical.choice` for it.

The tactic `modal_prover` and the bounded model search in `ModalProver.lean` are
conveniences; every theorem proved with the tactic is checked by the kernel like any
other, and no theorem depends on the model search.

## Design Choices

### Shallow Embedding of Modal Logic
Modal propositions are `W → Prop`, not a deep syntax. This follows the
Benzmüller–Paulson methodology and allows direct use of Lean's higher-order
unification and tactic automation. Modal connectives are pointwise liftings
(e.g., `mAnd φ ψ = fun w => φ w ∧ ψ w`), and validity is `∀ w, φ w`.

**Trade-off:** derivability cannot be stated in a shallow embedding. Where it is
needed, the object language is defined as a Lean type: the terms of the modal
language in `HenkinSemantics.lean`, and intuitionistic higher-order logic with its
proof rules and a soundness proof in `NoConstructiveProof.lean`.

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
Ten other files import full Mathlib.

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
- **Mathlib**: v4.28.0

## Building

```bash
lake exe cache get              # Download the compiled Mathlib files
lake build                      # Build the full project
lake env lean AxiomAudit.lean   # Report the axioms used by each result
```

## Related Work

- The embedding follows Benzmüller and Paulson (2013) and the Isabelle/HOL
  formalizations of Benzmüller and Woltzenlogel Paleo (2014, 2016), who found with
  Leo-II that Gödel's own axioms are inconsistent and that T3 holds in KB. Scott's
  system is taken from Benzmüller and Scott (2025).
- Björn Lindheim's Lean 4 development (Lindheim 2026a, 2026b; October 2026) has,
  before this repository, the independence of A4 in a Henkin model of the same kind,
  the failure of T3 without A4, and modal collapse from half of A1. The results here
  were found independently. Benzmüller (2026) uses the same frame and domains.
  Lozano-Robledo (2026) is another Lean 4 formalization of Gödel's argument.
- Anderson's system was mechanised by Benzmüller and Fuenmayor (2020); the analysis of
  modal collapse follows Kanckos and Lethen (2021); the criterion for begging the
  question is Rushby's (2018).

## References

- Anderson, C. A. (1990). "Some emendations of Gödel's ontological proof." *Faith and Philosophy*, 7(3), 291–303.
- Anselm of Canterbury (1078). *Proslogion*. Chapters II–III.
- Benzmüller, C. (2026). "Proofs without nominals: Gödel's ontological argument, its shallow embedding, and the open questions of the Monatshefte notes." arXiv:2609.36279.
- Benzmüller, C., & Fuenmayor, D. (2020). "Computer-supported analysis of positive properties, ultrafilters and modal collapse in variants of Gödel's ontological argument." *Bulletin of the Section of Logic*, 49(2), 127–148.
- Benzmüller, C., & Paulson, L. C. (2013). "Quantified multimodal logics in simple type theory." *Logica Universalis*, 7(1), 7–20.
- Benzmüller, C., & Scott, D. (2025). "Notes on Gödel's and Scott's variants of the ontological argument." *Monatshefte für Mathematik*, 208(4), 569–611. https://doi.org/10.1007/s00605-025-02078-x
- Benzmüller, C., & Woltzenlogel Paleo, B. (2014). "Automating Gödel's ontological proof of God's existence with higher-order automated theorem provers." In *ECAI 2014*, 93–98.
- Benzmüller, C., & Woltzenlogel Paleo, B. (2016). "The inconsistency in Gödel's ontological argument: a success story for AI in metaphysics." In *IJCAI 2016*, 936–942.
- Descartes, R. (1641). *Meditations on First Philosophy*, Meditation V.
- Fitting, M. (2002). *Types, Tableaus, and Gödel's God*. Kluwer.
- Hájek, P. (2002). "A new small emendation of Gödel's ontological proof." *Studia Logica*, 71, 149–164.
- Hartshorne, C. (1962). *The Logic of Perfection*. La Salle, IL: Open Court.
- Hartshorne, C. (1965). *Anselm's Discovery*. La Salle, IL: Open Court.
- Kanckos, A., & Lethen, T. (2021). "The development of Gödel's ontological proof." *The Review of Symbolic Logic*, 14(4), 1011–1029. https://doi.org/10.1017/S1755020319000479
- Koons, R. C. (1997). "A new look at the cosmological argument." *American Philosophical Quarterly*, 34(2), 193–211.
- Leibniz, G. W. (1676). "Quod Ens Perfectissimum Existit."
- Lindheim, B. (2026a). "A certified map of variants of Gödel's ontological argument." 19 October 2026. https://kodakodapa.github.io/autoresearch-findings/findings/ontological-variant-map.html
- Lindheim, B. (2026b). *Autoresearch-findings, programme 'ontological'*. Lean 4 development, commit c62ee37, October 2026. https://github.com/kodakodapa/autoresearch-findings
- Lozano-Robledo, Á. (2026). *Gödel's Ontological Argument in Lean 4: The 1970 Inconsistency, Modal Collapse, and the Emendations*. https://github.com/alozanoroble/godel-ontological-lean
- Malcolm, N. (1960). "Anselm's ontological arguments." *Philosophical Review*, 69(1), 41–62.
- Maydole, R. (2009). "The ontological argument." In *The Blackwell Companion to Natural Theology*, ed. W. L. Craig & J. P. Moreland, 553–592.
- Oppy, G. (1996). "Gödelian ontological arguments." *Analysis*, 56(4), 226–230.
- Plantinga, A. (1974). *The Nature of Necessity*. Oxford: Clarendon Press, Ch. X.
- Pruss, A. R. (2009). "A Gödelian ontological argument improved." *Religious Studies*, 45, 347–353.
- Pruss, A. R. (2012). "A Gödelian ontological argument improved even more." In *Ontological Proofs Today*, ed. M. Szatkowski, Ontos Verlag, 203–212.
- Rowe, W. L. (1976). "The ontological argument and question-begging." *International Journal for Philosophy of Religion*, 7(4), 425–432.
- Rushby, J. (2018). "A mechanically assisted examination of begging the question in Anselm's ontological argument." *Journal of Applied Logics*, 5(7), 1473–1497.
- Sobel, J. H. (1987). "Gödel's ontological proof." In *On Being and Saying: Essays for Richard Cartwright*, ed. J. J. Thomson. MIT Press.
- Sobel, J. H. (2004). *Logic and Theism*. Cambridge University Press.
- Spinoza, B. (1677). *Ethics*. Part I: "Concerning God."

## Citation

Vromen, H. (2027). *Formalizing the Ontological Proof of the Existence of God in Lean 4* (version 1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25865135

## License

Licensed under the Apache License, Version 2.0.
See [LICENSE](LICENSE) for details.
