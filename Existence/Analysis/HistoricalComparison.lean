import Existence.Variants.SpinozaVariant
import Existence.Variants.AnselmVariant

/-!
# Cross-Variant Comparison and Classification

This file provides a unified cross-cutting analysis of all fourteen formalized
variants of the ontological argument. It serves three purposes:

1. **Logical relationship map** — collects and re-exports all inter-variant
   entailment and non-entailment results into a single reference point.
2. **Modal collapse classification** — systematically classifies each variant
   as to whether it entails modal collapse (φ → □φ).
3. **Unified existence theorem catalogue** — shows that all variants reach the
   same conclusion (□(∃ᴱx. G x)) despite very different axiom systems.

## Logical Relationships

The entailments below are stated under particular translations of one system's
primitive into another's. The comparison as a whole is certified at the level of
frames in `FrameClassification.lean`: a system frame-entails another when every
frame that supports the first supports the second. The nine comparable systems
fall into three tiers, each strictly above the next:

```
Tier three:  Scott = Maydole = Leibniz(ext) = Descartes     (modal collapse)
                                 ↓
Tier two:    Plantinga = Spinoza                             (a de re necessary being)
                                 ↓
Tier one:    Anselm = Malcolm = Hartshorne                   (necessary existence de dicto)
```

## Modal Collapse Classification

| Variant           | Modal Collapse? | Reason                                        |
|-------------------|-----------------|-----------------------------------------------|
| Scott             | **Yes**         | `ModalCollapse` in `ScottVariant.lean`         |
| Gödel             | N/A (inconsistent) | `Goedel_inconsistent`                     |
| Anderson          | **Yes**         | `Anderson_ModalCollapse`                       |
| Maydole           | **Yes**         | Equivalent to Scott                            |
| Leibniz (ext)     | **Yes**         | Equivalent to Scott                            |
| Descartes (modal) | **Yes**         | World collapse from D1–D3 alone                |
| Plantinga         | **No**          | `plantinga_no_modal_collapse`                  |
| Anselm            | **No**          | `anselm_no_modal_collapse`                     |
| Malcolm           | **No**          | `malcolm_no_modal_collapse`                    |
| Hartshorne        | **No**          | `hartshorne_no_modal_collapse`                 |
| Spinoza           | **No**          | `spinoza_no_modal_collapse`                    |
| Pruss (2009)      | **No**          | `Pruss_no_modal_collapse`                      |
| Pruss (2012)      | **No**          | (inherits from 2009)                           |

## References

See individual variant files for detailed references.
-/

open Modal

/-! ## Section 1: Entailment Results (Collected)

These theorems are proved in their respective variant files and re-exported
here for convenient reference. Each `#check` confirms the theorem exists and
has the expected type. -/

section Entailments

-- Scott ↔ Maydole (MaydoleVariant.lean)
#check @maydole_iff_scott
#check @scott_implies_maydole
#check @maydole_implies_scott

-- Maydole → Malcolm (MaydoleVariant.lean)
#check @maydole_implies_malcolm

-- Maydole → Hartshorne (MaydoleVariant.lean)
#check @maydole_implies_hartshorne

-- Maydole → Plantinga (MaydoleVariant.lean)
#check @maydole_implies_plantinga

-- Malcolm ↛ Maydole (MaydoleVariant.lean)

-- Plantinga → Malcolm (MalcolmVariant.lean)
#check @plantinga_implies_malcolm

-- Plantinga → Hartshorne (HartshorneVariant.lean)
#check @plantinga_implies_hartshorne

-- Hartshorne ↔ Malcolm (HartshorneVariant.lean)
#check @hartshorne_iff_malcolm
#check @hartshorne_implies_malcolm
#check @malcolm_implies_hartshorne

-- Hartshorne ↛ Plantinga (HartshorneVariant.lean)

-- Malcolm ↛ Plantinga (MalcolmVariant.lean)

-- Anselm ↔ Hartshorne ↔ Malcolm (AnselmVariant.lean)
#check @anselm_iff_hartshorne
#check @anselm_iff_malcolm
#check @anselm_implies_hartshorne
#check @hartshorne_implies_anselm
#check @anselm_implies_malcolm
#check @malcolm_implies_anselm

-- Plantinga → Anselm (AnselmVariant.lean)
#check @plantinga_implies_anselm

-- Anselm ↛ Plantinga (AnselmVariant.lean)

-- Scott → Anselm (AnselmVariant.lean)
#check @scott_implies_anselm

-- Anselm ↛ Scott (AnselmVariant.lean)

-- Maydole → Anselm (AnselmVariant.lean)
#check @maydole_implies_anselm

-- Descartes ← Leibniz, Scott, Maydole (DescartesVariant.lean)
#check @leibniz_implies_descartes
#check @scott_implies_descartes
#check @maydole_implies_descartes

-- Descartes ↛ Leibniz, Maydole (DescartesVariant.lean)
#check @descartes_not_implies_leibniz
#check @descartes_not_implies_maydole

-- Descartes → Malcolm, Hartshorne, Plantinga (with extra axioms)
#check @descartes_implies_malcolm
#check @descartes_implies_hartshorne
#check @descartes_implies_plantinga

-- Scott → Spinoza (SpinozaVariant.lean)
#check @scott_implies_spinoza

-- Spinoza ↛ Scott (SpinozaVariant.lean)
#check @spinoza_not_implies_scott

-- Scott ↔ Leibniz (LeibnizVariant.lean)
#check @LeibnizExt_iff_Scott

end Entailments

/-! ## Section 2: Modal Collapse Classification

We collect all modal collapse and no-modal-collapse results. -/

section ModalCollapseClassification

-- Variants WITH modal collapse
#check @ModalCollapse          -- Scott
#check @maydole_modal_collapse -- Maydole (via Scott)

-- Variants WITHOUT modal collapse
#check @anselm_no_modal_collapse
#check @malcolm_no_modal_collapse
#check @hartshorne_no_modal_collapse
#check @spinoza_no_modal_collapse

end ModalCollapseClassification

/-! ## Section 3: Unified Existence Theorems

All variants reach the conclusion □(∃ᴱx. G x) (or its equivalent with
variant-specific God predicates). We collect them here as a unified
reference. -/

section ExistenceTheorems

-- Scott: □(∃ᴱx. Godlike P x)
#check @T3

-- Maydole: □(∃ᴱx. SupremelyPerfect Perfection x)
#check @maydole_T3

-- Malcolm: ∀ w v, R w v → ∃ x, E x v ∧ G x v
#check @malcolm_T1

-- Hartshorne: ∀ w v, R w v → ∃ x, E x v ∧ G x v
#check @hartshorne_T1

-- Spinoza: ∀ v, R w v → ∃ x, E x v ∧ SpinozaGod E Attribute x v
#check @spinoza_prop11

-- Descartes (modal): □(∃ᴱx. SupremelyPerfect Perfection x)
#check @descartes_T1

-- Anselm: □(∃ᴱx. G x) — Proslogion III
#check @anselm_proslogion_III

-- Anselm: ∃ᴱx. G x — Proslogion II
#check @anselm_proslogion_II

-- Plantinga: □(∃ᴱx. MaxGreat R E MaxExcellent x)
#check @plantinga_T1

-- Leibniz (extended): □(∃ᴱx. Godlike P x)
#check @Leibniz_NecessaryExistence

end ExistenceTheorems

/-! ## Section 4: Consistency Results

All consistent variants have explicit model constructions. -/

section ConsistencyResults

#check @ScottAxioms_consistent
#check @MalcolmAxioms_consistent
#check @HartshorneAxioms_consistent
#check @MaydoleAxiomsGoedelised_consistent
#check @SpinozaAxioms_consistent
#check @AnselmAxioms_consistent
#check @PlantingaAxioms_consistent

end ConsistencyResults

/-! ## Section 5: Additional Cross-Variant Relationships

Here we prove cross-variant relationships not already established in individual
variant files. -/

/-- **Spinoza → Malcolm (as axiom system)**: Spinoza's axioms entail Malcolm's axioms
    when the God-predicate is taken to be `SpinozaGod E Attribute`. Since Spinoza's
    Prop. 11 gives necessary existence of God in all accessible worlds, both of
    Malcolm's axioms (M1 and M2) follow. -/
theorem spinoza_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) :
    MalcolmAxioms W ι R E (SpinozaGod E Attribute) where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  impossible_or_necessary := fun w => Or.inr (fun v hv => spinoza_prop11 SA w v hv)
  possibility := fun w => ⟨w, SA.R_refl w, spinoza_prop11 SA w w (SA.R_refl w)⟩

/-- **Spinoza → Hartshorne (as axiom system)**: Spinoza's axioms entail Hartshorne's
    axioms when the God-predicate is taken to be `SpinozaGod E Attribute`. -/
theorem spinoza_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) :
    HartshorneAxioms W ι R E (SpinozaGod E Attribute) :=
  malcolm_implies_hartshorne (spinoza_implies_malcolm SA)

/-- **Spinoza ↛ Maydole**: Spinoza's axioms do not entail Maydole's axioms.
    Since Maydole is equivalent to Scott and Scott entails modal collapse,
    but Spinoza does not entail modal collapse, Spinoza cannot entail Maydole. -/
theorem spinoza_not_implies_maydole' :
    ∃ (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Attribute : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E Attribute ∧
      ¬ ∃ Perfection, MaydoleAxiomsGoedelised W ι R E Perfection := by
  obtain ⟨W, ι, R, E, Attr, hSpin, φ, w, hw, v, hv, hnv⟩ := spinoza_no_modal_collapse
  exact ⟨W, ι, R, E, Attr, hSpin, fun ⟨P, hM⟩ => hnv (maydole_modal_collapse hM φ w hw v hv)⟩

/-! ## Section 6: Transitivity Chains

Composite entailment chains that follow from individual steps. -/

/-- **Scott → Malcolm**: Scott's axioms entail Malcolm's (via Maydole). -/
theorem scott_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    MalcolmAxioms W ι R E (Godlike P) :=
  maydole_implies_malcolm (scott_implies_maydole SA)

/-- **Scott → Hartshorne**: Scott's axioms entail Hartshorne's (via Maydole). -/
theorem scott_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (SA : ScottAxioms W ι R E P) :
    HartshorneAxioms W ι R E (Godlike P) :=
  maydole_implies_hartshorne (scott_implies_maydole SA)

/-- **Leibniz (ext) → Malcolm**: Extended Leibniz axioms entail Malcolm's. -/
theorem leibniz_ext_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxiomsExt W ι R E P) :
    MalcolmAxioms W ι R E (Godlike P) :=
  scott_implies_malcolm (LeibnizExt_iff_Scott.mp LA)

/-- **Leibniz (ext) → Hartshorne**: Extended Leibniz axioms entail Hartshorne's. -/
theorem leibniz_ext_implies_hartshorne {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxiomsExt W ι R E P) :
    HartshorneAxioms W ι R E (Godlike P) :=
  scott_implies_hartshorne (LeibnizExt_iff_Scott.mp LA)

/-- **Leibniz (ext) → Anselm**: Extended Leibniz axioms entail Anselm's. -/
theorem leibniz_ext_implies_anselm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxiomsExt W ι R E P) :
    AnselmAxioms W ι R E (Godlike P) :=
  scott_implies_anselm (LeibnizExt_iff_Scott.mp LA)

/-- **Leibniz (ext) → Spinoza**: Extended Leibniz axioms entail Spinoza's. -/
theorem leibniz_ext_implies_spinoza {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (LA : LeibnizAxiomsExt W ι R E P) :
    SpinozaAxioms W ι R E P :=
  scott_implies_spinoza (LeibnizExt_iff_Scott.mp LA)

/-! ## Section 7: Strength Ordering Summary

The strength ordering is certified at the level of frames by
`FrameClassification.frame_classification`, with every strictness proved by a
separating consequence in `Separations.lean`:

```
Tier three:  Scott = Maydole = Leibniz(ext) = Descartes     (modal collapse)
                                 ↓
Tier two:    Plantinga = Spinoza                             (a de re necessary being)
                                 ↓
Tier one:    Anselm = Malcolm = Hartshorne                   (necessary existence de dicto)
```
-/

/-! ## Section 8: Constructive Status of Historical Variants

Classification of which results from the five historical variants hold
constructively (without `Classical.choice`). -/

section ConstructiveHistorical

/-
### Constructive Results (no Classical.choice needed)

| Result | Variant | Why constructive |
|--------|---------|-----------------|
| `malcolm_T1` | Malcolm | Case split on M1 disjunction (given as hypothesis) |
| `MalcolmAxioms_consistent` | Malcolm | Explicit model construction |
| `malcolm_no_modal_collapse` | Malcolm | Explicit countermodel |
| `plantinga_implies_malcolm` | Malcolm | Direct axiom transfer |
| `hartshorne_T1` | Hartshorne | Direct from H1 + H2 + S5 frame properties |
| `HartshorneAxioms_consistent` | Hartshorne | Explicit model construction |
| `hartshorne_no_modal_collapse` | Hartshorne | Explicit countermodel |
| `hartshorne_implies_malcolm` | Hartshorne | Direct axiom transformation |
| `anselm_proslogion_II` | Anselm | Direct from A1 + A2 + S5 frame properties |
| `anselm_proslogion_III` | Anselm | Direct from A1 + A2 + S5 frame properties |
| `AnselmAxioms_consistent` | Anselm | Explicit model construction |
| `anselm_no_modal_collapse` | Anselm | Explicit countermodel |
| `anselm_implies_hartshorne` | Anselm | Direct axiom correspondence |
| `hartshorne_implies_anselm` | Anselm | Direct axiom correspondence |
| `anselm_implies_malcolm` | Anselm | Via Hartshorne |
| `malcolm_implies_anselm` | Anselm | Via Hartshorne |
| `MaydoleAxiomsGoedelised_consistent` | Maydole | One-world model of Scott |
| `SpinozaAxioms_consistent` | Spinoza | Explicit model construction |
| `spinoza_no_modal_collapse` | Spinoza | Explicit countermodel |
| `spinoza_prop11` | Spinoza | Direct from S_prop7 + S_possible_substance + S5 |
| `spinoza_prop14` | Spinoza | Direct from S_prop5 |
| `DescartesAxiomsClassical_consistent` | Descartes | Explicit model construction |
| `DescartesAxioms_consistent` | Descartes | Explicit model construction |

### Classical Results (require Classical.choice / LEM)

| Result | Variant | Classical ingredient |
|--------|---------|---------------------|
| `malcolm_implies_hartshorne` | Hartshorne | case split uses classical |
| `maydole_T1, T2, T3` | Maydole | Via Scott (inherently classical) |
| `maydole_modal_collapse` | Maydole | Via Scott's modal collapse |
| `maydole_P6_redundant` | Maydole | `by_contra`, `push_neg` |
| `descartes_T1` | Descartes | Via Maydole/Scott |
| `descartes_worlds_collapse` | Descartes | Classical reasoning in world discrimination |
| `descartes_modal_collapse` | Descartes | From world collapse |
| `scott_implies_spinoza` | Spinoza | Uses `ModalCollapse` (classical) |
-/

/-- **Malcolm's T1 is constructive**: The main theorem of Malcolm's argument can
    be proved without classical reasoning. The key is that M1 (impossible or
    necessary) is given as a disjunction, so case splitting is constructive. -/
theorem constructive_malcolm_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (MA : MalcolmAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hv
  obtain ⟨v₀, hv₀R, x₀, hx₀⟩ := MA.possibility w
  cases MA.impossible_or_necessary w with
  | inl h_imp => exact absurd ⟨x₀, hx₀⟩ (h_imp v₀ hv₀R)
  | inr h_nec => exact h_nec v hv

#print axioms constructive_malcolm_T1

/-- **Malcolm's consistency is constructive**: The model construction uses no
    classical reasoning. -/
theorem constructive_MalcolmAxioms_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
    MalcolmAxioms W ι R E G := by
  exact ⟨PUnit, PUnit, fun _ _ => True, fun _ _ => True, fun _ _ => True,
    { R_refl := fun _ => trivial
      R_symm := fun _ _ _ => trivial
      R_trans := fun _ _ _ _ _ => trivial
      impossible_or_necessary := fun _ => Or.inr (fun _ _ => ⟨(), trivial, trivial⟩)
      possibility := fun _ => ⟨(), trivial, (), trivial, trivial⟩ }⟩

#print axioms constructive_MalcolmAxioms_consistent

/-- **Spinoza's Prop. 11 is constructive**: The necessary existence of God follows
    from the axioms using only S5 frame properties (transitivity, symmetry) without
    classical reasoning. -/
theorem constructive_spinoza_prop11 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) (w : W) :
    ∀ v, R w v → ∃ x, E x v ∧ SpinozaGod E Attribute x v := by
  intro v hv
  obtain ⟨v₀, hv₀R, x₀, hx₀⟩ := SA.S_possible_substance w
  have hRv₀v : R v₀ v := SA.R_trans v₀ w v (SA.R_symm w v₀ hv₀R) hv
  have hSub := SA.S_prop7 v₀ x₀ hx₀ v hRv₀v
  exact ⟨x₀, hSub.1, hSub⟩

#print axioms constructive_spinoza_prop11

/-- **Spinoza's Prop. 14 (uniqueness) is constructive**: Substance monism follows
    directly from S_prop5 without classical reasoning. -/
theorem constructive_spinoza_prop14 {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Attribute : (ι → W → Prop) → W → Prop}
    (SA : SpinozaAxioms W ι R E Attribute) (w : W) (x y : ι)
    (hx : SpinozaSubstance E Attribute x w) (hy : SpinozaSubstance E Attribute y w) :
    x = y :=
  SA.S_prop5 w x y hx hy

#print axioms constructive_spinoza_prop14

/-- **Hartshorne's T1 is constructive**: The main theorem follows from H1, H2, and
    S5 frame properties without classical reasoning. -/
theorem constructive_hartshorne_T1 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (HA : HartshorneAxioms W ι R E G) :
    ∀ w : W, ∀ v, R w v → ∃ x, E x v ∧ G x v := by
  intro w v hv
  obtain ⟨v₀, hv₀R, hv₀G⟩ := HA.H2 w
  have h_nec := HA.H1 v₀ hv₀G
  exact h_nec v (HA.R_trans v₀ w v (HA.R_symm w v₀ hv₀R) hv)

#print axioms constructive_hartshorne_T1

/-- **Plantinga → Malcolm is constructive**: The derivation transfers axioms
    directly without classical reasoning. -/
theorem constructive_plantinga_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {MaxExcellent : ι → W → Prop}
    (PA : PlantingaAxioms W ι R E MaxExcellent) :
    MalcolmAxioms W ι R E (MaxGreat R E MaxExcellent) where
  R_refl := PA.R_refl
  R_symm := PA.R_symm
  R_trans := PA.R_trans
  impossible_or_necessary := fun w => Or.inr (fun v hv => plantinga_T2 PA w v hv)
  possibility := PA.possibility

#print axioms constructive_plantinga_implies_malcolm

/-- **Hartshorne → Malcolm is constructive**: The axiom transformation is direct.
    We always take the "necessary" disjunct: H2 gives a world v₀ with God,
    H1 gives necessity from v₀, and S5 propagates to all worlds. -/
theorem constructive_hartshorne_implies_malcolm {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → W → Prop}
    (HA : HartshorneAxioms W ι R E G) :
    MalcolmAxioms W ι R E G where
  R_refl := HA.R_refl
  R_symm := HA.R_symm
  R_trans := HA.R_trans
  impossible_or_necessary := fun w => Or.inr (fun v hv => by
    obtain ⟨v₀, hv₀R, hv₀G⟩ := HA.H2 w
    exact HA.H1 v₀ hv₀G v (HA.R_trans v₀ w v (HA.R_symm w v₀ hv₀R) hv))
  possibility := HA.H2

#print axioms constructive_hartshorne_implies_malcolm

-- Anselm's constructive results are proved in AnselmVariant.lean:
#check @constructive_anselm_proslogion_III
#check @constructive_anselm_proslogion_II
#check @constructive_AnselmAxioms_consistent

end ConstructiveHistorical

/-! ## The comparison diagram

The certified comparison of the nine comparable reconstructions now lives in
`FrameClassification.lean` (`FrameClassification.frame_classification`), which
states entailment at the level of frames and proves every strictness by a
separating consequence (`Separations.lean`). -/
