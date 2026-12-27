/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.HistoricalComparison
import Existence.Variants.MaydoleMPA

/-!
# Separations by consequence

The non-entailment theorems that once certified the comparison diagram left the
primitive of the target system free, so that the prover may choose it adversarially
(typically `fun _ _ => False`). Such a theorem shows only that two axiom systems
over disjoint vocabularies do not entail one another, which holds in either
direction and says nothing about strength.

This file restates each strictness of the ordering in the **frame-level** form

  `∃ W ι R E X, XAxioms W ι R E X ∧ ¬ ∃ Y, YAxioms W ι R E Y`,

that is, there is a model of the weaker system on whose frame `(W, R, E)` *no*
interpretation of the stronger system's primitive satisfies the stronger axioms.
Each is proved by a **separating consequence**: a condition on the frame alone,
which the stronger system entails for every interpretation of its primitive, and
which the model violates.

Four consequences do all the separating work, each defined below as a named
predicate.

* `ExistsEverywhere E`: at every world something exists (necessary existence
  *de dicto*). Entailed by every system except Leibniz's own.
* `ModalCollapseOn R`: every proposition true at a world is true at every
  accessible world. Entailed by Scott, the Gödelised Maydole, extended Leibniz and
  Descartes.
* `NecessaryBeingPossible R E`: from every world some accessible world has an
  individual existing at every world accessible from it, a *de re* necessary
  being. Entailed by Plantinga, Spinoza and Anderson.
* `ConstantDomain R E`: whatever exists at a world exists at every world
  accessible from it. Entailed by Maydole's own argument.

The first two models are these.

* The *de dicto* model: two mutually accessible worlds, each with its own
  individual. Something exists at every world, but nothing exists at every world.
  Anselm, Malcolm and Hartshorne hold; there is no necessary being.
* The *de re* model: two mutually accessible worlds and one individual existing at
  both. Plantinga and Spinoza hold; modal collapse fails.

Hence three levels: Anselm, Malcolm and Hartshorne (necessity of existence de
dicto) below Plantinga and Spinoza (a necessary being de re) below Scott, the
Gödelised Maydole, extended Leibniz and Descartes (modal collapse).

Maydole's own argument (`MaydoleMPA`) adds a level between the last two. Through
the Barcan formula it entails a necessary being and a domain that is constant along
accessibility, but not modal collapse. A third model, the *contingent* model,
separates it from Plantinga and Spinoza: it has a necessary being and a second
individual that exists at one world only.

Leibniz's own axioms (`LeibnizAxioms`, without the additions of the extended
system) add a level below all the others. They ask of a frame only that possibly
something exists (`leibnizCore_frame_iff`), and a fourth model, the *partly empty*
model, has a world at which nothing exists.

The file also proves that Descartes's axioms entail Malcolm's, Anselm's,
Hartshorne's and Plantinga's, read with the supremely perfect as the God-like,
*without* the extra hypotheses that `descartes_implies_malcolm` and its companions
take: Descartes's axioms collapse the accessibility relation, and the possibility
axiom D3 then gives everything.
-/

namespace Separations

/-! ## The four separating consequences -/

/-- Modal collapse, stated as a condition on the frame alone. -/
def ModalCollapseOn {W : Type} (R : W → W → Prop) : Prop :=
  ∀ (φ : W → Prop) (w : W), φ w → ∀ v, R w v → φ v

/-- A de re necessary being is possible: from every world, some accessible world
    has an individual that exists at every world accessible from it. -/
def NecessaryBeingPossible {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : Prop :=
  ∀ w : W, ∃ v, R w v ∧ ∃ x : ι, ∀ u, R v u → E x u

/-- Necessary existence *de dicto*: at every world something exists. -/
def ExistsEverywhere {W ι : Type} (E : ι → W → Prop) : Prop :=
  ∀ w : W, ∃ x : ι, E x w

/-- A constant domain: whatever exists at a world exists at every accessible world. -/
def ConstantDomain {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : Prop :=
  ∀ (w v : W) (x : ι), R w v → E x w → E x v

/-- Anselm's system forces necessary existence *de dicto*. -/
theorem anselm_existsEverywhere {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → W → Prop} (AA : AnselmAxioms W ι R E G) : ExistsEverywhere E :=
  fun w => let ⟨x, hx, _⟩ := anselm_proslogion_II AA w; ⟨x, hx⟩

/-- Maydole's own argument forces a constant domain. -/
theorem mpa_constantDomain {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (MA : MaydoleMPA W ι R E G Perf) : ConstantDomain R E :=
  fun _ _ _ hwv hx => mpa_domain MA hwv hx

theorem scott_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ModalCollapseOn R :=
  ModalCollapse SA

theorem maydole_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (MA : MaydoleAxiomsGoedelised W ι R E P) :
    ModalCollapseOn R :=
  ModalCollapse (maydole_iff_scott.mp MA)

theorem leibnizExt_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (LA : LeibnizAxiomsExt W ι R E P) :
    ModalCollapseOn R :=
  ModalCollapse (LeibnizExt_iff_Scott.mp LA)

theorem descartes_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (DA : DescartesAxioms W ι R E P) :
    ModalCollapseOn R :=
  descartes_modal_collapse DA

theorem plantinga_necessary_being {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    NecessaryBeingPossible R E := by
  intro w
  obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
  exact ⟨v, hv, x, fun u hu => (hMG u hu).1⟩

theorem spinoza_necessary_being {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {A : (ι → W → Prop) → W → Prop} (SA : SpinozaAxioms W ι R E A) :
    NecessaryBeingPossible R E := by
  intro w
  obtain ⟨v, hv, x, hS⟩ := SA.S_possible_substance w
  exact ⟨v, hv, x, fun u hu => And.left (SA.S_prop7 v x hS u hu)⟩

/-! ## The de dicto model -/

/-- Two worlds, each accessible from each. -/
def ddR : Bool → Bool → Prop := fun _ _ => True

/-- Individual `b` exists at world `b` only. -/
def ddE : Bool → Bool → Prop := fun x w => x = w

theorem dd_no_necessary_being : ¬ NecessaryBeingPossible ddR ddE := by
  intro h
  obtain ⟨_, _, x, hx⟩ := h true
  have h1 : x = true := hx true trivial
  have h2 : x = false := hx false trivial
  exact absurd (h1.symm.trans h2) (by decide)

theorem dd_no_collapse : ¬ ModalCollapseOn ddR := by
  intro h
  have h' : false = true := h (fun w => w = true) true rfl false trivial
  exact absurd h' (by decide)

theorem dd_malcolm : MalcolmAxioms Bool Bool ddR ddE ddE where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  impossible_or_necessary := fun _ => Or.inr (fun v _ => ⟨v, rfl, rfl⟩)
  possibility := fun w => ⟨w, trivial, w, rfl, rfl⟩

theorem dd_anselm : AnselmAxioms Bool Bool ddR ddE ddE where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1_conceivability := fun w => ⟨w, trivial, w, rfl, rfl⟩
  A2_necessary_if_exists := fun _ _ v _ => ⟨v, rfl, rfl⟩

theorem dd_hartshorne : HartshorneAxioms Bool Bool ddR ddE ddE where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  H1 := fun _ _ v _ => ⟨v, rfl, rfl⟩
  H2 := fun w => ⟨w, trivial, w, rfl, rfl⟩

/-! ## The de re model -/

/-- Two worlds, each accessible from each. -/
def drR : Bool → Bool → Prop := fun _ _ => True

/-- One individual, existing at both worlds. -/
def drE : Unit → Bool → Prop := fun _ _ => True

/-- Maximal excellence, trivially. -/
def drME : Unit → Bool → Prop := fun _ _ => True

/-- The attributes are the properties holding of everything everywhere. -/
def drA : (Unit → Bool → Prop) → Bool → Prop := fun φ _ => ∀ x v, φ x v

theorem dr_no_collapse : ¬ ModalCollapseOn drR := by
  intro h
  have h' : false = true := h (fun w => w = true) true rfl false trivial
  exact absurd h' (by decide)

theorem dr_plantinga : PlantingaAxioms Bool Unit drR drE drME where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  possibility := fun w => ⟨w, trivial, (), trivial,
    (fun _ _ => ⟨trivial, trivial⟩ : ∀ u, drR w u → drE () u ∧ drME () u)⟩

theorem dr_spinoza : SpinozaAxioms Bool Unit drR drE drA where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  S_attr_nonempty := fun _ =>
    ⟨fun _ _ => True, (fun _ _ => trivial : Unit → Bool → True)⟩
  S_prop5 := fun _ x y _ _ => Subsingleton.elim x y
  S_prop7 := fun _ x _ v _ =>
    (And.intro trivial (fun _ hφ => hφ x v) : drE x v ∧ ∀ φ, drA φ v → φ x v)
  S_possible_substance := fun w =>
    ⟨w, trivial, (),
      (And.intro trivial (fun _ hφ => hφ () w) : drE () w ∧ ∀ φ, drA φ w → φ () w)⟩

/-! ## Level 1 does not reach level 2: no necessary being -/

theorem malcolm_not_frame_plantinga :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      MalcolmAxioms W ι R E G ∧ ¬ ∃ ME, PlantingaAxioms W ι R E ME :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_malcolm,
    fun ⟨_, PA⟩ => dd_no_necessary_being (plantinga_necessary_being PA)⟩

theorem malcolm_not_frame_spinoza :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      MalcolmAxioms W ι R E G ∧ ¬ ∃ A, SpinozaAxioms W ι R E A :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_malcolm,
    fun ⟨_, SA⟩ => dd_no_necessary_being (spinoza_necessary_being SA)⟩

theorem anselm_not_frame_plantinga :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      AnselmAxioms W ι R E G ∧ ¬ ∃ ME, PlantingaAxioms W ι R E ME :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_anselm,
    fun ⟨_, PA⟩ => dd_no_necessary_being (plantinga_necessary_being PA)⟩

theorem anselm_not_frame_spinoza :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      AnselmAxioms W ι R E G ∧ ¬ ∃ A, SpinozaAxioms W ι R E A :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_anselm,
    fun ⟨_, SA⟩ => dd_no_necessary_being (spinoza_necessary_being SA)⟩

theorem hartshorne_not_frame_plantinga :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      HartshorneAxioms W ι R E G ∧ ¬ ∃ ME, PlantingaAxioms W ι R E ME :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_hartshorne,
    fun ⟨_, PA⟩ => dd_no_necessary_being (plantinga_necessary_being PA)⟩

theorem hartshorne_not_frame_spinoza :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      HartshorneAxioms W ι R E G ∧ ¬ ∃ A, SpinozaAxioms W ι R E A :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_hartshorne,
    fun ⟨_, SA⟩ => dd_no_necessary_being (spinoza_necessary_being SA)⟩

/-! ## Levels 1 and 2 do not reach level 3: no modal collapse -/

theorem anselm_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      AnselmAxioms W ι R E G ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_anselm,
    fun ⟨_, SA⟩ => dd_no_collapse (scott_collapse SA)⟩

theorem malcolm_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      MalcolmAxioms W ι R E G ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_malcolm,
    fun ⟨_, SA⟩ => dd_no_collapse (scott_collapse SA)⟩

theorem hartshorne_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      HartshorneAxioms W ι R E G ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_hartshorne,
    fun ⟨_, SA⟩ => dd_no_collapse (scott_collapse SA)⟩

theorem plantinga_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drME, dr_plantinga,
    fun ⟨_, SA⟩ => dr_no_collapse (scott_collapse SA)⟩

theorem plantinga_not_frame_maydoleGoedelised :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME ∧ ¬ ∃ P, MaydoleAxiomsGoedelised W ι R E P :=
  ⟨Bool, Unit, drR, drE, drME, dr_plantinga,
    fun ⟨_, MA⟩ => dr_no_collapse (maydole_collapse MA)⟩

theorem plantinga_not_frame_leibnizExt :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME ∧ ¬ ∃ P, LeibnizAxiomsExt W ι R E P :=
  ⟨Bool, Unit, drR, drE, drME, dr_plantinga,
    fun ⟨_, LA⟩ => dr_no_collapse (leibnizExt_collapse LA)⟩

theorem plantinga_not_frame_descartes :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME ∧ ¬ ∃ P, DescartesAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drME, dr_plantinga,
    fun ⟨_, DA⟩ => dr_no_collapse (descartes_collapse DA)⟩

theorem spinoza_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (A : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E A ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drA, dr_spinoza,
    fun ⟨_, SA⟩ => dr_no_collapse (scott_collapse SA)⟩

theorem spinoza_not_frame_maydoleGoedelised :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (A : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E A ∧ ¬ ∃ P, MaydoleAxiomsGoedelised W ι R E P :=
  ⟨Bool, Unit, drR, drE, drA, dr_spinoza,
    fun ⟨_, MA⟩ => dr_no_collapse (maydole_collapse MA)⟩

theorem spinoza_not_frame_leibnizExt :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (A : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E A ∧ ¬ ∃ P, LeibnizAxiomsExt W ι R E P :=
  ⟨Bool, Unit, drR, drE, drA, dr_spinoza,
    fun ⟨_, LA⟩ => dr_no_collapse (leibnizExt_collapse LA)⟩

theorem spinoza_not_frame_descartes :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (A : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E A ∧ ¬ ∃ P, DescartesAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drA, dr_spinoza,
    fun ⟨_, DA⟩ => dr_no_collapse (descartes_collapse DA)⟩

/-! ## Maydole's argument: between a necessary being and collapse

Maydole's own argument (`MaydoleMPA`) entails a necessary being, through the
Barcan formula, but not modal collapse. It also entails a condition that
Plantinga's and Spinoza's systems do not: the domain is constant along
accessibility (`mpa_domain`). The *contingent* model below has a necessary being
and a second individual that exists at one world only, so Plantinga's axioms hold
but the domain is not constant. -/

theorem mpa_necessary_being {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (MA : MaydoleMPA W ι R E G Perf) : NecessaryBeingPossible R E := by
  intro w
  obtain ⟨x, hx, _⟩ := mpa_T3 MA w
  exact ⟨w, MA.R_refl w, x, fun u hu => mpa_domain MA hu hx⟩

/-- Nothing is greater than anything. -/
def drG : Unit → Unit → Bool → Prop := fun _ _ _ => False

/-- The perfections are the properties holding of everything everywhere. -/
def drPerf : (Unit → Bool → Prop) → Bool → Prop := fun φ _ => ∀ x v, φ x v

/-- Maydole's axioms hold on the de re model, which does not collapse. -/
theorem dr_maydole : MaydoleMPA Bool Unit drR drE drG drPerf where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  barcan := fun _ _ ⟨v, _, x, _, hφ⟩ => ⟨x, trivial, v, trivial, hφ⟩
  M1 := fun _ _ h h' => h' () true (h () true)
  M2 := fun _ _ _ h he x v => he v trivial x trivial (h x v)
  Gr_irrefl := fun _ _ h => h
  Gr_trans := fun _ _ _ _ h _ => h
  M3 := fun _ _ _ =>
    ⟨fun ⟨_, _, _, _, hg⟩ => hg,
     fun ⟨_, _, _, _, hne, _⟩ => hne (Subsingleton.elim _ _)⟩

theorem mpa_no_modal_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      MaydoleMPA W ι R E G Perf ∧ ¬ ModalCollapseOn R :=
  ⟨Bool, Unit, drR, drE, drG, drPerf, dr_maydole, dr_no_collapse⟩

/-! ### The contingent model -/

/-- Two worlds, each accessible from each. -/
def ctR : Bool → Bool → Prop := fun _ _ => True

/-- `true` exists at both worlds; `false` exists at world `false` only. -/
def ctE : Bool → Bool → Prop := fun x w => x = true ∨ w = false

/-- Maximal excellence belongs to `true`. -/
def ctME : Bool → Bool → Prop := fun x _ => x = true

theorem ct_plantinga : PlantingaAxioms Bool Bool ctR ctE ctME where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  possibility := fun w => ⟨w, trivial, true, Or.inl rfl,
    (fun _ _ => ⟨Or.inl rfl, rfl⟩ : ∀ u, ctR w u → ctE true u ∧ ctME true u)⟩

theorem ct_not_constant : ¬ ∀ (w v : Bool) (x : Bool), ctR w v → ctE x w → ctE x v := by
  intro h
  have h' : ctE false true := h false true false trivial (Or.inr rfl)
  rcases h' with h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-! ### Separations -/

theorem anselm_not_frame_maydoleMPA :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      AnselmAxioms W ι R E G ∧ ¬ ∃ Gr Perf, MaydoleMPA W ι R E Gr Perf :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_anselm,
    fun ⟨_, _, MA⟩ => dd_no_necessary_being (mpa_necessary_being MA)⟩

theorem malcolm_not_frame_maydoleMPA :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      MalcolmAxioms W ι R E G ∧ ¬ ∃ Gr Perf, MaydoleMPA W ι R E Gr Perf :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_malcolm,
    fun ⟨_, _, MA⟩ => dd_no_necessary_being (mpa_necessary_being MA)⟩

theorem hartshorne_not_frame_maydoleMPA :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → W → Prop),
      HartshorneAxioms W ι R E G ∧ ¬ ∃ Gr Perf, MaydoleMPA W ι R E Gr Perf :=
  ⟨Bool, Bool, ddR, ddE, ddE, dd_hartshorne,
    fun ⟨_, _, MA⟩ => dd_no_necessary_being (mpa_necessary_being MA)⟩

theorem plantinga_not_frame_maydoleMPA :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (ME : ι → W → Prop),
      PlantingaAxioms W ι R E ME ∧ ¬ ∃ Gr Perf, MaydoleMPA W ι R E Gr Perf :=
  ⟨Bool, Bool, ctR, ctE, ctME, ct_plantinga,
    fun ⟨_, _, MA⟩ => ct_not_constant (fun _ _ _ hwv hx => mpa_domain MA hwv hx)⟩

theorem maydoleMPA_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      MaydoleMPA W ι R E G Perf ∧ ¬ ∃ P, ScottAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drG, drPerf, dr_maydole,
    fun ⟨_, SA⟩ => dr_no_collapse (scott_collapse SA)⟩

theorem maydoleMPA_not_frame_maydoleGoedelised :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      MaydoleMPA W ι R E G Perf ∧ ¬ ∃ P, MaydoleAxiomsGoedelised W ι R E P :=
  ⟨Bool, Unit, drR, drE, drG, drPerf, dr_maydole,
    fun ⟨_, MA⟩ => dr_no_collapse (maydole_collapse MA)⟩

theorem maydoleMPA_not_frame_leibnizExt :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      MaydoleMPA W ι R E G Perf ∧ ¬ ∃ P, LeibnizAxiomsExt W ι R E P :=
  ⟨Bool, Unit, drR, drE, drG, drPerf, dr_maydole,
    fun ⟨_, LA⟩ => dr_no_collapse (leibnizExt_collapse LA)⟩

theorem maydoleMPA_not_frame_descartes :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      MaydoleMPA W ι R E G Perf ∧ ¬ ∃ P, DescartesAxioms W ι R E P :=
  ⟨Bool, Unit, drR, drE, drG, drPerf, dr_maydole,
    fun ⟨_, DA⟩ => dr_no_collapse (descartes_collapse DA)⟩

/-! ## Leibniz's own axioms: possibly something exists, and nothing more

Leibniz's core system (`LeibnizAxioms`: L1–L3, without the additions of the
extended system) proves only that a God-like being possibly exists. At the level of
frames this is exact: a frame supports the core system just when it is an S5 frame
from each of whose worlds some world with an existing individual is accessible
(`leibnizCore_frame_iff`). The *partly empty* model has a world at which nothing
exists, so the core system holds on it while no system that proves necessary
existence does. -/

/-- The world–individual pairs, accessible from `w`, whose individual exists at
    that world. -/
def ExistsAt {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) (w : W)
    (p : W × ι) : Prop :=
  R w p.1 ∧ E p.2 p.1

/-- A pair chosen at `w`; in an S5 frame the choice depends only on the class of
    worlds accessible from `w`. -/
noncomputable def lbPick {W ι : Type} [Nonempty (W × ι)] (R : W → W → Prop)
    (E : ι → W → Prop) (w : W) : W × ι :=
  Classical.epsilon (ExistsAt R E w)

/-- **Leibniz's own axioms ask of a frame exactly that possibly something exists.**
    For the converse, choose a world and an existing individual uniformly on each
    class of mutually accessible worlds, and let the perfections be the properties
    that individual has at that world. -/
theorem leibnizCore_frame_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ Perf, LeibnizAxioms W ι R E Perf) ↔
      ((∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧
        (∀ w v u, R w v → R v u → R w u) ∧ ∀ w, ∃ v, R w v ∧ ∃ x, E x v) := by
  constructor
  · rintro ⟨Perf, LA⟩
    refine ⟨LA.R_refl, LA.R_symm, LA.R_trans, fun w => ?_⟩
    obtain ⟨v, hv, x, hx, -⟩ := Leibniz_PossibleExistence LA w
    exact ⟨v, hv, x, hx⟩
  · rintro ⟨hrefl, hsymm, htrans, hpos⟩
    by_cases hW : Nonempty W
    · obtain ⟨w0⟩ := hW
      obtain ⟨v0, _, x0, _⟩ := hpos w0
      haveI : Nonempty (W × ι) := ⟨(v0, x0)⟩
      have hc : ∀ w, ExistsAt R E w (lbPick R E w) := fun w => by
        obtain ⟨v, hv, x, hx⟩ := hpos w
        have hex : ∃ p, ExistsAt R E w p := ⟨(v, x), hv, hx⟩
        exact Classical.epsilon_spec hex
      have key : ∀ w v, R w v → lbPick R E w = lbPick R E v := by
        intro w v hwv
        have hset : ExistsAt R E w = ExistsAt R E v := by
          funext p
          apply propext
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨htrans v w p.1 (hsymm w v hwv) h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨htrans w v p.1 hwv h1, h2⟩
        unfold lbPick
        rw [hset]
      refine ⟨fun φ w => φ (lbPick R E w).2 (lbPick R E w).1, ?_⟩
      exact {
        R_refl := hrefl
        R_symm := hsymm
        R_trans := htrans
        L1 := fun _ _ h h' => h' h
        L2 := fun w _ _ h he =>
          he (lbPick R E w).1 (hc w).1 (lbPick R E w).2 (hc w).2 h
        L3 := fun w => by
          intro φ hφ
          have hk : lbPick R E w = lbPick R E (lbPick R E w).1 := key w _ (hc w).1
          show φ (lbPick R E w).2 (lbPick R E w).1
          rw [hk]
          exact hφ }
    · exact ⟨fun _ _ => True,
        { R_refl := hrefl
          R_symm := hsymm
          R_trans := htrans
          L1 := fun w => (hW ⟨w⟩).elim
          L2 := fun w => (hW ⟨w⟩).elim
          L3 := fun w => (hW ⟨w⟩).elim }⟩

/-! ### The partly empty model -/

/-- Two worlds, each accessible from each. -/
def peR : Bool → Bool → Prop := fun _ _ => True

/-- One individual, existing at world `true` only. -/
def peE : Unit → Bool → Prop := fun _ w => w = true

theorem pe_leibnizCore : ∃ Perf, LeibnizAxioms Bool Unit peR peE Perf :=
  (leibnizCore_frame_iff peR peE).mpr
    ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ => ⟨true, trivial, (), rfl⟩⟩

theorem pe_nothing_at_false : ¬ ∃ x, peE x false := by
  rintro ⟨_, h⟩
  have h' : false = true := h
  exact absurd h' (by decide)

/-! ### Separations -/

theorem leibnizCore_not_frame_anselm :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      LeibnizAxioms W ι R E Perf ∧ ¬ ∃ G, AnselmAxioms W ι R E G := by
  obtain ⟨Perf, LA⟩ := pe_leibnizCore
  refine ⟨Bool, Unit, peR, peE, Perf, LA, ?_⟩
  rintro ⟨_, AA⟩
  obtain ⟨x, hx, -⟩ := anselm_proslogion_II AA false
  exact pe_nothing_at_false ⟨x, hx⟩

/-- **Leibniz's own axioms do not reach Scott's.** Everything from the possibility
    to the necessity of a God-like being is supplied by the additions of the
    extended system. -/
theorem leibnizCore_not_frame_scott :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      LeibnizAxioms W ι R E Perf ∧ ¬ ∃ P, ScottAxioms W ι R E P := by
  obtain ⟨Perf, LA⟩ := pe_leibnizCore
  refine ⟨Bool, Unit, peR, peE, Perf, LA, ?_⟩
  rintro ⟨_, SA⟩
  obtain ⟨x, hx, -⟩ := anselm_proslogion_II
    (anselm_iff_malcolm.mpr (plantinga_implies_malcolm (scott_implies_plantinga SA))) false
  exact pe_nothing_at_false ⟨x, hx⟩

theorem leibnizCore_not_frame_leibnizExt :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop),
      LeibnizAxioms W ι R E Perf ∧ ¬ ∃ P, LeibnizAxiomsExt W ι R E P := by
  obtain ⟨W, ι, R, E, Perf, LA, hS⟩ := leibnizCore_not_frame_scott
  exact ⟨W, ι, R, E, Perf, LA, fun ⟨P, LE⟩ => hS ⟨P, LeibnizExt_iff_Scott.mp LE⟩⟩

/-- **Maydole's premises without the Barcan formula.** On the partly empty model,
    M1-M3 are true, and so are the two order axioms. Since nothing exists at world
    `false` (`pe_nothing_at_false`), Maydole's premises do not prove, without the
    Barcan formula, that a supreme being exists. They prove only that it is possible
    that a supreme being exists (`mpa_possible`, which does not use the formula). -/
theorem maydole_premises_without_barcan :
    ∃ (G : Unit → Unit → Bool → Prop) (Perf : (Unit → Bool → Prop) → Bool → Prop),
      (∀ w φ, Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w) ∧
      (∀ w φ ψ, Perf φ w → MaydoleEntails peR peE φ ψ w → Perf ψ w) ∧
      (∀ w, Perf (MaydoleSupreme peR peE G) w) ∧
      (∀ w x, ¬ G x x w) ∧
      (∀ w x y z, G x y w → G y z w → G x z w) := by
  refine ⟨fun _ _ _ => False, fun φ _ => φ () true, fun _ _ h h' => h' h,
    fun _ _ _ h he => he true trivial () rfl h, fun _ => ⟨?_, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h _ => h⟩
  · rintro ⟨_, _, _, _, h⟩
    exact h
  · rintro ⟨_, _, _, _, hne, _⟩
    exact hne rfl

/-! ## Descartes's downward entailments need no extra axioms -/

theorem descartes_implies_malcolm_direct {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perf) :
    MalcolmAxioms W ι R E (SupremelyPerfect Perf) where
  R_refl := DA.R_refl
  R_symm := DA.R_symm
  R_trans := DA.R_trans
  impossible_or_necessary := fun w => Or.inr (fun v hv => by
    have hwv : w = v := descartes_worlds_collapse DA w v hv
    subst hwv
    obtain ⟨u, hu, x, hxE, hxS⟩ := DA.D3 w
    have hwu : w = u := descartes_worlds_collapse DA w u hu
    subst hwu
    exact ⟨x, hxE, hxS⟩)
  possibility := DA.D3

theorem descartes_implies_anselm_direct {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perf) :
    AnselmAxioms W ι R E (SupremelyPerfect Perf) where
  R_refl := DA.R_refl
  R_symm := DA.R_symm
  R_trans := DA.R_trans
  A1_conceivability := DA.D3
  A2_necessary_if_exists := fun w h v hv => by
    have hwv : w = v := descartes_worlds_collapse DA w v hv
    subst hwv
    exact h

theorem descartes_implies_hartshorne_direct {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perf) :
    HartshorneAxioms W ι R E (SupremelyPerfect Perf) where
  R_refl := DA.R_refl
  R_symm := DA.R_symm
  R_trans := DA.R_trans
  H1 := fun w h v hv => by
    have hwv : w = v := descartes_worlds_collapse DA w v hv
    subst hwv
    exact h
  H2 := DA.D3

theorem descartes_implies_plantinga_direct {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (DA : DescartesAxioms W ι R E Perf) :
    PlantingaAxioms W ι R E (SupremelyPerfect Perf) where
  R_refl := DA.R_refl
  R_symm := DA.R_symm
  R_trans := DA.R_trans
  possibility := fun w => by
    obtain ⟨v, hv, x, hxE, hxS⟩ := DA.D3 w
    refine ⟨v, hv, x, hxE,
      (fun u hu => ?_ : ∀ u, R v u → E x u ∧ SupremelyPerfect Perf x u)⟩
    have hvu : v = u := descartes_worlds_collapse DA v u hu
    subst hvu
    exact ⟨hxE, hxS⟩

end Separations
