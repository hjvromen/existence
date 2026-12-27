/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.Separations
import Existence.Variants.Anderson1990

/-!
# The frame-level classification of the comparable reconstructions

Two reconstructions are compared at the level of frames. Say that a frame
`(W, R, E)` *supports* a system when some interpretation of that system's
primitive satisfies its axioms on the frame. System `s` *frame-entails* system
`t` when every frame that supports `s` supports `t`.

This notion is independent of how one system's primitive is translated into
another's, so it is immune to the objection that a non-entailment was obtained by
choosing the target's primitive adversarially.

The eleven comparable systems fall into five tiers:

* tier four: Scott, extended Leibniz, Descartes (modal collapse);
* tier three: Maydole's own argument, `MaydoleMPA` (a necessary being and, by the
  Barcan formula, a domain constant along accessibility);
* tier two: Plantinga, Spinoza, Anderson (a de re necessary being);
* tier one: Anselm, Malcolm, Hartshorne (necessary existence de dicto);
* tier zero: Leibniz's own system, `LeibnizAxioms` (possibly something exists).

`frame_classification` certifies all 121 entries of the diagram at once:
`s` frame-entails `t` exactly when the tier of `t` is at most the tier of `s`.

The Gödelised reading of Maydole (`MaydoleAxiomsGoedelised`) is not among the
eleven. It is Scott's system relabelled and so supports exactly the tier-four frames;
`maydole_goedelised_distance` shows that it is strictly stronger than Maydole's
own argument.

Two of the equivalences inside a tier need a construction rather than a
translation. Descartes's frames support Scott, by positivity as truth of the
individual chosen at each world (`descartes_frame_scott`). Plantinga's frames
support Spinoza, by an attribute that singles out a necessary being chosen
uniformly on each class of mutually accessible worlds (`plantinga_frame_spinoza`).
-/

open Separations

namespace FrameClassification

/-! ## Descartes's frames support Scott -/

theorem descartes_frame_scott {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} (DA : DescartesAxioms W ι R E Perf) :
    ∃ P, ScottAxioms W ι R E P := by
  have hcol := descartes_worlds_collapse DA
  have hex : ∀ w, ∃ x, E x w := fun w => by
    obtain ⟨v, hv, x, hxE, -⟩ := DA.D3 w
    have hwv : w = v := hcol w v hv
    subst hwv
    exact ⟨x, hxE⟩
  choose g hg using hex
  refine ⟨fun φ w => φ (g w) w, ?_⟩
  exact {
    R_refl := DA.R_refl
    R_symm := DA.R_symm
    R_trans := DA.R_trans
    A1 := fun _ _ => Iff.rfl
    A2 := fun w _ _ hφ hent => hent w (DA.R_refl w) (g w) (hg w) hφ
    A3 := fun _ _ h => h
    A4 := fun w _ hφ v hv => by
      have hwv : w = v := hcol w v hv
      subst hwv
      exact hφ
    A5 := fun w φ hess v hv => by
      have hwv : w = v := hcol w v hv
      subst hwv
      exact ⟨g w, hg w, And.left hess⟩ }

/-! ## Plantinga's and Spinoza's frames support each other -/

/-- The individuals that exist at every world accessible from `w`. -/
def NecBeingAt {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) (w : W) (x : ι) :
    Prop :=
  ∀ u, R w u → E x u

/-- A necessary being chosen at `w`; in an S5 frame the choice depends only on
    the class of worlds accessible from `w`. -/
noncomputable def nbPick {W ι : Type} [Nonempty ι] (R : W → W → Prop)
    (E : ι → W → Prop) (w : W) : ι :=
  Classical.epsilon (NecBeingAt R E w)

/-- The attributes at `w` are the properties that single out the chosen
    necessary being there. -/
noncomputable def nbAttr {W ι : Type} [Nonempty ι] (R : W → W → Prop)
    (E : ι → W → Prop) : (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ x, φ x w ↔ x = nbPick R E w

theorem plantinga_frame_spinoza {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    ∃ A, SpinozaAxioms W ι R E A := by
  by_cases hW : Nonempty W
  · obtain ⟨w0⟩ := hW
    obtain ⟨_, _, x0, _, _⟩ := PA.possibility w0
    haveI : Nonempty ι := ⟨x0⟩
    have hNex : ∀ w, ∃ x, NecBeingAt R E w x := fun w => by
      obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
      exact ⟨x, fun u hu => (hMG u (PA.R_trans v w u (PA.R_symm w v hv) hu)).1⟩
    have hc : ∀ w, NecBeingAt R E w (nbPick R E w) :=
      fun w => Classical.epsilon_spec (hNex w)
    have key : ∀ w v, R w v → nbPick R E w = nbPick R E v := by
      intro w v hwv
      have hset : NecBeingAt R E w = NecBeingAt R E v := by
        funext x
        apply propext
        constructor
        · intro hx u hvu
          exact hx u (PA.R_trans w v u hwv hvu)
        · intro hx u hwu
          exact hx u (PA.R_trans v w u (PA.R_symm w v hwv) hwu)
      unfold nbPick
      rw [hset]
    have hsub : ∀ w, SpinozaSubstance E (nbAttr R E) (nbPick R E w) w := fun w =>
      (And.intro (hc w w (PA.R_refl w)) (fun φ hφ => (hφ (nbPick R E w)).mpr rfl) :
        E (nbPick R E w) w ∧ ∀ φ, nbAttr R E φ w → φ (nbPick R E w) w)
    have heq : ∀ x w, SpinozaSubstance E (nbAttr R E) x w → x = nbPick R E w :=
      fun x w h => And.right h (fun y w' => y = nbPick R E w')
        (fun _ => Iff.rfl : ∀ y, y = nbPick R E w ↔ y = nbPick R E w)
    exact ⟨nbAttr R E,
      { R_refl := PA.R_refl
        R_symm := PA.R_symm
        R_trans := PA.R_trans
        S_attr_nonempty := fun w => ⟨fun y w' => y = nbPick R E w',
          (fun _ => Iff.rfl : ∀ y, y = nbPick R E w ↔ y = nbPick R E w)⟩
        S_prop5 := fun w x y hx hy => (heq x w hx).trans (heq y w hy).symm
        S_prop7 := fun w x hx v hv => by
          rw [heq x w hx, key w v hv]
          exact hsub v
        S_possible_substance := fun w => ⟨w, PA.R_refl w, nbPick R E w, hsub w⟩ }⟩
  · exact ⟨fun _ _ => True,
      { R_refl := PA.R_refl
        R_symm := PA.R_symm
        R_trans := PA.R_trans
        S_attr_nonempty := fun w => (hW ⟨w⟩).elim
        S_prop5 := fun w => (hW ⟨w⟩).elim
        S_prop7 := fun w => (hW ⟨w⟩).elim
        S_possible_substance := fun w => (hW ⟨w⟩).elim }⟩

theorem spinoza_frame_plantinga {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {A : (ι → W → Prop) → W → Prop} (SA : SpinozaAxioms W ι R E A) :
    ∃ ME, PlantingaAxioms W ι R E ME :=
  ⟨SpinozaSubstance E A,
    { R_refl := SA.R_refl
      R_symm := SA.R_symm
      R_trans := SA.R_trans
      possibility := fun w => by
        obtain ⟨v, hv, x, hS⟩ := SA.S_possible_substance w
        refine ⟨v, hv, x, And.left hS,
          (fun u hu => ?_ : ∀ u, R v u → E x u ∧ SpinozaSubstance E A x u)⟩
        have hSu := SA.S_prop7 v x hS u hu
        exact ⟨And.left hSu, hSu⟩ }⟩

/-! ## Plantinga with a unique maximally excellent being -/

/-- Every frame that supports Plantinga's system supports it with a unique
    maximally excellent being: let maximal excellence be being the necessary
    being chosen uniformly on each class of mutually accessible worlds. -/
theorem plantinga_frame_unique {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    ∃ ME', PlantingaUniqueAxioms W ι R E ME' := by
  by_cases hW : Nonempty W
  · obtain ⟨w0⟩ := hW
    obtain ⟨_, _, x0, _, _⟩ := PA.possibility w0
    haveI : Nonempty ι := ⟨x0⟩
    have hNex : ∀ w, ∃ x, NecBeingAt R E w x := fun w => by
      obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
      exact ⟨x, fun u hu => (hMG u (PA.R_trans v w u (PA.R_symm w v hv) hu)).1⟩
    have hc : ∀ w, NecBeingAt R E w (nbPick R E w) :=
      fun w => Classical.epsilon_spec (hNex w)
    have key : ∀ w v, R w v → nbPick R E w = nbPick R E v := by
      intro w v hwv
      have hset : NecBeingAt R E w = NecBeingAt R E v := by
        funext x
        apply propext
        constructor
        · intro hx u hvu
          exact hx u (PA.R_trans w v u hwv hvu)
        · intro hx u hwu
          exact hx u (PA.R_trans v w u (PA.R_symm w v hwv) hwu)
      unfold nbPick
      rw [hset]
    refine ⟨fun x w => x = nbPick R E w, ?_⟩
    exact {
      R_refl := PA.R_refl
      R_symm := PA.R_symm
      R_trans := PA.R_trans
      possibility := fun w => by
        refine ⟨w, PA.R_refl w, nbPick R E w, hc w w (PA.R_refl w), ?_⟩
        intro u hu
        exact ⟨hc w u hu, key w u hu⟩
      ME_unique := fun _ _ _ _ _ hx hy => hx.trans hy.symm }
  · exact ⟨ME, { toPlantingaAxioms := PA, ME_unique := fun w => (hW ⟨w⟩).elim }⟩

/-! ## Anderson's frames are Plantinga's frames -/

/-- Anderson's frames support Plantinga's system: the `G*`-individual is a
    necessary being. -/
theorem anderson1990_frame_plantinga {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : Anderson1990Axioms W ι R E P) :
    ∃ ME, PlantingaAxioms W ι R E ME := by
  refine ⟨fun _ _ => True, ?_⟩
  exact {
    R_refl := AA.R_refl
    R_symm := AA.R_symm
    R_trans := AA.R_trans
    possibility := fun w => by
      obtain ⟨x, hx⟩ := anderson1990_necessary_being AA w
      refine ⟨w, AA.R_refl w, x, (hx w (AA.R_refl w)).1, ?_⟩
      intro u hu
      exact ⟨(hx u hu).1, trivial⟩ }

/-- Plantinga's frames support Anderson's system: choose a necessary being uniformly
    on each class of mutually accessible worlds, and let the positive properties be
    the properties it has necessarily. -/
theorem plantinga_frame_anderson {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {ME : ι → W → Prop} (PA : PlantingaAxioms W ι R E ME) :
    ∃ P, Anderson1990Axioms W ι R E P := by
  by_cases hW : Nonempty W
  · obtain ⟨w0⟩ := hW
    obtain ⟨_, _, x0, _, _⟩ := PA.possibility w0
    haveI : Nonempty ι := ⟨x0⟩
    have hNex : ∀ w, ∃ x, NecBeingAt R E w x := fun w => by
      obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
      exact ⟨x, fun u hu => (hMG u (PA.R_trans v w u (PA.R_symm w v hv) hu)).1⟩
    have hc : ∀ w, NecBeingAt R E w (nbPick R E w) :=
      fun w => Classical.epsilon_spec (hNex w)
    have key : ∀ w v, R w v → nbPick R E w = nbPick R E v := by
      intro w v hwv
      have hset : NecBeingAt R E w = NecBeingAt R E v := by
        funext x
        apply propext
        constructor
        · intro hx u hvu
          exact hx u (PA.R_trans w v u hwv hvu)
        · intro hx u hwu
          exact hx u (PA.R_trans v w u (PA.R_symm w v hwv) hwu)
      unfold nbPick
      rw [hset]
    refine ⟨fun φ w => ∀ v, R w v → φ (nbPick R E w) v, ?_⟩
    exact {
      R_refl := PA.R_refl
      R_symm := PA.R_symm
      R_trans := PA.R_trans
      A1 := fun w _ h h' => h' w (PA.R_refl w) (h w (PA.R_refl w))
      A2 := fun w _ _ h hent v hv => hent v hv _ (h v hv)
      A3 := fun w v hv φ => by
        show (∀ u, R v u → φ (nbPick R E v) u) ↔ (∀ u, R v u → φ (nbPick R E w) u)
        rw [key w v hv]
      A4 := fun w φ h v hv u hvu => by
        show φ (nbPick R E v) u
        rw [← key w v hv]
        exact h u (PA.R_trans w v u hv hvu)
      A5 := fun w v hv φ hess u hvu => by
        have hφ : ∀ t, R v t → φ (nbPick R E w) t := (hess φ).mpr (fun _ _ _ h => h)
        exact ⟨nbPick R E w, hc w u (PA.R_trans w v u hv hvu), hφ u hvu⟩ }
  · exact ⟨fun _ _ => True,
      { R_refl := PA.R_refl
        R_symm := PA.R_symm
        R_trans := PA.R_trans
        A1 := fun w => (hW ⟨w⟩).elim
        A2 := fun w => (hW ⟨w⟩).elim
        A3 := fun w => (hW ⟨w⟩).elim
        A4 := fun w => (hW ⟨w⟩).elim
        A5 := fun w => (hW ⟨w⟩).elim }⟩

/-! ## Maydole's argument between Plantinga and Scott -/

/-- Maydole's frames support Plantinga's system: the supreme being exists at every
    accessible world, by the constant domain. -/
theorem mpa_frame_plantinga {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (MA : MaydoleMPA W ι R E G Perf) : ∃ ME, PlantingaAxioms W ι R E ME := by
  refine ⟨fun _ _ => True, ?_⟩
  exact {
    R_refl := MA.R_refl
    R_symm := MA.R_symm
    R_trans := MA.R_trans
    possibility := fun w => by
      obtain ⟨x, hx, _⟩ := mpa_T3 MA w
      refine ⟨w, MA.R_refl w, x, hx, ?_⟩
      intro u hu
      exact ⟨mpa_domain MA hu hx, trivial⟩ }

/-- Scott's frames support Maydole's system. Each world sees only itself; choose an
    individual existing at each world, make it greater than everything else, and
    let the perfections be the properties it has there. -/
theorem scott_frame_mpa {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    ∃ G Perf, MaydoleMPA W ι R E G Perf := by
  have hcol : ∀ w v, R w v → v = w := fun w v hv =>
    scott_collapse SA (fun u => u = w) w rfl v hv
  have hex : ∀ w, ∃ x, E x w := fun w => by
    obtain ⟨v, hv, x, hx, -⟩ := (scott_implies_plantinga SA).possibility w
    rw [hcol w v hv] at hx
    exact ⟨x, hx⟩
  choose g hg using hex
  refine ⟨fun a b u => a = g u ∧ b ≠ g u, fun φ w => φ (g w) w, ?_⟩
  exact {
    R_refl := SA.R_refl
    R_symm := SA.R_symm
    R_trans := SA.R_trans
    barcan := fun w _ ⟨v, hv, x, hx, hφ⟩ => by
      have hvw : v = w := hcol w v hv
      subst hvw
      exact ⟨x, hx, _, hv, hφ⟩
    M1 := fun _ _ h h' => h' h
    M2 := fun w _ _ h he => he w (SA.R_refl w) (g w) (hg w) h
    Gr_irrefl := fun _ _ h => h.2 h.1
    Gr_trans := fun _ _ _ _ h1 h2 => absurd h2.1 h1.2
    M3 := fun w => by
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, y, _, hG⟩
        have hvw : v = w := hcol w v hv
        subst hvw
        exact hG.2 rfl
      · rintro ⟨v, hv, y, _, hne, hnG⟩
        have hvw : v = w := hcol w v hv
        subst hvw
        exact hnG ⟨rfl, hne⟩ }

theorem spinoza_not_frame_maydoleMPA :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (A : (ι → W → Prop) → W → Prop),
      SpinozaAxioms W ι R E A ∧ ¬ ∃ Gr Perf, MaydoleMPA W ι R E Gr Perf := by
  obtain ⟨A, hA⟩ := plantinga_frame_spinoza ct_plantinga
  exact ⟨Bool, Bool, ctR, ctE, A, hA,
    fun ⟨_, _, MA⟩ => ct_not_constant (fun _ _ _ hwv hx => mpa_domain MA hwv hx)⟩

/-- **The distance between the Gödelised and the faithful Maydole.** Every frame
    that supports the Gödelised reading supports Maydole's own argument, but not
    conversely. -/
theorem maydole_goedelised_distance :
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      (∃ P, MaydoleAxiomsGoedelised W ι R E P) → ∃ G Perf, MaydoleMPA W ι R E G Perf) ∧
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      (∃ G Perf, MaydoleMPA W ι R E G Perf) ∧
        ¬ ∃ P, MaydoleAxiomsGoedelised W ι R E P :=
  ⟨fun _ _ _ _ ⟨_, MA⟩ => scott_frame_mpa (maydole_iff_scott.mp MA),
    ⟨Bool, Unit, drR, drE, ⟨drG, drPerf, dr_maydole⟩,
      fun ⟨_, MA⟩ => dr_no_collapse (maydole_collapse MA)⟩⟩

/-! ## Tiers and systems -/

inductive Tier
  | zero
  | one
  | two
  | three
  | four
  deriving DecidableEq, Repr

def Tier.rank : Tier → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3
  | .four => 4

/-- The frames supporting a tier, represented by Leibniz's core system, Anselm,
    Plantinga, Maydole and Scott. -/
def TierFrame {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : Tier → Prop
  | .zero => ∃ Perf, LeibnizAxioms W ι R E Perf
  | .one => ∃ G, AnselmAxioms W ι R E G
  | .two => ∃ ME, PlantingaAxioms W ι R E ME
  | .three => ∃ G Perf, MaydoleMPA W ι R E G Perf
  | .four => ∃ P, ScottAxioms W ι R E P

/-- The eleven comparable systems. `anderson` is Anderson's own system
    (`Anderson1990Axioms`), not the one-sided reading. `maydole` is Maydole's own argument
    (`MaydoleMPA`), not the Gödelised reading. `leibnizCore` is Leibniz's own system
    and `leibnizExt` the extended one. -/
inductive Reconstruction
  | anderson
  | scott
  | maydole
  | leibnizCore
  | leibnizExt
  | descartes
  | plantinga
  | spinoza
  | anselm
  | malcolm
  | hartshorne
  deriving DecidableEq, Repr

/-- The frames supporting a reconstruction. -/
def SystemFrame {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    Reconstruction → Prop
  | .anderson => ∃ P, Anderson1990Axioms W ι R E P
  | .scott => ∃ P, ScottAxioms W ι R E P
  | .maydole => ∃ G Perf, MaydoleMPA W ι R E G Perf
  | .leibnizCore => ∃ Perf, LeibnizAxioms W ι R E Perf
  | .leibnizExt => ∃ P, LeibnizAxiomsExt W ι R E P
  | .descartes => ∃ P, DescartesAxioms W ι R E P
  | .plantinga => ∃ ME, PlantingaUniqueAxioms W ι R E ME
  | .spinoza => ∃ A, SpinozaAxioms W ι R E A
  | .anselm => ∃ G, AnselmAxioms W ι R E G
  | .malcolm => ∃ G, MalcolmAxioms W ι R E G
  | .hartshorne => ∃ G, HartshorneAxioms W ι R E G

def Reconstruction.tier : Reconstruction → Tier
  | .anderson => .two
  | .scott => .four
  | .leibnizExt => .four
  | .descartes => .four
  | .maydole => .three
  | .leibnizCore => .zero
  | .plantinga => .two
  | .spinoza => .two
  | .anselm => .one
  | .malcolm => .one
  | .hartshorne => .one

/-- Each reconstruction is supported by exactly the frames of its tier. -/
theorem systemFrame_iff_tier {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (s : Reconstruction) : SystemFrame R E s ↔ TierFrame R E s.tier := by
  cases s with
  | anderson =>
    show (∃ P, Anderson1990Axioms W ι R E P) ↔ (∃ ME, PlantingaAxioms W ι R E ME)
    exact ⟨fun ⟨_, h⟩ => anderson1990_frame_plantinga h,
      fun ⟨_, h⟩ => plantinga_frame_anderson h⟩
  | scott => exact Iff.rfl
  | maydole => exact Iff.rfl
  | leibnizCore => exact Iff.rfl
  | leibnizExt =>
    show (∃ P, LeibnizAxiomsExt W ι R E P) ↔ (∃ P, ScottAxioms W ι R E P)
    exact ⟨fun ⟨P, h⟩ => ⟨P, LeibnizExt_iff_Scott.mp h⟩,
      fun ⟨P, h⟩ => ⟨P, LeibnizExt_iff_Scott.mpr h⟩⟩
  | descartes =>
    show (∃ P, DescartesAxioms W ι R E P) ↔ (∃ P, ScottAxioms W ι R E P)
    exact ⟨fun ⟨_, h⟩ => descartes_frame_scott h,
      fun ⟨P, h⟩ => ⟨P, scott_implies_descartes h⟩⟩
  | plantinga =>
    show (∃ ME, PlantingaUniqueAxioms W ι R E ME) ↔ (∃ ME, PlantingaAxioms W ι R E ME)
    exact ⟨fun ⟨ME, h⟩ => ⟨ME, h.toPlantingaAxioms⟩, fun ⟨_, h⟩ => plantinga_frame_unique h⟩
  | spinoza =>
    show (∃ A, SpinozaAxioms W ι R E A) ↔ (∃ ME, PlantingaAxioms W ι R E ME)
    exact ⟨fun ⟨_, h⟩ => spinoza_frame_plantinga h,
      fun ⟨_, h⟩ => plantinga_frame_spinoza h⟩
  | anselm => exact Iff.rfl
  | malcolm =>
    show (∃ G, MalcolmAxioms W ι R E G) ↔ (∃ G, AnselmAxioms W ι R E G)
    exact ⟨fun ⟨G, h⟩ => ⟨G, anselm_iff_malcolm.mpr h⟩,
      fun ⟨G, h⟩ => ⟨G, anselm_iff_malcolm.mp h⟩⟩
  | hartshorne =>
    show (∃ G, HartshorneAxioms W ι R E G) ↔ (∃ G, AnselmAxioms W ι R E G)
    exact ⟨fun ⟨G, h⟩ => ⟨G, anselm_iff_hartshorne.mpr h⟩,
      fun ⟨G, h⟩ => ⟨G, anselm_iff_hartshorne.mp h⟩⟩

/-- Each tier supports the tier immediately below it. -/
theorem tierFrame_one_zero {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} :
    TierFrame R E .one → TierFrame R E .zero
  | ⟨_, AA⟩ => (leibnizCore_frame_iff R E).mpr
      ⟨AA.R_refl, AA.R_symm, AA.R_trans, fun w => by
        obtain ⟨x, hx, -⟩ := anselm_proslogion_II AA w
        exact ⟨w, AA.R_refl w, x, hx⟩⟩

theorem tierFrame_two_one {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} :
    TierFrame R E .two → TierFrame R E .one
  | ⟨ME, h⟩ => ⟨MaxGreat R E ME, anselm_iff_malcolm.mpr (plantinga_implies_malcolm h)⟩

theorem tierFrame_three_two {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} :
    TierFrame R E .three → TierFrame R E .two
  | ⟨_, _, h⟩ => mpa_frame_plantinga h

theorem tierFrame_four_three {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} :
    TierFrame R E .four → TierFrame R E .three
  | ⟨_, h⟩ => scott_frame_mpa h

/-- Higher tiers support lower tiers. -/
theorem tierFrame_down {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop} :
    ∀ a b : Tier, b.rank ≤ a.rank → TierFrame R E a → TierFrame R E b
  | .zero, .zero, _, h => h
  | .one, .one, _, h => h
  | .two, .two, _, h => h
  | .three, .three, _, h => h
  | .four, .four, _, h => h
  | .one, .zero, _, h => tierFrame_one_zero h
  | .two, .zero, _, h => tierFrame_one_zero (tierFrame_two_one h)
  | .three, .zero, _, h => tierFrame_one_zero (tierFrame_two_one (tierFrame_three_two h))
  | .four, .zero, _, h => tierFrame_one_zero
      (tierFrame_two_one (tierFrame_three_two (tierFrame_four_three h)))
  | .two, .one, _, h => tierFrame_two_one h
  | .three, .two, _, h => tierFrame_three_two h
  | .three, .one, _, h => tierFrame_two_one (tierFrame_three_two h)
  | .four, .three, _, h => tierFrame_four_three h
  | .four, .two, _, h => tierFrame_three_two (tierFrame_four_three h)
  | .four, .one, _, h =>
    tierFrame_two_one (tierFrame_three_two (tierFrame_four_three h))
  | .zero, .one, hab, _ => absurd hab (by decide)
  | .zero, .two, hab, _ => absurd hab (by decide)
  | .zero, .three, hab, _ => absurd hab (by decide)
  | .zero, .four, hab, _ => absurd hab (by decide)
  | .one, .two, hab, _ => absurd hab (by decide)
  | .one, .three, hab, _ => absurd hab (by decide)
  | .one, .four, hab, _ => absurd hab (by decide)
  | .two, .three, hab, _ => absurd hab (by decide)
  | .two, .four, hab, _ => absurd hab (by decide)
  | .three, .four, hab, _ => absurd hab (by decide)

/-- Tier zero does not reach tier one: in the partly empty model nothing exists at
    one of the worlds. -/
theorem tier_zero_not_one :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E .zero ∧ ¬ TierFrame R E .one :=
  ⟨Bool, Unit, peR, peE, pe_leibnizCore,
    (fun ⟨_, AA⟩ => by
      obtain ⟨x, hx, -⟩ := anselm_proslogion_II AA false
      exact pe_nothing_at_false ⟨x, hx⟩ :
      ¬ ∃ G, AnselmAxioms Bool Unit peR peE G)⟩

/-- Tier one does not reach tier two: the de dicto model has no necessary being. -/
theorem tier_one_not_two :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E .one ∧ ¬ TierFrame R E .two :=
  ⟨Bool, Bool, ddR, ddE, ⟨ddE, dd_anselm⟩,
    (fun ⟨_, PA⟩ => dd_no_necessary_being (plantinga_necessary_being PA) :
      ¬ ∃ ME, PlantingaAxioms Bool Bool ddR ddE ME)⟩

/-- Tier two does not reach tier three: the contingent model's domain is not
    constant. -/
theorem tier_two_not_three :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E .two ∧ ¬ TierFrame R E .three :=
  ⟨Bool, Bool, ctR, ctE, ⟨ctME, ct_plantinga⟩,
    (fun ⟨_, _, MA⟩ => ct_not_constant (fun _ _ _ hwv hx => mpa_domain MA hwv hx) :
      ¬ ∃ G Perf, MaydoleMPA Bool Bool ctR ctE G Perf)⟩

/-- Tier three does not reach tier four: the de re model does not collapse. -/
theorem tier_three_not_four :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E .three ∧ ¬ TierFrame R E .four :=
  ⟨Bool, Unit, drR, drE, ⟨drG, drPerf, dr_maydole⟩,
    (fun ⟨_, SA⟩ => dr_no_collapse (scott_collapse SA) :
      ¬ ∃ P, ScottAxioms Bool Unit drR drE P)⟩

/-- If tier `b` does not reach tier `c`, then no tier at or below `b` does: any
    frame of the lower tier that supported `c` would refute the separation. -/
theorem tier_separation_down {a b c : Tier} (hab : b.rank ≤ a.rank)
    (h : ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E a ∧ ¬ TierFrame R E c) :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      TierFrame R E b ∧ ¬ TierFrame R E c := by
  obtain ⟨W, ι, R, E, ha, hc⟩ := h
  exact ⟨W, ι, R, E, tierFrame_down a b hab ha, hc⟩

/-- Lower tiers do not support higher tiers. -/
theorem tier_separation :
    ∀ a b : Tier, a.rank < b.rank →
      ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
        TierFrame R E a ∧ ¬ TierFrame R E b
  | .zero, .one, _ => tier_zero_not_one
  | .zero, .two, _ => by
    obtain ⟨W, ι, R, E, h0, h1⟩ := tier_zero_not_one
    exact ⟨W, ι, R, E, h0, fun h2 => h1 (tierFrame_two_one h2)⟩
  | .zero, .three, _ => by
    obtain ⟨W, ι, R, E, h0, h1⟩ := tier_zero_not_one
    exact ⟨W, ι, R, E, h0, fun h3 => h1 (tierFrame_two_one (tierFrame_three_two h3))⟩
  | .zero, .four, _ => by
    obtain ⟨W, ι, R, E, h0, h1⟩ := tier_zero_not_one
    exact ⟨W, ι, R, E, h0, fun h4 =>
      h1 (tierFrame_two_one (tierFrame_three_two (tierFrame_four_three h4)))⟩
  | .one, .two, _ => tier_one_not_two
  | .two, .three, _ => tier_two_not_three
  | .three, .four, _ => tier_three_not_four
  | .one, .three, _ => by
    obtain ⟨W, ι, R, E, h1, h2⟩ := tier_one_not_two
    exact ⟨W, ι, R, E, h1, fun h3 => h2 (tierFrame_three_two h3)⟩
  | .one, .four, _ => by
    obtain ⟨W, ι, R, E, h1, h2⟩ := tier_one_not_two
    exact ⟨W, ι, R, E, h1, fun h4 => h2 (tierFrame_three_two (tierFrame_four_three h4))⟩
  | .two, .four, _ => by
    obtain ⟨W, ι, R, E, h2, h3⟩ := tier_two_not_three
    exact ⟨W, ι, R, E, h2, fun h4 => h3 (tierFrame_four_three h4)⟩
  | .zero, .zero, h => absurd h (by decide)
  | .one, .zero, h => absurd h (by decide)
  | .two, .zero, h => absurd h (by decide)
  | .three, .zero, h => absurd h (by decide)
  | .four, .zero, h => absurd h (by decide)
  | .one, .one, h => absurd h (by decide)
  | .two, .one, h => absurd h (by decide)
  | .two, .two, h => absurd h (by decide)
  | .three, .one, h => absurd h (by decide)
  | .three, .two, h => absurd h (by decide)
  | .three, .three, h => absurd h (by decide)
  | .four, .one, h => absurd h (by decide)
  | .four, .two, h => absurd h (by decide)
  | .four, .three, h => absurd h (by decide)
  | .four, .four, h => absurd h (by decide)

/-- **The classification.** One reconstruction frame-entails another exactly when
    the second's tier is at most the first's. This certifies every entry of the
    comparison diagram: entailment, strict entailment and equivalence alike. -/
theorem frame_classification (s t : Reconstruction) :
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      SystemFrame R E s → SystemFrame R E t) ↔ t.tier.rank ≤ s.tier.rank := by
  constructor
  · intro h
    by_contra hle
    have hlt : s.tier.rank < t.tier.rank := by omega
    obtain ⟨W, ι, R, E, ha, hb⟩ := tier_separation s.tier t.tier hlt
    exact hb ((systemFrame_iff_tier R E t).mp
      (h W ι R E ((systemFrame_iff_tier R E s).mpr ha)))
  · intro hle W ι R E hs
    exact (systemFrame_iff_tier R E t).mpr
      (tierFrame_down _ _ hle ((systemFrame_iff_tier R E s).mp hs))

end FrameClassification
