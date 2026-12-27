/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameClassification

/-!
# The tiers as classes of frames

`FrameClassification` shows that the frames supporting a system depend only on its
tier. This file says which frames those are. Each tier is characterised by a
condition on the frame `(W, R, E)` alone (`tierFrame_iff_class`):

* tier 0: S5, and from every world some world with an existing individual is
  accessible (possibly something exists);
* tier 1: S5, and at every world something exists;
* tier 2: S5, and a necessary being is possible (`NecessaryBeingPossible`);
* tier 3: S5, the domain is constant along accessibility, and at every world
  something exists;
* tier 4: accessibility is the identity (each world sees only itself), and at every
  world something exists.

The characterisation of tier 4 makes explicit what modal collapse costs in the
shallow embedding: since every function `W → Prop` is a proposition, collapse
forces each world to see only itself.

All statements concern *standard* models of the embedding, in which properties
and propositions range over all functions. They are not claims about Henkin models.
-/

open Separations

namespace FrameClassification

/-- The S5 frame conditions. -/
def S5Frame {W : Type} (R : W → W → Prop) : Prop :=
  (∀ w, R w w) ∧ (∀ w v, R w v → R v w) ∧ (∀ w v u, R w v → R v u → R w u)

/-- The class of frames of each tier. -/
def FrameClass {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : Tier → Prop
  | .zero => S5Frame R ∧ ∀ w, ∃ v, R w v ∧ ∃ x, E x v
  | .one => S5Frame R ∧ ∀ w, ∃ x, E x w
  | .two => S5Frame R ∧ NecessaryBeingPossible R E
  | .three => S5Frame R ∧ (∀ w v x, R w v → E x w → E x v) ∧ ∀ w, ∃ x, E x w
  | .four => S5Frame R ∧ (∀ w v, R w v → v = w) ∧ ∀ w, ∃ x, E x w

/-! ## Tier 0 -/

theorem tierZero_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    TierFrame R E .zero ↔ FrameClass R E .zero := by
  show (∃ Perf, LeibnizAxioms W ι R E Perf) ↔
    S5Frame R ∧ ∀ w, ∃ v, R w v ∧ ∃ x, E x v
  rw [leibnizCore_frame_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-! ## Tier 1 -/

theorem tierOne_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    TierFrame R E .one ↔ FrameClass R E .one := by
  show (∃ G, AnselmAxioms W ι R E G) ↔ S5Frame R ∧ ∀ w, ∃ x, E x w
  constructor
  · rintro ⟨G, AA⟩
    refine ⟨⟨AA.R_refl, AA.R_symm, AA.R_trans⟩, fun w => ?_⟩
    obtain ⟨x, hx, -⟩ := anselm_proslogion_II AA w
    exact ⟨x, hx⟩
  · rintro ⟨⟨hrefl, hsymm, htrans⟩, hex⟩
    refine ⟨E, ?_⟩
    exact {
      R_refl := hrefl
      R_symm := hsymm
      R_trans := htrans
      A1_conceivability := fun w => by
        obtain ⟨x, hx⟩ := hex w
        exact ⟨w, hrefl w, x, hx, hx⟩
      A2_necessary_if_exists := fun _ _ v _ => by
        obtain ⟨x, hx⟩ := hex v
        exact ⟨x, hx, hx⟩ }

/-! ## Tier 2 -/

theorem tierTwo_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    TierFrame R E .two ↔ FrameClass R E .two := by
  show (∃ ME, PlantingaAxioms W ι R E ME) ↔ S5Frame R ∧ NecessaryBeingPossible R E
  constructor
  · rintro ⟨ME, PA⟩
    exact ⟨⟨PA.R_refl, PA.R_symm, PA.R_trans⟩, plantinga_necessary_being PA⟩
  · rintro ⟨⟨hrefl, hsymm, htrans⟩, hnb⟩
    refine ⟨fun _ _ => True, ?_⟩
    exact {
      R_refl := hrefl
      R_symm := hsymm
      R_trans := htrans
      possibility := fun w => by
        obtain ⟨v, hv, x, hx⟩ := hnb w
        refine ⟨v, hv, x, hx v (hrefl v), ?_⟩
        intro u hu
        exact ⟨hx u hu, trivial⟩ }

/-! ## Tier 3 -/

/-- An individual chosen among those existing at `w`. With a constant domain the
    choice depends only on the class of mutually accessible worlds. -/
noncomputable def exPick {W ι : Type} [Nonempty ι] (E : ι → W → Prop) (w : W) : ι :=
  Classical.epsilon (fun x => E x w)

theorem tierThree_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    TierFrame R E .three ↔ FrameClass R E .three := by
  show (∃ G Perf, MaydoleMPA W ι R E G Perf) ↔
    S5Frame R ∧ (∀ w v x, R w v → E x w → E x v) ∧ ∀ w, ∃ x, E x w
  constructor
  · rintro ⟨G, Perf, MA⟩
    refine ⟨⟨MA.R_refl, MA.R_symm, MA.R_trans⟩,
      fun _ _ _ hwv hx => mpa_domain MA hwv hx, fun w => ?_⟩
    obtain ⟨x, hx, -⟩ := mpa_T3 MA w
    exact ⟨x, hx⟩
  · rintro ⟨⟨hrefl, hsymm, htrans⟩, hconst, hex⟩
    by_cases hW : Nonempty W
    · obtain ⟨w0⟩ := hW
      obtain ⟨x0, _⟩ := hex w0
      haveI : Nonempty ι := ⟨x0⟩
      have hg : ∀ w, E (exPick E w) w := fun w => Classical.epsilon_spec (hex w)
      have key : ∀ w v, R w v → exPick E w = exPick E v := by
        intro w v hwv
        have hset : (fun x => E x w) = (fun x => E x v) := by
          funext x
          apply propext
          exact ⟨hconst w v x hwv, hconst v w x (hsymm w v hwv)⟩
        unfold exPick
        rw [hset]
      refine ⟨fun a b u => a = exPick E u ∧ b ≠ exPick E u,
        fun φ w => ∀ v, R w v → φ (exPick E w) v, ?_⟩
      exact {
        R_refl := hrefl
        R_symm := hsymm
        R_trans := htrans
        barcan := fun w _ ⟨v, hv, x, hx, hφ⟩ =>
          ⟨x, hconst v w x (hsymm w v hv) hx, v, hv, hφ⟩
        M1 := fun w _ h h' => h' w (hrefl w) (h w (hrefl w))
        M2 := fun w _ _ h hent v hv =>
          hent v hv _ (hconst w v _ hv (hg w)) (h v hv)
        Gr_irrefl := fun _ _ h => h.2 h.1
        Gr_trans := fun _ _ _ _ h1 h2 => absurd h2.1 h1.2
        M3 := fun w v hv => by
          refine ⟨?_, ?_⟩
          · rintro ⟨u, hu, y, _, hy1, hy2⟩
            apply hy2
            rw [key w u (htrans w v u hv hu)]
          · rintro ⟨u, hu, y, _, hne, hnG⟩
            apply hnG
            refine ⟨key w u (htrans w v u hv hu), ?_⟩
            rw [← key w u (htrans w v u hv hu)]
            exact hne }
    · exact ⟨fun _ _ _ => True, fun _ _ => True,
        { R_refl := hrefl
          R_symm := hsymm
          R_trans := htrans
          barcan := fun w => (hW ⟨w⟩).elim
          M1 := fun w => (hW ⟨w⟩).elim
          M2 := fun w => (hW ⟨w⟩).elim
          M3 := fun w => (hW ⟨w⟩).elim
          Gr_irrefl := fun w => (hW ⟨w⟩).elim
          Gr_trans := fun w => (hW ⟨w⟩).elim }⟩

/-! ## Tier 4 -/

theorem tierFour_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    TierFrame R E .four ↔ FrameClass R E .four := by
  show (∃ P, ScottAxioms W ι R E P) ↔
    S5Frame R ∧ (∀ w v, R w v → v = w) ∧ ∀ w, ∃ x, E x w
  constructor
  · rintro ⟨P, SA⟩
    have hcol : ∀ w v, R w v → v = w := fun w v hv =>
      scott_collapse SA (fun u => u = w) w rfl v hv
    refine ⟨⟨SA.R_refl, SA.R_symm, SA.R_trans⟩, hcol, fun w => ?_⟩
    obtain ⟨v, hv, x, hx, -⟩ := (scott_implies_plantinga SA).possibility w
    rw [hcol w v hv] at hx
    exact ⟨x, hx⟩
  · rintro ⟨⟨hrefl, hsymm, htrans⟩, hdisc, hex⟩
    choose g hg using hex
    refine ⟨fun φ w => φ (g w) w, ?_⟩
    exact {
      R_refl := hrefl
      R_symm := hsymm
      R_trans := htrans
      A1 := fun _ _ => Iff.rfl
      A2 := fun w _ _ h hent => hent w (hrefl w) (g w) (hg w) h
      A3 := fun _ _ h => h
      A4 := fun w _ h v hv => by
        have hvw : v = w := hdisc w v hv
        subst hvw
        exact h
      A5 := fun w => by
        intro φ hφ v hv
        have hvw : v = w := hdisc w v hv
        subst hvw
        exact ⟨g v, hg v, hφ.1⟩ }

/-! ## Descartes's own premises -/

/-- **Descartes's own premises ask nothing of a frame.** Every S5 frame supports
    D1 and D2: let every property be a perfection. The top-tier placement of
    Descartes's system therefore comes from the possibility premise D3, which is
    Leibniz's addition, together with Scott's necessary existence. -/
theorem descartesOwn_frame_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ Perf, DescartesOwnAxioms W ι R E Perf) ↔ S5Frame R := by
  constructor
  · rintro ⟨_, DA⟩
    exact ⟨DA.R_refl, DA.R_symm, DA.R_trans⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ _ => True, h1, h2, h3, fun _ => trivial, fun _ => trivial⟩

/-! ## The characterisation -/

/-- **Each tier is a class of frames.** -/
theorem tierFrame_iff_class {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    ∀ t : Tier, TierFrame R E t ↔ FrameClass R E t
  | .zero => tierZero_iff R E
  | .one => tierOne_iff R E
  | .two => tierTwo_iff R E
  | .three => tierThree_iff R E
  | .four => tierFour_iff R E

/-- **The frames supporting each of the eleven systems.** A frame supports a system
    exactly when it belongs to the frame class of the system's tier. -/
theorem systemFrame_iff_class {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (s : Reconstruction) : SystemFrame R E s ↔ FrameClass R E s.tier :=
  (systemFrame_iff_tier R E s).trans (tierFrame_iff_class R E s.tier)

end FrameClassification
