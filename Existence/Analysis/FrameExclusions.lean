/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameCharacterisation
import Existence.Variants.Pruss2012Variant
import Existence.Variants.PrussVariant

/-!
# Where the systems outside the classification would sit

Four systems in the artefact are not among the eleven of `Reconstruction`. This
file says where they would sit if they were included.

* The one-sided reading of Anderson (`AndersonOneSidedAxioms`) belongs to tier 4.
  Its weak A1, its A2 and Scott's A5 already force accessibility to be the identity
  (`oneSided_collapse`), so its frames are exactly the tier-4 frames
  (`oneSided_frame_iff`).
* Pruss's 2009 system has no existence predicate. Its frames are the S5 frames
  with individuals whenever there are worlds (`pruss_frame_iff`), whatever the
  existence predicate. So it sits strictly below tier 0 (`pruss_below_tierZero`).
  His 2012 system has the same frames (`prussN3_frame_iff`).
* The Gödelised reading of Maydole is Scott's system relabelled
  (`maydole_iff_scott`), and so belongs to tier 4.

As elsewhere, these are statements about standard models.
-/

open Modal Separations

namespace FrameClassification

/-- **The one-sided reading of Anderson collapses the worlds.** Its weak A1, A2 and
    Scott's A5 force accessibility to be the identity, and something exists at every
    world. The argument uses a world-naming essence, as `descartes_worlds_collapse`
    does. -/
theorem oneSided_collapse {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : AndersonOneSidedAxioms W ι R E P) :
    (∀ w v, R w v → v = w) ∧ ∀ w, ∃ x, E x w := by
  have hT1 : ∀ w, ∃ u, R w u ∧ ∃ x, E x u ∧ NecExistence R E x u := by
    intro w
    by_contra h
    push_neg at h
    have hneg : P (fun x v => ¬ NecExistence R E x v) w :=
      AA.A2 w (NecExistence R E) (fun x v => ¬ NecExistence R E x v) (AA.A5 w)
        (fun u hu y hy _ => h u hu y hy)
    exact AA.A1 w _ ⟨AA.A5 w, hneg⟩
  have key : ∀ (u : W) (x : ι), NecExistence R E x u → ∀ t, R u t → t = u := by
    intro u x hx t hut
    have hess : Essence R E (fun y t => ∀ ψ : ι → W → Prop, ψ x u → ψ y t) x u :=
      ⟨fun _ h => h, fun ψ hψ _ _ _ _ hy => hy ψ hψ⟩
    obtain ⟨y, -, hy⟩ := hx _ hess t hut
    exact hy (fun _ s => s = u) rfl
  have hdisc : ∀ w v, R w v → v = w := by
    intro w v hwv
    obtain ⟨u, hwu, x, -, hx⟩ := hT1 w
    have huw := AA.R_symm w u hwu
    exact (key u x hx v (AA.R_trans u w v huw hwv)).trans (key u x hx w huw).symm
  refine ⟨hdisc, fun w => ?_⟩
  obtain ⟨u, hwu, x, hx, -⟩ := hT1 w
  rw [hdisc w u hwu] at hx
  exact ⟨x, hx⟩

/-- **The one-sided reading of Anderson belongs to tier 4.** -/
theorem oneSided_frame_iff {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ P, AndersonOneSidedAxioms W ι R E P) ↔ FrameClass R E .four := by
  show (∃ P, AndersonOneSidedAxioms W ι R E P) ↔
    S5Frame R ∧ (∀ w v, R w v → v = w) ∧ ∀ w, ∃ x, E x w
  constructor
  · rintro ⟨P, AA⟩
    obtain ⟨hdisc, hex⟩ := oneSided_collapse AA
    exact ⟨⟨AA.R_refl, AA.R_symm, AA.R_trans⟩, hdisc, hex⟩
  · intro h
    obtain ⟨P, SA⟩ := (tierFour_iff R E).mpr h
    have hdisc : ∀ w v, R w v → v = w := h.2.1
    exact ⟨P,
      { R_refl := SA.R_refl
        R_symm := SA.R_symm
        R_trans := SA.R_trans
        A1 := fun w φ ⟨h1, h2⟩ => (SA.A1 w φ).mpr h2 h1
        A2 := SA.A2
        A3 := fun w => SA.A2 w (Godlike P) (AndersonGodlike R P) (SA.A3 w)
          (fun v _ y _ hG u hvu φ hφ => by
            have huv : u = v := hdisc v u hvu
            subst huv
            exact hG φ hφ)
        A4 := SA.A4
        A5 := SA.A5 }⟩

/-- **Pruss's frames.** Pruss's 2009 system places no condition on existence: a
    frame supports it exactly when it is S5 and has individuals if it has worlds. -/
theorem pruss_frame_iff {W : Type} (ι : Type) (R : W → W → Prop) :
    (∃ P, PrussAxioms W ι R P) ↔ S5Frame R ∧ (Nonempty W → Nonempty ι) := by
  constructor
  · rintro ⟨P, PA⟩
    refine ⟨⟨PA.R_refl, PA.R_symm, PA.R_trans⟩, fun ⟨w⟩ => ?_⟩
    by_contra hι
    have hfun : (fun x v => ¬ PrussNE R x v) = PrussNE R :=
      funext fun x => (hι ⟨x⟩).elim
    have hneg : P (fun x v => ¬ PrussNE R x v) w := by
      rw [hfun]
      exact PA.N1 w
    exact PA.F1 w _ (PA.N1 w) hneg
  · rintro ⟨⟨hr, hs, ht⟩, hne⟩
    by_cases hW : Nonempty W
    · obtain ⟨a⟩ := hne hW
      exact ⟨fun φ w => ∀ v, R w v → φ a v,
        { R_refl := hr
          R_symm := hs
          R_trans := ht
          F1 := fun w _ h h' => h' w (hr w) (h w (hr w))
          F2 := fun _ _ _ h hent v hv => hent v hv a (h v hv)
          N1 := fun _ _ _ =>
            ⟨fun y _ => y = a, fun _ _ => rfl, fun _ _ => ⟨a, rfl⟩,
              fun _ _ _ hy => hy⟩ }⟩
    · exact ⟨fun _ _ => True,
        { R_refl := hr
          R_symm := hs
          R_trans := ht
          F1 := fun w => (hW ⟨w⟩).elim
          F2 := fun w => (hW ⟨w⟩).elim
          N1 := fun w => (hW ⟨w⟩).elim }⟩

/-- **Pruss's system sits strictly below tier 0**: it is supported by a frame on
    which nothing exists anywhere, which supports none of the eleven systems. -/
theorem pruss_below_tierZero :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      (∃ P, PrussAxioms W ι R P) ∧ ¬ FrameClass R E .zero :=
  ⟨Unit, Unit, fun _ _ => True, fun _ _ => False,
    (pruss_frame_iff Unit (fun (_ _ : Unit) => True)).mpr
      ⟨⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
        fun _ => ⟨()⟩⟩,
    fun h => by
      have h' : S5Frame (fun (_ _ : Unit) => True) ∧
          ∀ w : Unit, ∃ v, (fun (_ _ : Unit) => True) w v ∧
            ∃ x : Unit, (fun (_ _ : Unit) => False) x v := h
      obtain ⟨_, hz⟩ := h'
      obtain ⟨_, _, _, hx⟩ := hz ()
      exact hx⟩

/-- **The frames of Pruss's 2012 system** are those of his 2009 system: the extra
    axiom N3 places no further condition on a frame. -/
theorem prussN3_frame_iff {W : Type} (ι : Type) (R : W → W → Prop) :
    (∃ P, PrussAxiomsN3 W ι R P) ↔ S5Frame R ∧ (Nonempty W → Nonempty ι) := by
  constructor
  · rintro ⟨P, PA⟩
    exact (pruss_frame_iff ι R).mp ⟨P, PA.toPrussAxioms⟩
  · rintro ⟨⟨hr, hs, ht⟩, hne⟩
    by_cases hW : Nonempty W
    · obtain ⟨a⟩ := hne hW
      exact ⟨fun φ w => ∀ v, R w v → φ a v,
        { R_refl := hr
          R_symm := hs
          R_trans := ht
          F1 := fun w _ h h' => h' w (hr w) (h w (hr w))
          F2 := fun _ _ _ h hent v hv => hent v hv a (h v hv)
          N1 := fun _ _ _ =>
            ⟨fun y _ => y = a, fun _ _ => rfl, fun _ _ => ⟨a, rfl⟩,
              fun _ _ _ hy => hy⟩
          N3 := fun _ => ⟨fun y _ => y = a, fun _ _ _ _ _ _ => rfl,
            fun _ _ _ _ hx hy => hx.trans hy.symm⟩ }⟩
    · exact ⟨fun _ _ => True,
        { R_refl := hr
          R_symm := hs
          R_trans := ht
          F1 := fun w => (hW ⟨w⟩).elim
          F2 := fun w => (hW ⟨w⟩).elim
          N1 := fun w => (hW ⟨w⟩).elim
          N3 := fun w => (hW ⟨w⟩).elim }⟩

end FrameClassification
