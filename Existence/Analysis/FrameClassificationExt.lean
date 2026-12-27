/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameCharacterisation
import Existence.Variants.FittingExtensional
import Existence.Variants.DescartesMaydole
import Existence.Variants.LeibnizQuodEns

/-!
# The frame-level classification of fourteen systems

`FrameClassification.lean` classifies eleven systems (`Reconstruction`). This file
adds three systems that are formalized in files of their own, each with a
theorem that places it in a tier:

* Fitting's extensional variant (`FittingExtAxioms`), tier two;
* Maydole's reconstruction of Descartes's argument (`DescartesMaydoleAxioms`),
  tier two;
* the two premises of Leibniz's 1676 note (`Leibniz1676Axioms`), tier zero.

A frame supports a system when some interpretation of the system's primitives
satisfies its axioms on the frame. The primitives may be of any type. Fitting's
positivity applies to sets of individuals, and Maydole's reconstruction has two
primitives. This makes no difference to the comparison, which only asks whether
such an interpretation exists.

`frame_classification_fourteen` states the classification for all fourteen
systems: `s` frame-entails `t` exactly when the tier of `t` is at most the tier
of `s`. `comparedFrame_iff_class` gives the frame class of each system.
-/

open Modal Separations

namespace FrameClassification

/-- The fourteen compared systems: the eleven of `Reconstruction`, Fitting's
    extensional variant, Maydole's reconstruction of Descartes's argument, and the
    two premises of Leibniz's 1676 note. -/
inductive ComparedSystem
  | base (s : Reconstruction)
  | fitting
  | descartesMaydole
  | leibniz1676
  deriving DecidableEq, Repr

/-- The frames supporting a compared system. -/
def ComparedFrame {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    ComparedSystem → Prop
  | .base s => SystemFrame R E s
  | .fitting => ∃ P : (ι → Prop) → W → Prop, FittingExtAxioms W ι R E P
  | .descartesMaydole =>
    ∃ (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop),
      DescartesMaydoleAxioms W ι R E SP C
  | .leibniz1676 => ∃ Perf, Leibniz1676Axioms W ι R E Perf

/-- The tier of a compared system. -/
def ComparedSystem.tier : ComparedSystem → Tier
  | .base s => s.tier
  | .fitting => .two
  | .descartesMaydole => .two
  | .leibniz1676 => .zero

/-- Each of the fourteen systems is supported by exactly the frames of its tier. -/
theorem comparedFrame_iff_tier {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (s : ComparedSystem) : ComparedFrame R E s ↔ TierFrame R E s.tier := by
  cases s with
  | base s => exact systemFrame_iff_tier R E s
  | fitting => exact fittingExt_iff_tier_two R E
  | descartesMaydole => exact descartesMaydole_iff_tier_two R E
  | leibniz1676 => exact leibniz1676_iff_tier_zero R E

/-- **The classification of the fourteen systems.** One system frame-entails
    another exactly when the second's tier is at most the first's. -/
theorem frame_classification_fourteen (s t : ComparedSystem) :
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      ComparedFrame R E s → ComparedFrame R E t) ↔ t.tier.rank ≤ s.tier.rank := by
  constructor
  · intro h
    by_contra hle
    have hlt : s.tier.rank < t.tier.rank := by omega
    obtain ⟨W, ι, R, E, ha, hb⟩ := tier_separation s.tier t.tier hlt
    exact hb ((comparedFrame_iff_tier R E t).mp
      (h W ι R E ((comparedFrame_iff_tier R E s).mpr ha)))
  · intro hle W ι R E hs
    exact (comparedFrame_iff_tier R E t).mpr
      (tierFrame_down _ _ hle ((comparedFrame_iff_tier R E s).mp hs))

/-- **The frames supporting each of the fourteen systems.** A frame supports a
    system exactly when it belongs to the frame class of the system's tier. -/
theorem comparedFrame_iff_class {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (s : ComparedSystem) : ComparedFrame R E s ↔ FrameClass R E s.tier :=
  (comparedFrame_iff_tier R E s).trans (tierFrame_iff_class R E s.tier)

end FrameClassification
