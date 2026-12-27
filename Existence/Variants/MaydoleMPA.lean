/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Variants.MaydoleVariant

/-!
# Maydole's Modal Perfection Argument, as Maydole states it

This file formalizes the Modal Perfection Argument of

  Maydole, R. (2009). "The Ontological Argument." In *The Blackwell Companion to
  Natural Theology*, ed. W. L. Craig & J. P. Moreland, pp. 553–592 (MPA at
  pp. 580–581).

with Maydole's own three premises:

* (M1) A property is a perfection only if its negation is not a perfection.
* (M2) Perfections entail only perfections.
* (M3) The property of being supreme is a perfection.

Supremity is defined from a greater-than relation `G` (Maydole's `S1`): `x` is
supreme when it is impossible that something is greater than `x`, and impossible
that something other than `x` is not exceeded by `x`.

Maydole's derivation has two parts. A reductio from M1–M3 gives `◇∃x. S x`: if
supremity were impossible, it would entail its own negation, which M2 would make a
perfection, against M1. Then the Barcan formula, a theorem of Maydole's quantified
S5 (p. 580, n. 35), and S5 give `∃x. S x`.

Two readings of the quantifier are formalized.

* `MaydoleMPA` (the official reading). The quantifiers range over existing
  individuals, and the Barcan formula is an axiom of the logic. The conclusion is
  `□∃ᴱx. S x` (`mpa_T3`), and exactly one supreme being exists at each world
  (`mpa_unique`). The Barcan formula makes the domain constant along
  accessibility (`mpa_domain`).
* `MaydoleMPAPossibilist`. The quantifiers range over all individuals, and
  existence plays no role. The argument goes through without the Barcan formula
  (`mpaP_T3`), but every S5 frame with a nonempty domain supports the system
  (`mpaP_supported`): on this reading the conclusion says nothing about what exists.

Unlike `MaydoleAxiomsGoedelised`, neither reading entails modal collapse; the
countermodel is in `Separations` (`dr_maydole`, `dr_no_collapse`).
-/

/-! ## The official reading: existing individuals and the Barcan formula -/

/-- `x` is *supreme* at `w` (Maydole's `S1`): it is impossible that an existing
    individual is greater than `x`, and impossible that an existing individual
    other than `x` is not exceeded by `x`. -/
abbrev MaydoleSupreme {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (G : ι → ι → W → Prop) : ι → W → Prop :=
  fun x w => (¬ ∃ v, R w v ∧ ∃ y, E y v ∧ G y x v) ∧
    (¬ ∃ v, R w v ∧ ∃ y, E y v ∧ y ≠ x ∧ ¬ G x y v)

/-- `φ` *entails* `ψ` at `w`: necessarily, every existing individual that is `φ`
    is `ψ`. -/
abbrev MaydoleEntails {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (φ ψ : ι → W → Prop) (w : W) : Prop :=
  ∀ v, R w v → ∀ x, E x v → φ x v → ψ x v

/-- **Maydole's Modal Perfection Argument**, official reading. The primitives are a
    greater-than relation `G` and the perfections `Perf`. -/
structure MaydoleMPA (W : Type) (ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
    (G : ι → ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- The Barcan formula `◇∃x. φ x → ∃x. ◇φ x`, a theorem of Maydole's logic. -/
  barcan : ∀ (w : W) (φ : ι → W → Prop),
    (∃ v, R w v ∧ ∃ x, E x v ∧ φ x v) → ∃ x, E x w ∧ ∃ v, R w v ∧ φ x v
  /-- (M1) A property is a perfection only if its negation is not a perfection. -/
  M1 : ∀ (w : W) (φ : ι → W → Prop), Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w
  /-- (M2) Perfections entail only perfections. -/
  M2 : ∀ (w : W) (φ ψ : ι → W → Prop),
    Perf φ w → MaydoleEntails R E φ ψ w → Perf ψ w
  /-- (M3) The property of being supreme is a perfection. -/
  M3 : ∀ w : W, Perf (MaydoleSupreme R E G) w
  /-- "Greater than" is irreflexive. Added here; not among Maydole's premises. -/
  Gr_irrefl : ∀ (w : W) (x : ι), ¬ G x x w
  /-- "Greater than" is transitive. Added here; not among Maydole's premises. -/
  Gr_trans : ∀ (w : W) (x y z : ι), G x y w → G y z w → G x z w

section Official

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}

/-- Maydole's first derivation: possibly, a supreme being exists. -/
theorem mpa_possible (MA : MaydoleMPA W ι R E G Perf) (w : W) :
    ∃ v, R w v ∧ ∃ x, E x v ∧ MaydoleSupreme R E G x v := by
  by_contra h
  have hent : MaydoleEntails R E (MaydoleSupreme R E G)
      (fun x v => ¬ MaydoleSupreme R E G x v) w := by
    intro v hv x hx hs _
    exact h ⟨v, hv, x, hx, hs⟩
  exact MA.M1 w _ (MA.M3 w) (MA.M2 w _ _ (MA.M3 w) hent)

/-- In S5, if `x` is supreme at an accessible world, it is supreme here. -/
theorem mpa_supreme_back (MA : MaydoleMPA W ι R E G Perf) {x : ι} {w v : W}
    (hwv : R w v) (h : MaydoleSupreme R E G x v) : MaydoleSupreme R E G x w := by
  obtain ⟨h1, h2⟩ := h
  have hvw : ∀ u, R w u → R v u :=
    fun u hu => MA.R_trans v w u (MA.R_symm w v hwv) hu
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hy⟩
    exact h1 ⟨u, hvw u hu, hy⟩
  · rintro ⟨u, hu, hy⟩
    exact h2 ⟨u, hvw u hu, hy⟩

/-- In S5, supremity is necessary. -/
theorem mpa_supreme_forward (MA : MaydoleMPA W ι R E G Perf) {x : ι} {w v : W}
    (hwv : R w v) (h : MaydoleSupreme R E G x w) : MaydoleSupreme R E G x v :=
  mpa_supreme_back MA (MA.R_symm w v hwv) h

/-- The Barcan formula makes the domain constant along accessibility. -/
theorem mpa_domain (MA : MaydoleMPA W ι R E G Perf) {x : ι} {w v : W}
    (hwv : R w v) (hx : E x w) : E x v := by
  obtain ⟨y, hy, _, _, hyx⟩ :=
    MA.barcan v (fun y _ => y = x) ⟨w, MA.R_symm w v hwv, x, hx, rfl⟩
  have h : y = x := hyx
  rw [h] at hy
  exact hy

/-- **Maydole's conclusion**, at every world: a supreme being exists. Since this
    holds at every world, it is `□∃ᴱx. S x`. -/
theorem mpa_T3 (MA : MaydoleMPA W ι R E G Perf) (w : W) :
    ∃ x, E x w ∧ MaydoleSupreme R E G x w := by
  obtain ⟨x, hx, v, hv, hs⟩ := MA.barcan w (MaydoleSupreme R E G) (mpa_possible MA w)
  exact ⟨x, hx, mpa_supreme_back MA hv hs⟩

/-- At most one existing individual is supreme (Maydole, p. 581). -/
theorem mpa_unique (MA : MaydoleMPA W ι R E G Perf) {x y : ι} {w : W}
    (hxE : E x w) (hyE : E y w)
    (hx : MaydoleSupreme R E G x w) (hy : MaydoleSupreme R E G y w) : x = y := by
  by_contra hne
  have hG : G x y w := by
    by_contra hg
    exact hx.2 ⟨w, MA.R_refl w, y, hyE, fun h => hne h.symm, hg⟩
  exact hy.1 ⟨w, MA.R_refl w, x, hxE, hG⟩

end Official

/-! ## The possibilist reading -/

/-- Supremity with quantifiers over all individuals. -/
abbrev MaydoleSupremeP {W ι : Type} (R : W → W → Prop) (G : ι → ι → W → Prop) :
    ι → W → Prop :=
  fun x w => (¬ ∃ v, R w v ∧ ∃ y, G y x v) ∧
    (¬ ∃ v, R w v ∧ ∃ y, y ≠ x ∧ ¬ G x y v)

/-- Entailment with quantifiers over all individuals. -/
abbrev MaydoleEntailsP {W ι : Type} (R : W → W → Prop) (φ ψ : ι → W → Prop)
    (w : W) : Prop :=
  ∀ v, R w v → ∀ x, φ x v → ψ x v

/-- **Maydole's Modal Perfection Argument**, possibilist reading. Existence plays no
    role, and the Barcan formula holds trivially. -/
structure MaydoleMPAPossibilist (W : Type) (ι : Type) (R : W → W → Prop)
    (G : ι → ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) : Prop where
  /-- S5: Accessibility is reflexive. -/
  R_refl : ∀ w : W, R w w
  /-- S5: Accessibility is symmetric. -/
  R_symm : ∀ w v : W, R w v → R v w
  /-- S5: Accessibility is transitive. -/
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  /-- (M1) A property is a perfection only if its negation is not a perfection. -/
  M1 : ∀ (w : W) (φ : ι → W → Prop), Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w
  /-- (M2) Perfections entail only perfections. -/
  M2 : ∀ (w : W) (φ ψ : ι → W → Prop),
    Perf φ w → MaydoleEntailsP R φ ψ w → Perf ψ w
  /-- (M3) The property of being supreme is a perfection. -/
  M3 : ∀ w : W, Perf (MaydoleSupremeP R G) w

section Possibilist

variable {W ι : Type} {R : W → W → Prop}
  {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}

/-- Possibly, something is supreme. -/
theorem mpaP_possible (MA : MaydoleMPAPossibilist W ι R G Perf) (w : W) :
    ∃ v, R w v ∧ ∃ x, MaydoleSupremeP R G x v := by
  by_contra h
  have hent : MaydoleEntailsP R (MaydoleSupremeP R G)
      (fun x v => ¬ MaydoleSupremeP R G x v) w := by
    intro v hv x hs _
    exact h ⟨v, hv, x, hs⟩
  exact MA.M1 w _ (MA.M3 w) (MA.M2 w _ _ (MA.M3 w) hent)

/-- In S5, if `x` is supreme at an accessible world, it is supreme here. -/
theorem mpaP_supreme_back (MA : MaydoleMPAPossibilist W ι R G Perf) {x : ι}
    {w v : W} (hwv : R w v) (h : MaydoleSupremeP R G x v) :
    MaydoleSupremeP R G x w := by
  obtain ⟨h1, h2⟩ := h
  have hvw : ∀ u, R w u → R v u :=
    fun u hu => MA.R_trans v w u (MA.R_symm w v hwv) hu
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hy⟩
    exact h1 ⟨u, hvw u hu, hy⟩
  · rintro ⟨u, hu, hy⟩
    exact h2 ⟨u, hvw u hu, hy⟩

/-- At every world, something is supreme. No Barcan axiom is needed. -/
theorem mpaP_T3 (MA : MaydoleMPAPossibilist W ι R G Perf) (w : W) :
    ∃ x, MaydoleSupremeP R G x w := by
  obtain ⟨v, hv, x, hs⟩ := mpaP_possible MA w
  exact ⟨x, mpaP_supreme_back MA hv hs⟩

/-- At most one individual is supreme. -/
theorem mpaP_unique (MA : MaydoleMPAPossibilist W ι R G Perf) {x y : ι} {w : W}
    (hx : MaydoleSupremeP R G x w) (hy : MaydoleSupremeP R G y w) : x = y := by
  by_contra hne
  have hG : G x y w := by
    by_contra hg
    exact hx.2 ⟨w, MA.R_refl w, y, fun h => hne h.symm, hg⟩
  exact hy.1 ⟨w, MA.R_refl w, x, hG⟩

end Possibilist

/-- **The possibilist reading asks only for a nonempty domain.** Every S5 frame
    with at least one individual supports it: make one individual greater than all
    others, and let the perfections be the properties it has necessarily. -/
theorem mpaP_supported {W ι : Type} {R : W → W → Prop} (hrefl : ∀ w : W, R w w)
    (hsymm : ∀ w v : W, R w v → R v w)
    (htrans : ∀ w v u : W, R w v → R v u → R w u) (x0 : ι) :
    ∃ G Perf, MaydoleMPAPossibilist W ι R G Perf := by
  refine ⟨fun a b _ => a = x0 ∧ b ≠ x0, fun φ w => ∀ v, R w v → φ x0 v, ?_⟩
  exact {
    R_refl := hrefl
    R_symm := hsymm
    R_trans := htrans
    M1 := fun w _ h h' => h' w (hrefl w) (h w (hrefl w))
    M2 := fun _ _ _ h he v hv => he v hv x0 (h v hv)
    M3 := fun _ v _ => by
      refine ⟨?_, ?_⟩
      · rintro ⟨_, _, _, _, hne⟩
        exact hne rfl
      · rintro ⟨_, _, _, hne, hng⟩
        exact hng ⟨rfl, hne⟩ }
