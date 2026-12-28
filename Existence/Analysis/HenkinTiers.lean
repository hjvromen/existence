/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.HenkinCountermodels
import Existence.Analysis.FrameClassificationExt
import Existence.Analysis.IndependenceResults
import Existence.Infrastructure.FirstOrderModalLogic

/-!
# The ordering of the systems in Henkin semantics

`HenkinSemantics.lean` determines the frames of Scott's system in Henkin semantics.
This file does the same for the other systems of the comparison.

* Four systems (Plantinga, Anselm, Malcolm, Hartshorne) have no quantifier over
  propositions or properties. Their axioms are the same in both semantics.
* For Leibniz's core, his 1676 premises, Spinoza, Anderson, Maydole, Maydole's
  Descartes and Fitting, the axioms are stated with the higher-order quantifiers over
  the domains. Each system is supported by the same frames as in standard semantics.
* The primitives of a system belong to the domains, because the object language has
  constants for them.
* Fitting's system also has extensional properties. Its object language has a type of
  sets and an operator that gives the extension of a property at a world.
* `henkinFrame_iff_class`: a frame supports a system in Henkin semantics exactly when it
  satisfies the condition of its tier, where Scott's system and Leibniz's extended
  system now belong to tier 3. Descartes's system with `D3` is not covered.
* `henkin_classification`: the resulting ordering of these thirteen systems.
* Descartes's system with `D3` lies strictly between tier 0 and tier 3, and it is
  incomparable with the systems of tiers 1 and 2 (`henkinDescartes_of_tier_three`,
  `henkinDescartes_tier_zero`, `henkin_descartes_not_tier_one`,
  `henkin_tier_two_not_descartes`).
* `A1`, `A2`, `A3` and `A5` are independent in Henkin semantics too, because a standard
  model is a Henkin model. For `A4`, see `henkin_A4_independent`.
* `henkin_A4_of_worldNaming`: `A4` is redundant in Henkin models that contain a
  world-naming proposition for every world.
-/

open Modal FrameClassification Separations

namespace HenkinSemantics

/-! ## 1. Definable properties -/

section Definable

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- Conjunction, defined from implication and negation. -/
abbrev HTm.and {Γ : List HTy} (s t : HTm Γ .prop) : HTm Γ .prop := .neg (.imp s (.neg t))

/-- Equivalence, defined from implication and conjunction. -/
abbrev HTm.iff {Γ : List HTy} (s t : HTm Γ .prop) : HTm Γ .prop :=
  .and (.imp s t) (.imp t s)

/-- An assignment with one more value in the domains is in the domains. -/
theorem cons_mem {Γ : List HTy} {a : HTy} {x : HInterp W ι a} {e : HEnv W ι Γ}
    (hx : D a x) (he : ∀ b v, D b (e b v)) : ∀ b v, D b (e.cons x b v)
  | _, .z => hx
  | _, .s v => he _ v

/-- The domain of properties is closed under conjunction. -/
theorem Comprehensive.and (hC : Comprehensive R E P D) {φ ψ : ι → W → Prop}
    (hφ : D .property φ) (hψ : D .property ψ) : D .property (fun x v => φ x v ∧ ψ x v) := by
  have h := hC.term (Γ := [.property, .property]) (a := .property)
    (.lam (.and (.app (.var (.s .z)) (.var .z)) (.app (.var (.s (.s .z))) (.var .z))))
    ((env₁ ψ).cons φ) (cons_mem hφ (env₁_mem hψ))
  refine cast (congrArg (D .property) ?_) h
  funext x v
  simp [HTm.eval, HEnv.cons]

/-- Being identical to a given individual is in the domain of properties. -/
theorem Comprehensive.eqTo (hC : Comprehensive R E P D) (a : ι) :
    D .property (fun x _ => x = a) :=
  hC.term (Γ := [.indiv]) (a := .property) (.lam (.eq (.var .z) (.var (.s .z)))) (env₁ a)
    (env₁_mem (hC.indiv a))

/-- Necessary existence is in the domain of properties. -/
theorem Comprehensive.necExistence (hC : Comprehensive R E P D) :
    D .property (HNecExistence R E D) := by
  have h := hC.term (a := .property)
    (.lam (.all (a := .property) (.imp
      (.and (.app (.var .z) (.var (.s .z)))
        (.all (a := .property) (.imp (.app (.var .z) (.var (.s (.s .z))))
          (.box (.all (a := .indiv) (.imp (.app .exi (.var .z))
            (.imp (.app (.var (.s (.s .z))) (.var .z))
              (.app (.var (.s .z)) (.var .z)))))))))
      (.box (.neg (.all (a := .indiv) (.neg (.and (.app .exi (.var .z))
        (.app (.var (.s .z)) (.var .z)))))))))) HEnv.nil nil_mem
  refine cast (congrArg (D .property) ?_) h
  funext x w
  simp [HTm.eval, HEnv.cons, HNecExistence, HEssence, hC.indiv]

end Definable

/-! ## 2. Leibniz (tier 0) -/

section Leibniz

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {Perf : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- The Gödel-style core for Leibniz, with the quantifiers over the domains. -/
structure HenkinLeibniz (R : W → W → Prop) (E : ι → W → Prop)
    (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  L1 : ∀ w φ, D .property φ → Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w
  L2 : ∀ w φ ψ, D .property φ → D .property ψ → Perf φ w →
    (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → Perf ψ w
  L3 : ∀ w, Perf (HGodlike Perf D) w

/-- Leibniz's premises of 1676, with the quantifier over the domain. -/
structure HenkinLeibniz1676 (R : W → W → Prop) (E : ι → W → Prop)
    (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  Q1 : ∀ w, ∃ v, R w v ∧ ∃ x, HGodlike Perf D x v
  Q2 : ∀ w, Perf E w

/-- The extended system for Leibniz, with the quantifiers over the domains. -/
structure HenkinLeibnizExt (R : W → W → Prop) (E : ι → W → Prop)
    (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop
    extends HenkinLeibniz R E Perf D where
  L1' : ∀ w φ, D .property φ → ¬ Perf φ w → Perf (fun x v => ¬ φ x v) w
  L4 : ∀ w φ, D .property φ → Perf φ w → ∀ v, R w v → Perf φ v
  L5 : ∀ w, Perf (HNecExistence R E D) w

/-- The extended system for Leibniz is Scott's system, also in Henkin semantics. -/
theorem henkinLeibnizExt_iff_scott :
    HenkinLeibnizExt R E Perf D ↔ HenkinScott R E Perf D := by
  constructor
  · intro h
    exact ⟨h.R_refl, h.R_symm, h.R_trans,
      fun w φ hφ => ⟨h.L1' w φ hφ, fun h1 h2 => h.L1 w φ hφ h2 h1⟩, h.L2, h.L3, h.L4, h.L5⟩
  · intro h
    exact ⟨⟨h.R_refl, h.R_symm, h.R_trans, fun w φ hφ h1 h2 => (h.A1 w φ hφ).mpr h2 h1,
      h.A2, h.A3⟩, fun w φ hφ => (h.A1 w φ hφ).mp, h.A4, h.A5⟩

/-- With full domains, having every perfection in the domain is having every perfection. -/
theorem hGodlike_full : HGodlike Perf (fun _ _ => True) = Godlike Perf := by
  funext x w
  exact propext ⟨fun h φ hφ => h φ trivial hφ, fun h φ _ hφ => h φ hφ⟩

/-- Leibniz's core proves that possibly, a most perfect being exists. -/
theorem henkinLeibniz_possible (hC : Comprehensive R E Perf D)
    (h : HenkinLeibniz R E Perf D) (w : W) :
    ∃ v, R w v ∧ ∃ x, E x v ∧ HGodlike Perf D x v := by
  by_contra hn
  exact h.L1 w _ hC.godlike (h.L3 w)
    (h.L2 w _ _ hC.godlike (hC.neg hC.godlike) (h.L3 w)
      fun v hv y hy hG _ => hn ⟨v, hv, y, hy, hG⟩)

/-- **Leibniz's core in Henkin semantics**: the frames are those of tier 0. -/
theorem henkinLeibniz_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ HenkinLeibniz R E Perf D) ↔ FrameClass R E .zero := by
  constructor
  · rintro ⟨Perf, D, hC, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨v, hv, x, hx, _⟩ := henkinLeibniz_possible hC h w
    exact ⟨v, hv, x, hx⟩
  · intro hF
    obtain ⟨Perf, h⟩ := (tierZero_iff R E).mpr hF
    exact ⟨Perf, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      h.R_refl, h.R_symm, h.R_trans, fun w φ _ => h.L1 w φ, fun w φ ψ _ _ => h.L2 w φ ψ,
      fun w => hGodlike_full (Perf := Perf) ▸ h.L3 w⟩

/-- **Leibniz's 1676 premises in Henkin semantics**: the frames are those of tier 0. -/
theorem henkinLeibniz1676_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ HenkinLeibniz1676 R E Perf D) ↔ FrameClass R E .zero := by
  constructor
  · rintro ⟨Perf, D, hC, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨v, hv, x, hx⟩ := h.Q1 w
    exact ⟨v, hv, x, hx E (hC.term (a := .property) .exi HEnv.nil nil_mem) (h.Q2 v)⟩
  · intro hF
    obtain ⟨Perf, h⟩ := (comparedFrame_iff_class R E .leibniz1676).mpr hF
    exact ⟨Perf, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      h.R_refl, h.R_symm, h.R_trans, fun w => hGodlike_full (Perf := Perf) ▸ h.Q1 w, h.Q2⟩

/-- **The extended system for Leibniz in Henkin semantics**: the frames are those of
    tier 3, as for Scott's system. -/
theorem henkinLeibnizExt_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ HenkinLeibnizExt R E Perf D) ↔ FrameClass R E .three := by
  simp only [henkinLeibnizExt_iff_scott]
  exact henkinScott_iff_tier_three R E

end Leibniz

/-! ## 3. Spinoza, Anderson and Maydole's Descartes (tier 2) -/

section TierTwo

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- Being a substance, with the quantifier over the domain of properties. -/
def HSubstance (E : ι → W → Prop) (A : (ι → W → Prop) → W → Prop) (D : Domains W ι) :
    ι → W → Prop :=
  fun x w => E x w ∧ ∀ φ, D .property φ → A φ w → φ x w

/-- Spinoza's system, with the quantifiers over the domains. -/
structure HenkinSpinoza (R : W → W → Prop) (E : ι → W → Prop)
    (A : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  S_attr_nonempty : ∀ w, ∃ φ, D .property φ ∧ A φ w
  S_prop5 : ∀ w x y, HSubstance E A D x w → HSubstance E A D y w → x = y
  S_prop7 : ∀ w x, HSubstance E A D x w → ∀ v, R w v → HSubstance E A D x v
  S_possible_substance : ∀ w, ∃ v, R w v ∧ ∃ x, HSubstance E A D x v

/-- **Spinoza's system in Henkin semantics**: the frames are those of tier 2. -/
theorem henkinSpinoza_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (A : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E A D ∧ HenkinSpinoza R E A D) ↔ FrameClass R E .two := by
  constructor
  · rintro ⟨A, D, _, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨v, hv, x, hx⟩ := h.S_possible_substance w
    exact ⟨v, hv, x, fun u hu => (h.S_prop7 v x hx u hu).1⟩
  · intro hF
    obtain ⟨A, h⟩ := (systemFrame_iff_class R E .spinoza).mpr hF
    have hS : HSubstance E A (fun _ _ => True) = SpinozaSubstance E A := by
      funext x w
      exact propext ⟨fun k => ⟨k.1, fun φ hφ => k.2 φ trivial hφ⟩,
        fun k => ⟨k.1, fun φ _ hφ => k.2 φ hφ⟩⟩
    refine ⟨A, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      h.R_refl, h.R_symm, h.R_trans, fun w => ?_, ?_, ?_, ?_⟩
    · obtain ⟨φ, hφ⟩ := h.S_attr_nonempty w
      exact ⟨φ, trivial, hφ⟩
    · rw [hS]; exact h.S_prop5
    · rw [hS]; exact h.S_prop7
    · rw [hS]; exact h.S_possible_substance

/-- Anderson's `G*`, with the quantifier over the domain of properties. -/
def HGStar (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) :
    ι → W → Prop :=
  fun x w => ∀ φ, D .property φ → (P φ w ↔ ∀ v, R w v → φ x v)

/-- Anderson's `Ess*`, with the quantifier over the domain of properties. -/
def HEssStar (R : W → W → Prop) (D : Domains W ι) (φ : ι → W → Prop) (x : ι) :
    W → Prop :=
  fun w => ∀ ψ, D .property ψ →
    ((∀ v, R w v → ψ x v) ↔ (∀ v, R w v → ∀ y, φ y v → ψ y v))

/-- Anderson's `NE*`, with the quantifier over the domain of properties. -/
def HNEStar (R : W → W → Prop) (E : ι → W → Prop) (D : Domains W ι) : ι → W → Prop :=
  fun x w => ∀ φ, D .property φ → HEssStar R D φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v

/-- Anderson's system, with the higher-order quantifiers over the domains. -/
structure HenkinAnderson (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  A1 : ∀ w φ, D .property φ → P φ w → ¬ P (fun x v => ¬ φ x v) w
  A2 : ∀ w φ ψ, D .property φ → D .property ψ → P φ w →
    (∀ v, R w v → ∀ y, φ y v → ψ y v) → P ψ w
  A3 : ∀ w, P (HGStar R P D) w
  A4 : ∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v
  A5 : ∀ w, P (HNEStar R E D) w

/-- Being `G*` is in the domain of properties. -/
theorem Comprehensive.gStar (hC : Comprehensive R E P D) :
    D .property (HGStar R P D) := by
  have h := hC.term (a := .property)
    (.lam (.all (a := .property) (.iff (.app .pos (.var .z))
      (.box (.app (.var .z) (.var (.s .z))))))) HEnv.nil nil_mem
  refine cast (congrArg (D .property) ?_) h
  funext x w
  simp [HTm.eval, HEnv.cons, HGStar, iff_def]

/-- `NE*` is in the domain of properties. -/
theorem Comprehensive.neStar (hC : Comprehensive R E P D) :
    D .property (HNEStar R E D) := by
  have h := hC.term (a := .property)
    (.lam (.all (a := .property) (.imp
      (.all (a := .property) (.iff (.box (.app (.var .z) (.var (.s (.s .z)))))
        (.box (.all (a := .indiv) (.imp (.app (.var (.s (.s .z))) (.var .z))
          (.app (.var (.s .z)) (.var .z)))))))
      (.box (.neg (.all (a := .indiv) (.neg (.and (.app .exi (.var .z))
        (.app (.var (.s .z)) (.var .z)))))))))) HEnv.nil nil_mem
  refine cast (congrArg (D .property) ?_) h
  funext x w
  simp [HTm.eval, HEnv.cons, HNEStar, HEssStar, iff_def, hC.indiv]

/-- Being `G*` is necessary. -/
theorem henkinAnderson_forward (h : HenkinAnderson R E P D) {x : ι} {w v : W}
    (hwv : R w v) (hx : HGStar R P D x w) : HGStar R P D x v := by
  intro φ hφ
  constructor
  · intro hPv u hvu
    exact (hx φ hφ).mp (h.A4 v φ hφ hPv w (h.R_symm w v hwv)) u (h.R_trans w v u hwv hvu)
  · intro hbox
    exact h.A4 w φ hφ ((hx φ hφ).mpr fun u hwu =>
      hbox u (h.R_trans v w u (h.R_symm w v hwv) hwu)) v hwv

/-- At every world, a `G*`-individual exists. -/
theorem henkinAnderson_T3 (hC : Comprehensive R E P D) (h : HenkinAnderson R E P D)
    (w : W) : ∃ x, E x w ∧ HGStar R P D x w := by
  obtain ⟨v, hwv, x, hx⟩ : ∃ v, R w v ∧ ∃ x, HGStar R P D x v := by
    by_contra hn
    exact h.A1 w _ hC.gStar (h.A3 w) (h.A2 w _ _ hC.gStar (hC.neg hC.gStar) (h.A3 w)
      fun v hv y hG _ => hn ⟨v, hv, y, hG⟩)
  have hNE : HNEStar R E D x v := (hx _ hC.neStar).mp (h.A5 v) v (h.R_refl v)
  refine hNE _ hC.gStar (fun ψ hψ => ⟨fun hbox u hu y hy => ?_, fun hall u hu => ?_⟩) w
    (h.R_symm w v hwv)
  · exact (hy ψ hψ).mp (h.A4 v ψ hψ ((hx ψ hψ).mpr hbox) u hu) u (h.R_refl u)
  · exact hall u hu x (henkinAnderson_forward h hu hx)

/-- **Anderson's system in Henkin semantics**: the frames are those of tier 2. -/
theorem henkinAnderson_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinAnderson R E P D) ↔ FrameClass R E .two := by
  constructor
  · rintro ⟨P, D, hC, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨x, _, hx⟩ := henkinAnderson_T3 hC h w
    refine ⟨w, h.R_refl w, x, fun u hu => ?_⟩
    obtain ⟨y, hy, hyG⟩ := henkinAnderson_T3 hC h u
    have hyx : y = x := by
      have hP : P (fun z _ => z = x) u :=
        (henkinAnderson_forward h hu hx _ (hC.eqTo x)).mpr fun _ _ => rfl
      exact (hyG _ (hC.eqTo x)).mp hP u (h.R_refl u)
    exact hyx ▸ hy
  · intro hF
    obtain ⟨P, h⟩ := (systemFrame_iff_class R E .anderson).mpr hF
    have hG : HGStar R P (fun _ _ => True) = AndersonGStar R P := by
      funext x w
      exact propext ⟨fun k φ => k φ trivial, fun k φ _ => k φ⟩
    have hNE : HNEStar R E (fun _ _ => True) = AndersonNEStar R E := by
      funext x w
      exact propext ⟨fun k φ hφ => k φ trivial fun ψ _ => hφ ψ,
        fun k φ _ hφ => k φ fun ψ => hφ ψ trivial⟩
    exact ⟨P, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      h.R_refl, h.R_symm, h.R_trans, fun w φ _ => h.A1 w φ, fun w φ ψ _ _ => h.A2 w φ ψ,
      fun w => hG.symm ▸ h.A3 w, fun w φ _ => h.A4 w φ, fun w => hNE.symm ▸ h.A5 w⟩

/-- The type of a relation between properties. -/
abbrev HTy.containment : HTy := .arr .property (.arr .property .prop)

/-- Maydole's reconstruction of Descartes, with the quantifiers over the domains. -/
structure HenkinDescartesMaydole (R : W → W → Prop) (E : ι → W → Prop)
    (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop)
    (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  D1 : ∀ w X Y, D .property X → D .property Y → C Y X w →
    ∀ v, R w v → ∀ z, X z v → Y z v
  D2 : ∀ w, C (NecIfAtAll R E) SP w
  D3 : ∀ w, ∃ v, R w v ∧ ∃ x, SP x v ∧ E x v
  D4 : ∀ w v, R w v → ∀ x, SP x v → ∀ u, R v u → SP x u

/-- Maydole's `N` is in the domain of properties. -/
theorem Comprehensive.necIfAtAll (hC : Comprehensive R E P D) :
    D .property (NecIfAtAll R E) :=
  hC.term (a := .property) (.lam (.imp (.app .exi (.var .z)) (.box (.app .exi (.var .z)))))
    HEnv.nil nil_mem

/-- **Maydole's Descartes in Henkin semantics**: the frames are those of tier 2. This
    system has no predicate of properties. We therefore interpret the constant for
    positivity by the predicate that holds of everything, which is definable. -/
theorem henkinDescartesMaydole_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (SP : ι → W → Prop) (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop)
      (D : Domains W ι), Comprehensive R E (fun _ _ => True) D ∧ D .property SP ∧
        D .containment C ∧ HenkinDescartesMaydole R E SP C D) ↔ FrameClass R E .two := by
  constructor
  · rintro ⟨SP, C, D, hC, hSP, _, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨v, hv, x, hx, hE⟩ := h.D3 w
    exact ⟨v, hv, x, h.D1 v SP _ hSP hC.necIfAtAll (h.D2 v) v (h.R_refl v) x hx hE⟩
  · intro hF
    obtain ⟨SP, C, h⟩ := (comparedFrame_iff_class R E .descartesMaydole).mpr hF
    exact ⟨SP, C, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩, trivial,
      trivial, h.R_refl, h.R_symm, h.R_trans, fun w X Y _ _ => h.D1 w X Y, h.D2, h.D3, h.D4⟩

end TierTwo

/-! ## 4. Maydole's own argument (tier 3) -/

section Maydole

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- The type of a relation between individuals. -/
abbrev HTy.relation : HTy := .arr .indiv (.arr .indiv .prop)

/-- Maydole's argument, with the quantifiers over the domains. The Barcan formula is
    assumed for the properties in the domain only. -/
structure HenkinMaydole (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
    (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  barcan : ∀ w φ, D .property φ → (∃ v, R w v ∧ ∃ x, E x v ∧ φ x v) →
    ∃ x, E x w ∧ ∃ v, R w v ∧ φ x v
  M1 : ∀ w φ, D .property φ → Perf φ w → ¬ Perf (fun x v => ¬ φ x v) w
  M2 : ∀ w φ ψ, D .property φ → D .property ψ → Perf φ w →
    MaydoleEntails R E φ ψ w → Perf ψ w
  M3 : ∀ w, Perf (MaydoleSupreme R E G) w
  Gr_irrefl : ∀ w x, ¬ G x x w
  Gr_trans : ∀ w x y z, G x y w → G y z w → G x z w

/-- Being supreme is in the domain of properties. -/
theorem Comprehensive.supreme (hC : Comprehensive R E Perf D) (hG : D .relation G) :
    D .property (MaydoleSupreme R E G) := by
  have h := hC.term (Γ := [.relation]) (a := .property)
    (.lam (.and
      (.box (.all (a := .indiv) (.imp (.app .exi (.var .z))
        (.neg (.app (.app (.var (.s (.s .z))) (.var .z)) (.var (.s .z)))))))
      (.box (.all (a := .indiv) (.imp (.app .exi (.var .z))
        (.imp (.neg (.eq (.var .z) (.var (.s .z))))
          (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))))))
    (env₁ G) (env₁_mem hG)
  refine cast (congrArg (D .property) ?_) h
  funext x w
  simp [HTm.eval, HEnv.cons, MaydoleSupreme, hC.indiv]

/-- **Maydole's argument in Henkin semantics**: the frames are those of tier 3. -/
theorem henkinMaydole_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (G : ι → ι → W → Prop) (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ D .relation G ∧ HenkinMaydole R E G Perf D) ↔
      FrameClass R E .three := by
  constructor
  · rintro ⟨G, Perf, D, hC, hG, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w v x hwv hx => ?_, fun w => ?_⟩
    · obtain ⟨y, hy, _, _, hyx⟩ :=
        h.barcan v _ (hC.eqTo x) ⟨w, h.R_symm w v hwv, x, hx, rfl⟩
      have hyx' : y = x := hyx
      exact hyx' ▸ hy
    · have hS := hC.supreme hG
      have hpos : ∃ v, R w v ∧ ∃ x, E x v ∧ MaydoleSupreme R E G x v := by
        by_contra hn
        exact h.M1 w _ hS (h.M3 w) (h.M2 w _ _ hS (hC.neg hS) (h.M3 w)
          fun v hv x hx hs _ => hn ⟨v, hv, x, hx, hs⟩)
      obtain ⟨x, hx, _⟩ := h.barcan w _ hS hpos
      exact ⟨x, hx⟩
  · intro hF
    obtain ⟨G, Perf, h⟩ := (tierThree_iff R E).mpr hF
    exact ⟨G, Perf, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩, trivial,
      h.R_refl, h.R_symm, h.R_trans, fun w φ _ => h.barcan w φ, fun w φ _ => h.M1 w φ,
      fun w φ ψ _ _ => h.M2 w φ ψ, h.M3, h.Gr_irrefl, h.Gr_trans⟩

end Maydole

/-! ## 5. Fitting's system (tier 2)

Fitting's primitive applies to extensional properties, that is, to sets of individuals.
His language therefore has a type of sets, and an operator that turns a property into
its extension at the world of evaluation. -/

namespace Extensional

/-- The types of Fitting's language. -/
inductive FTy : Type
  | indiv : FTy
  | prop : FTy
  | arr : FTy → FTy → FTy
  | set : FTy → FTy

/-- The objects of a type. The extension of a property at a world is a set. -/
@[reducible] def FInterp (W ι : Type) : FTy → Type
  | .indiv => ι
  | .prop => W → Prop
  | .arr a b => FInterp W ι a → FInterp W ι b
  | .set a => FInterp W ι a → Prop

/-- Variables, as positions in a context. -/
inductive FVar : List FTy → FTy → Type
  | z {Γ a} : FVar (a :: Γ) a
  | s {Γ a b} : FVar Γ a → FVar (b :: Γ) a

/-- The terms of Fitting's language. In `down f t`, the intensional object `f` is
    applied to the extension that the property `t` has at the world of evaluation. -/
inductive FTm : List FTy → FTy → Type
  | var {Γ a} : FVar Γ a → FTm Γ a
  | app {Γ a b} : FTm Γ (.arr a b) → FTm Γ a → FTm Γ b
  | lam {Γ a b} : FTm (a :: Γ) b → FTm Γ (.arr a b)
  | exi {Γ} : FTm Γ (.arr .indiv .prop)
  | pos {Γ} : FTm Γ (.arr (.set .indiv) .prop)
  | eq {Γ} : FTm Γ .indiv → FTm Γ .indiv → FTm Γ .prop
  | mem {Γ a} : FTm Γ a → FTm Γ (.set a) → FTm Γ .prop
  | down {Γ a} : FTm Γ (.arr (.set a) .prop) → FTm Γ (.arr a .prop) → FTm Γ .prop
  | neg {Γ} : FTm Γ .prop → FTm Γ .prop
  | imp {Γ} : FTm Γ .prop → FTm Γ .prop → FTm Γ .prop
  | box {Γ} : FTm Γ .prop → FTm Γ .prop
  | all {Γ a} : FTm (a :: Γ) .prop → FTm Γ .prop

/-- An assignment of values to the variables of a context. -/
def FEnv (W ι : Type) (Γ : List FTy) : Type := ∀ a, FVar Γ a → FInterp W ι a

/-- Extend an assignment with a value for one more variable. -/
def FEnv.cons {W ι : Type} {Γ : List FTy} {a : FTy} (x : FInterp W ι a)
    (e : FEnv W ι Γ) : FEnv W ι (a :: Γ)
  | _, .z => x
  | _, .s v => e _ v

/-- The assignment for the empty context. -/
def FEnv.nil {W ι : Type} : FEnv W ι [] := fun _ v => nomatch v

section Semantics

variable {W ι : Type}

/-- Domains: for every type, the objects over which its quantifiers range. -/
abbrev FDomains (W ι : Type) : Type := ∀ a : FTy, FInterp W ι a → Prop

/-- The value of a term. The quantifiers of a type range over its domain. -/
def FTm.eval (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → Prop) → W → Prop)
    (D : FDomains W ι) : {Γ : List FTy} → {a : FTy} → FTm Γ a → FEnv W ι Γ → FInterp W ι a
  | _, _, .var v, e => e _ v
  | _, _, .app f t, e => (f.eval R E P D e) (t.eval R E P D e)
  | _, _, .lam t, e => fun x => t.eval R E P D (e.cons x)
  | _, _, .exi, _ => E
  | _, _, .pos, _ => P
  | _, _, .eq s t, e => fun _ => s.eval R E P D e = t.eval R E P D e
  | _, _, .mem s t, e => fun _ => (t.eval R E P D e) (s.eval R E P D e)
  | _, _, .down f t, e => fun w => (f.eval R E P D e) (fun x => t.eval R E P D e x w) w
  | _, _, .neg t, e => fun w => ¬ t.eval R E P D e w
  | _, _, .imp s t, e => fun w => s.eval R E P D e w → t.eval R E P D e w
  | _, _, .box t, e => fun w => ∀ v, R w v → t.eval R E P D e v
  | _, _, .all t, e => fun w => ∀ x, D _ x → t.eval R E P D (e.cons x) w

/-- **Comprehension** for Fitting's language. The domains contain every individual, the
    value of every term whose parameters are in the domains, and the extension at every
    world of every property in the domains. -/
structure FComprehensive (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → Prop) → W → Prop) (D : FDomains W ι) : Prop where
  indiv : ∀ x : ι, D .indiv x
  term : ∀ {Γ : List FTy} {a : FTy} (t : FTm Γ a) (e : FEnv W ι Γ),
    (∀ b v, D b (e b v)) → D a (t.eval R E P D e)
  ext : ∀ {a : FTy} (f : FInterp W ι (.arr a .prop)), D (.arr a .prop) f →
    ∀ w, D (.set a) (fun x => f x w)

/-- Being God-like, with the quantifier over the domain of sets. -/
def HGodlikeF (P : (ι → Prop) → W → Prop) (D : FDomains W ι) : ι → W → Prop :=
  fun x w => ∀ Y : ι → Prop, D (.set .indiv) Y → P Y w → Y x

/-- Being an essence, with the quantifier over the domain of sets. -/
def HEssenceF (R : W → W → Prop) (E : ι → W → Prop) (D : FDomains W ι) (Y : ι → Prop)
    (x : ι) : W → Prop :=
  fun w => Y x ∧ ∀ Z : ι → Prop, D (.set .indiv) Z → Z x →
    ∀ v, R w v → ∀ y, E y v → Y y → Z y

/-- Necessary existence, with the quantifier over the domain of sets. -/
def HNecExistenceF (R : W → W → Prop) (E : ι → W → Prop) (D : FDomains W ι) :
    ι → W → Prop :=
  fun x w => ∀ Y : ι → Prop, D (.set .indiv) Y → HEssenceF R E D Y x w →
    ∀ v, R w v → ∃ y, E y v ∧ Y y

/-- Fitting's system, with the higher-order quantifiers over the domains. -/
structure HenkinFitting (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → Prop) → W → Prop) (D : FDomains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  A1 : ∀ w (Y : ι → Prop), D (.set .indiv) Y → (¬ P Y w ↔ P (fun x => ¬ Y x) w)
  A2 : ∀ w (X Y : ι → Prop), D (.set .indiv) X → D (.set .indiv) Y → P X w →
    (∀ v, R w v → ∀ x, E x v → X x → Y x) → P Y w
  A3 : ∀ w (Z : (ι → Prop) → Prop), D (.set (.set .indiv)) Z →
    (∀ X, D (.set .indiv) X → Z X → P X w) →
    ∀ X : ι → Prop, D (.set .indiv) X →
      (∀ x, X x ↔ ∀ Y, D (.set .indiv) Y → Z Y → Y x) → P X w
  A4 : ∀ w (Y : ι → Prop), D (.set .indiv) Y → P Y w → ∀ v, R w v → P Y v
  A5 : ∀ w, P (fun x => HNecExistenceF R E D x w) w

variable {R : W → W → Prop} {E : ι → W → Prop} {P : (ι → Prop) → W → Prop}
  {D : FDomains W ι}

theorem fnil_mem : ∀ b v, D b ((FEnv.nil : FEnv W ι []) b v) := fun _ v => nomatch v

theorem fcons_mem {Γ : List FTy} {a : FTy} {x : FInterp W ι a} {e : FEnv W ι Γ}
    (hx : D a x) (he : ∀ b v, D b (e b v)) : ∀ b v, D b (e.cons x b v)
  | _, .z => hx
  | _, .s v => he _ v

/-- The domain of sets is closed under complement. The world `w` only serves to take an
    extension. -/
theorem FComprehensive.compl (hC : FComprehensive R E P D) (w : W) {Y : ι → Prop}
    (hY : D (.set .indiv) Y) : D (.set .indiv) (fun x => ¬ Y x) :=
  hC.ext (a := .indiv) _ (hC.term (Γ := [.set .indiv]) (a := .arr .indiv .prop)
    (.lam (.neg (.mem (.var .z) (.var (.s .z))))) (FEnv.nil.cons Y)
    (fcons_mem hY fnil_mem)) w

/-- The set with a given individual as its only element is in the domain. -/
theorem FComprehensive.singleton (hC : FComprehensive R E P D) (w : W) (a : ι) :
    D (.set .indiv) (fun x => x = a) :=
  hC.ext (a := .indiv) _ (hC.term (Γ := [.indiv]) (a := .arr .indiv .prop)
    (.lam (.eq (.var .z) (.var (.s .z)))) (FEnv.nil.cons a)
    (fcons_mem (hC.indiv a) fnil_mem)) w

/-- The set of the positive sets at a world is in the domain. -/
theorem FComprehensive.positive (hC : FComprehensive R E P D) (w : W) :
    D (.set (.set .indiv)) (fun Y => P Y w) :=
  hC.ext (a := .set .indiv) P (hC.term .pos FEnv.nil fnil_mem) w

/-- The extension of God-likeness is in the domain. -/
theorem FComprehensive.godlike (hC : FComprehensive R E P D) (w : W) :
    D (.set .indiv) (fun x => HGodlikeF P D x w) :=
  hC.ext (a := .indiv) (HGodlikeF P D) (hC.term (a := .arr .indiv .prop)
    (.lam (.all (a := .set .indiv) (.imp (.app .pos (.var .z))
      (.mem (.var (.s .z)) (.var .z))))) FEnv.nil fnil_mem) w

/-- The extension of necessary existence is in the domain. -/
theorem FComprehensive.necExistence (hC : FComprehensive R E P D) (w : W) :
    D (.set .indiv) (fun x => HNecExistenceF R E D x w) := by
  refine hC.ext (a := .indiv) (HNecExistenceF R E D) ?_ w
  have h := hC.term (a := .arr .indiv .prop)
    (.lam (.all (a := .set .indiv) (.imp (.mem (.var (.s .z)) (.var .z)) (.imp
      (.all (a := .set .indiv) (.imp (.mem (.var (.s (.s .z))) (.var .z))
        (.box (.all (a := .indiv) (.imp (.app .exi (.var .z))
          (.imp (.mem (.var .z) (.var (.s (.s .z)))) (.mem (.var .z) (.var (.s .z)))))))))
      (.box (.neg (.all (a := .indiv) (.imp (.app .exi (.var .z))
        (.neg (.mem (.var .z) (.var (.s .z))))))))))))
    FEnv.nil fnil_mem
  refine cast (congrArg (D (.arr .indiv .prop)) ?_) h
  funext x v
  simp [FTm.eval, FEnv.cons, HNecExistenceF, HEssenceF, hC.indiv]

/-- Every set in the domain that has a God-like individual as an element is positive. -/
theorem henkinFitting_pos (hC : FComprehensive R E P D) (h : HenkinFitting R E P D)
    {x : ι} {w : W} (hG : HGodlikeF P D x w) {Z : ι → Prop} (hZ : D (.set .indiv) Z)
    (hx : Z x) : P Z w := by
  by_contra hn
  exact hG _ (hC.compl w hZ) ((h.A1 w Z hZ).mp hn) hx

/-- At every world, a God-like individual exists. -/
theorem henkinFitting_T3 (hC : FComprehensive R E P D) (h : HenkinFitting R E P D)
    (w : W) : ∃ x, E x w ∧ HGodlikeF P D x w := by
  have hD := hC.godlike w
  have hPG : P (fun x => HGodlikeF P D x w) w :=
    h.A3 w _ (hC.positive w) (fun _ _ hX => hX) _ hD fun _ => Iff.rfl
  obtain ⟨v, _, x, _, hG⟩ :
      ∃ v, R w v ∧ ∃ x, E x v ∧ HGodlikeF P D x w := by
    by_contra hn
    exact (h.A1 w _ hD).mpr (h.A2 w _ _ hD (hC.compl w hD) hPG
      fun v hv x hx hxG _ => hn ⟨v, hv, x, hx, hxG⟩) hPG
  exact hG _ (hC.necExistence w) (h.A5 w) _ hD
    ⟨hG, fun Z hZ hZx _ _ _ _ hy => hy Z hZ (henkinFitting_pos hC h hG hZ hZx)⟩ w (h.R_refl w)

/-- **Fitting's system in Henkin semantics**: the frames are those of tier 2. -/
theorem henkinFitting_iff_class (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (P : (ι → Prop) → W → Prop) (D : FDomains W ι),
      FComprehensive R E P D ∧ HenkinFitting R E P D) ↔ FrameClass R E .two := by
  constructor
  · rintro ⟨P, D, hC, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
    obtain ⟨x, _, hG⟩ := henkinFitting_T3 hC h w
    refine ⟨w, h.R_refl w, x, fun u hu => ?_⟩
    obtain ⟨y, hy, hyG⟩ := henkinFitting_T3 hC h u
    have hs := hC.singleton w x
    have hP : P (fun z => z = x) u :=
      h.A4 w _ hs (henkinFitting_pos hC h hG hs rfl) u hu
    have hyx : y = x := hyG _ hs hP
    exact hyx ▸ hy
  · intro hF
    obtain ⟨P, h⟩ := (comparedFrame_iff_class R E .fitting).mpr hF
    have hNE : HNecExistenceF R E (fun _ _ => True) = FittingExtNecExistence R E := by
      funext x w
      exact propext
        ⟨fun k Y hY => k Y trivial ⟨hY.1, fun Z _ hZ => hY.2 Z hZ⟩,
          fun k Y _ hY => k Y ⟨hY.1, fun Z hZ => hY.2 Z trivial hZ⟩⟩
    refine ⟨P, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩, h.R_refl, h.R_symm, h.R_trans, fun w Y _ => h.A1 w Y,
      fun w X Y _ _ => h.A2 w X Y, fun w Z _ hZ X _ hX => ?_, fun w Y _ => h.A4 w Y,
      fun w => hNE.symm ▸ h.A5 w⟩
    exact h.A3 w Z (fun X hX' => hZ X trivial hX') X
      fun x => (hX x).trans ⟨fun k Y hY => k Y trivial hY, fun k Y _ hY => k Y hY⟩

end Semantics

end Extensional

/-! ## 6. The ordering in Henkin semantics -/

/-- The frames that support a system in Henkin semantics. The systems of Plantinga,
    Anselm, Malcolm and Hartshorne have no higher-order quantifiers, so for them
    nothing has to be changed. -/
def HenkinFrame {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ComparedSystem → Prop
  | .base .scott => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinScott R E P D
  | .base .leibnizExt => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinLeibnizExt R E P D
  | .base .descartes => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinDescartes R E P D
  | .base .maydole => ∃ (G : ι → ι → W → Prop) (P : (ι → W → Prop) → W → Prop)
      (D : Domains W ι), Comprehensive R E P D ∧ D .relation G ∧ HenkinMaydole R E G P D
  | .base .anderson => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinAnderson R E P D
  | .base .spinoza => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinSpinoza R E P D
  | .base .leibnizCore => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinLeibniz R E P D
  | .base .plantinga => SystemFrame R E .plantinga
  | .base .anselm => SystemFrame R E .anselm
  | .base .malcolm => SystemFrame R E .malcolm
  | .base .hartshorne => SystemFrame R E .hartshorne
  | .fitting => ∃ (P : (ι → Prop) → W → Prop) (D : Extensional.FDomains W ι),
      Extensional.FComprehensive R E P D ∧ Extensional.HenkinFitting R E P D
  | .descartesMaydole => ∃ (SP : ι → W → Prop)
      (C : (ι → W → Prop) → (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E (fun _ _ => True) D ∧ D .property SP ∧ D .containment C ∧
        HenkinDescartesMaydole R E SP C D
  | .leibniz1676 => ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinLeibniz1676 R E P D

/-- The tier of a system in Henkin semantics: tier 4 disappears. The value for
    Descartes's system with `D3` has no meaning. -/
def henkinTier (s : ComparedSystem) : Tier :=
  match s.tier with
  | .four => .three
  | t => t

/-- **The frames of the systems in Henkin semantics.** For every system other than
    Descartes's system with `D3`, these are the frames of its tier, where the systems of
    tier 4 have moved to tier 3. -/
theorem henkinFrame_iff_class {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (s : ComparedSystem) (hs : s ≠ .base .descartes) :
    HenkinFrame R E s ↔ FrameClass R E (henkinTier s) := by
  match s, hs with
  | .base .scott, _ => exact henkinScott_iff_tier_three R E
  | .base .leibnizExt, _ => exact henkinLeibnizExt_iff_class R E
  | .base .descartes, h => exact absurd rfl h
  | .base .maydole, _ => exact henkinMaydole_iff_class R E
  | .base .anderson, _ => exact henkinAnderson_iff_class R E
  | .base .spinoza, _ => exact henkinSpinoza_iff_class R E
  | .base .leibnizCore, _ => exact henkinLeibniz_iff_class R E
  | .base .plantinga, _ => exact systemFrame_iff_class R E .plantinga
  | .base .anselm, _ => exact systemFrame_iff_class R E .anselm
  | .base .malcolm, _ => exact systemFrame_iff_class R E .malcolm
  | .base .hartshorne, _ => exact systemFrame_iff_class R E .hartshorne
  | .fitting, _ => exact Extensional.henkinFitting_iff_class R E
  | .descartesMaydole, _ => exact henkinDescartesMaydole_iff_class R E
  | .leibniz1676, _ => exact henkinLeibniz1676_iff_class R E

/-- **The classification in Henkin semantics.** For the thirteen systems other than
    Descartes's system with `D3`, one system frame-entails another exactly when the
    second's tier is at most the first's. -/
theorem henkin_classification (s t : ComparedSystem) (hs : s ≠ .base .descartes)
    (ht : t ≠ .base .descartes) :
    (∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      HenkinFrame R E s → HenkinFrame R E t) ↔ (henkinTier t).rank ≤ (henkinTier s).rank := by
  constructor
  · intro h
    by_contra hle
    obtain ⟨W, ι, R, E, ha, hb⟩ :=
      tier_separation (henkinTier s) (henkinTier t) (Nat.lt_of_not_le hle)
    exact hb ((tierFrame_iff_class R E _).mpr ((henkinFrame_iff_class R E t ht).mp
      (h W ι R E ((henkinFrame_iff_class R E s hs).mpr ((tierFrame_iff_class R E _).mp ha)))))
  · intro hle W ι R E h
    exact (henkinFrame_iff_class R E t ht).mpr ((tierFrame_iff_class R E _).mp
      (tierFrame_down _ _ hle ((tierFrame_iff_class R E _).mpr
        ((henkinFrame_iff_class R E s hs).mp h))))

/-! ## 7. The place of Descartes's system with `D3` -/

/-- Every frame of tier 3 supports Descartes's system with `D3`. -/
theorem henkinDescartes_of_tier_three {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hF : FrameClass R E .three) : HenkinFrame R E (.base .descartes) := by
  obtain ⟨P, D, hC, h⟩ := henkinScott_of_tier_three hF
  exact ⟨P, D, hC, h.R_refl, h.R_symm, h.R_trans, h.A3, h.A5,
    fun w => henkinScott_T1 hC h hC.godlike (h.A3 w)⟩

/-- Every frame that supports Descartes's system with `D3` is a frame of tier 0. -/
theorem henkinDescartes_tier_zero {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (h : HenkinFrame R E (.base .descartes)) : FrameClass R E .zero := by
  obtain ⟨P, D, _, h⟩ := h
  refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
  obtain ⟨v, hv, x, hx, _⟩ := h.D3 w
  exact ⟨v, hv, x, hx⟩

/-- The existence predicate of the *contingent* model: two individuals, the first of
    which exists at both worlds, and the second only at the first world. -/
def contingentE : Bool → Bool → Prop := fun x w => x = true ∨ w = true

/-- **The frame of the contingent model does not support Descartes's system with `D3`,
    not even in Henkin semantics.** That the second individual exists is a proposition
    that is true at one of the two worlds only. So at each world, an individual `x` has
    the essence of being `x` while this proposition has the truth value that it has
    there. This essence is not exemplified at the other world. -/
theorem contingent_not_henkinDescartes :
    ¬ HenkinFrame (fun _ _ : Bool => True) contingentE (.base .descartes) := by
  rintro ⟨P, D, hC, h⟩
  obtain ⟨v, _, x, _, hG⟩ := h.D3 true
  obtain ⟨φ, hφ, hφv⟩ : ∃ φ : Bool → Bool → Prop, D .property φ ∧
      ∀ y u, φ y u ↔ y = x ∧ u = v := by
    have hE : D .property (fun _ u => contingentE false u) := hC.const (hC.exists_indiv false)
    cases v
    · exact ⟨_, hC.and (hC.eqTo x) (hC.neg hE), fun y u => by simp [contingentE]⟩
    · exact ⟨_, hC.and (hC.eqTo x) hE, fun y u => by simp [contingentE]⟩
  have hess : HEssence (fun _ _ : Bool => True) contingentE D φ x v := by
    refine ⟨(hφv x v).mpr ⟨rfl, rfl⟩, fun ψ _ hψ u _ y _ hy => ?_⟩
    obtain ⟨rfl, rfl⟩ := (hφv y u).mp hy
    exact hψ
  obtain ⟨y, _, hy⟩ := hG _ hC.necExistence (h.D2 v) φ hφ hess (!v) trivial
  exact Bool.not_ne_self v ((hφv y (!v)).mp hy).2

/-- A frame of tier 2 need not support Descartes's system with `D3`. Together with
    `henkin_descartes_not_tier_one`, this shows that the system is incomparable with the
    systems of tiers 1 and 2. -/
theorem henkin_tier_two_not_descartes :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      FrameClass R E .two ∧ ¬ HenkinFrame R E (.base .descartes) :=
  ⟨Bool, Bool, fun _ _ => True, contingentE,
    ⟨⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
      fun w => ⟨w, trivial, true, fun _ _ => Or.inl rfl⟩⟩, contingent_not_henkinDescartes⟩

/-! ## Scott's axioms and the conclusion `T3` -/

/-- On S5 frames, Scott's axioms are equivalent to `A1`, `A4` and the conclusion `T3`, also
    in Henkin semantics. So given the other axioms, `A2`, `A3` and `A5` are each equivalent
    to `T3`. For the standard case, see `scott_iff_A1_A4_T3`. -/
theorem henkinScott_iff_A1_A4_T3 {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} {D : Domains W ι} (hC : Comprehensive R E P D)
    (hR : S5Frame R) :
    HenkinScott R E P D ↔
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      ∀ w, ∃ x, E x w ∧ HGodlike P D x w := by
  refine ⟨fun h => ⟨h.A1, h.A4, henkinScott_T3 hC h⟩, fun ⟨A1, A4, hT3⟩ => ?_⟩
  have pos : ∀ {w g φ}, HGodlike P D g w → D .property φ → φ g w → P φ w := by
    intro w g φ hg hD hφ
    by_contra hn
    exact hg _ (hC.neg hD) ((A1 w φ hD).mp hn) hφ
  refine ⟨hR.1, hR.2.1, hR.2.2, A1, fun w φ ψ hφ hψ hP hent => ?_, fun w => ?_, A4,
    fun w => ?_⟩
  · obtain ⟨g, hE, hg⟩ := hT3 w
    exact pos hg hψ (hent w (hR.1 w) g hE (hg φ hφ hP))
  · obtain ⟨g, -, hg⟩ := hT3 w
    exact pos hg hC.godlike hg
  · obtain ⟨g, -, hg⟩ := hT3 w
    refine pos hg hC.necExistence fun φ hφ hess v hv => ?_
    obtain ⟨y, hy, hyG⟩ := hT3 v
    exact ⟨y, hy, hyG φ hφ (A4 w φ hφ (pos hg hφ hess.1) v hv)⟩

/-! ## The other axioms are independent in Henkin semantics too

If the domains contain everything, a standard model is a Henkin model. So the standard
countermodels for `A1`, `A2`, `A3` and `A5` are also countermodels in Henkin semantics. -/

/-- The domains that contain everything satisfy comprehension. -/
theorem full_comprehensive {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) : Comprehensive R E P (fun _ _ => True) :=
  ⟨fun _ => trivial, fun _ _ _ => trivial⟩

/-- With full domains, necessary existence is Scott's necessary existence. -/
theorem hNecExistence_full {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    HNecExistence R E (fun _ _ => True) = NecExistence R E := by
  funext x w
  exact propext ⟨fun h φ hφ => h φ trivial ⟨hφ.1, fun ψ _ hψ => hφ.2 ψ hψ⟩,
    fun h φ _ hφ => h φ ⟨hφ.1, fun ψ hψ => hφ.2 ψ trivial hψ⟩⟩

/-- In Henkin semantics, `A1` does not follow from the other axioms, not even together
    with `T3`. -/
theorem henkin_A1_not_from_T3 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      (∀ w v, R w v → ∃ x, E x v ∧ HGodlike P D x v) ∧
      ¬ ∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w) := by
  obtain ⟨W, ι, R, E, P, -, r, s, t, A2, A3, A4, A5, hT3, w, φ, hn⟩ := A1_not_from_T3
  refine ⟨W, ι, R, E, P, fun _ _ => True, ⟨r, s, t⟩, full_comprehensive R E P,
    fun w φ ψ _ _ => A2 w φ ψ, ?_, fun w φ _ => A4 w φ, ?_, ?_, fun h => hn (h w φ trivial)⟩
  · rw [hGodlike_full]; exact A3
  · rw [hNecExistence_full]; exact A5
  · rw [hGodlike_full]; exact hT3

/-- `A2` is independent in Henkin semantics. -/
theorem henkin_A2_independent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      ¬ ∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w := by
  obtain ⟨W, ι, R, E, P, -, -, r, s, t, A1, A3, A4, A5, w, φ, ψ, hφ, he, hn⟩ :=
    A2_independent
  refine ⟨W, ι, R, E, P, fun _ _ => True, ⟨r, s, t⟩, full_comprehensive R E P,
    fun w φ _ => A1 w φ, ?_, fun w φ _ => A4 w φ, ?_,
    fun h => hn (h w φ ψ trivial trivial hφ he)⟩
  · rw [hGodlike_full]; exact A3
  · rw [hNecExistence_full]; exact A5

/-- `A3` is independent in Henkin semantics. -/
theorem henkin_A3_independent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      ¬ ∀ w, P (HGodlike P D) w := by
  obtain ⟨W, ι, R, E, P, r, s, t, A1, A2, A4, A5, w, hn⟩ := A3_independent
  refine ⟨W, ι, R, E, P, fun _ _ => True, ⟨r, s, t⟩, full_comprehensive R E P,
    fun w φ _ => A1 w φ, fun w φ ψ _ _ => A2 w φ ψ, fun w φ _ => A4 w φ, ?_, ?_⟩
  · rw [hNecExistence_full]; exact A5
  · rw [hGodlike_full]; exact fun h => hn (h w)

/-- `A5` is independent in Henkin semantics. -/
theorem henkin_A5_independent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      ¬ ∀ w, P (HNecExistence R E D) w := by
  obtain ⟨W, ι, R, E, P, -, -, r, s, t, A1, A2, A3, A4, w, hn⟩ := A5_independent
  refine ⟨W, ι, R, E, P, fun _ _ => True, ⟨r, s, t⟩, full_comprehensive R E P,
    fun w φ _ => A1 w φ, fun w φ ψ _ _ => A2 w φ ψ, ?_, fun w φ _ => A4 w φ, ?_⟩
  · rw [hGodlike_full]; exact A3
  · rw [hNecExistence_full]; exact fun h => hn (h w)

/-! ## World-naming propositions

A Henkin model may contain, for every world, the proposition that is true at this world
only. Then `A4` is redundant, as in standard semantics. So the independence of `A4` in
`henkin_A4_independent` depends on the absence of such propositions. -/

section WorldNaming

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- If the proposition that names `u` is admitted, an individual that has necessary
    existence at `u` is at a world that has access to no other world. -/
theorem hNecExistence_isolates (hC : Comprehensive R E P D) {u : W}
    (hu : D .prop fun s => s = u) {x : ι} (hx : HNecExistence R E D x u) :
    ∀ t, R u t → t = u := by
  -- the essence says of `y` that it has every property that `x` has at `u`
  have hD : D .property (fun y t => ∀ ψ, D .property ψ → (t = u → ψ x t) →
      (∀ s, R t s → s = u → ψ x s) → ψ y t) := by
    have h := hC.term (Γ := [.prop, .indiv]) (a := .property)
      (.lam (.all (a := .property) (.imp
        (.imp (.var (.s (.s .z))) (.app (.var .z) (.var (.s (.s (.s .z))))))
        (.imp (.box (.imp (.var (.s (.s .z))) (.app (.var .z) (.var (.s (.s (.s .z)))))))
          (.app (.var .z) (.var (.s .z)))))))
      ((env₁ (a := .indiv) x).cons (a := .prop) fun s => s = u)
      (cons_mem hu (env₁_mem (hC.indiv x)))
    exact h
  have key : ∀ {ψ : ι → W → Prop}, D .property ψ → ψ x u → ∀ {y t},
      (∀ ψ, D .property ψ → (t = u → ψ x t) → (∀ s, R t s → s = u → ψ x s) → ψ y t) →
      ψ y t := fun hψ h _ _ hy => hy _ hψ (fun ht => ht ▸ h) (fun _ _ hs => hs ▸ h)
  intro t hut
  obtain ⟨y, -, hy⟩ := hx _ hD
    ⟨fun _ _ h _ => h rfl, fun ψ hψ h _ _ _ _ hy => key hψ h hy⟩ t hut
  exact key (hC.const hu) rfl hy

/-- **Redundancy of `A4` in Henkin models with world-naming propositions.** If the domains
    contain, for every world, the proposition that is true at this world only, then on
    symmetric frames `A2` and `A5` entail `A4`. With one half of `A1`, they entail that no
    world has access to another world. For standard semantics, see `A4_from_A2_A5` and
    `R_trivial_from_A1_half`. -/
theorem henkin_A4_of_worldNaming (hC : Comprehensive R E P D)
    (hN : ∀ u : W, D .prop fun s => s = u) (hsymm : ∀ w v, R w v → R v w)
    (A2 : ∀ w φ ψ, D .property φ → D .property ψ → P φ w →
      (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w)
    (A5 : ∀ w, P (HNecExistence R E D) w) :
    (∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      ((∀ w φ, D .property φ → P φ w → ¬ P (fun x v => ¬ φ x v) w) →
        ∀ w v, R w v → v = w) := by
  have all : ∀ {w v}, R w v → v ≠ w → ∀ φ, D .property φ → P φ w := by
    intro w v hwv hne φ hφ
    refine A2 w _ φ hC.necExistence hφ (A5 w) fun u hwu y _ hy => ?_
    have hw : w = u := hNecExistence_isolates hC (hN u) hy w (hsymm w u hwu)
    subst hw
    exact absurd (hNecExistence_isolates hC (hN w) hy v hwv) hne
  refine ⟨fun w φ hφ h v hwv => ?_, fun A1h w v hwv => ?_⟩
  · by_cases hvw : v = w
    · exact hvw ▸ h
    · exact all (hsymm w v hwv) (Ne.symm hvw) φ hφ
  · by_contra hne
    exact A1h w _ hC.godlike (all hwv hne _ hC.godlike) (all hwv hne _ (hC.neg hC.godlike))

end WorldNaming

end HenkinSemantics
