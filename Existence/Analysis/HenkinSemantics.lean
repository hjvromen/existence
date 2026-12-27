/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameCharacterisation

/-!
# Scott's system in Henkin semantics

In standard semantics, the higher-order quantifiers range over all functions from
worlds to truth values. In a Henkin model of the object language, they range over
domains that only have to contain everything that the object language can define.
This file determines the frames of Scott's system in this semantics.

* `HTy`, `HTm` and `HTm.eval` are the types, the terms and the semantics of the
  modal object language. There is no quantifier over worlds and no equality between
  worlds, so no term names a world.
* `Comprehensive` says that the domains contain the value of every term whose
  parameters are in the domains.
* `HenkinScott` states Scott's axioms with quantifiers over the domains.
* `henkinScott_collapse`: the modal collapse still holds.
* `henkinScott_constant_domain`: the axioms still force a constant domain.
* `henkinScott_iff_tier_three`: a frame supports Scott's system in Henkin semantics
  exactly when it satisfies the condition of tier 3, which is the condition for
  Maydole's argument in standard semantics.
* `henkin_not_standard`: some frame supports Scott's system in Henkin semantics and
  not in standard semantics.
-/

open Modal FrameClassification Separations

namespace HenkinSemantics

/-! ## 1. The object language -/

/-- The types of the object language: individuals, propositions, functions. -/
inductive HTy : Type
  | indiv : HTy
  | prop : HTy
  | arr : HTy → HTy → HTy

/-- The type of properties. -/
abbrev HTy.property : HTy := .arr .indiv .prop

/-- The objects of a type. A proposition is a function from worlds to truth values. -/
@[reducible] def HInterp (W ι : Type) : HTy → Type
  | .indiv => ι
  | .prop => W → Prop
  | .arr a b => HInterp W ι a → HInterp W ι b

/-- Variables, as positions in a context. -/
inductive HVar : List HTy → HTy → Type
  | z {Γ a} : HVar (a :: Γ) a
  | s {Γ a b} : HVar Γ a → HVar (b :: Γ) a

/-- The terms of the object language, with constants for existence and positivity.
    The quantifier over individuals is possibilist; with `exi`, the actualist
    quantifier can be defined. -/
inductive HTm : List HTy → HTy → Type
  | var {Γ a} : HVar Γ a → HTm Γ a
  | app {Γ a b} : HTm Γ (.arr a b) → HTm Γ a → HTm Γ b
  | lam {Γ a b} : HTm (a :: Γ) b → HTm Γ (.arr a b)
  | exi {Γ} : HTm Γ .property
  | pos {Γ} : HTm Γ (.arr .property .prop)
  | eq {Γ} : HTm Γ .indiv → HTm Γ .indiv → HTm Γ .prop
  | neg {Γ} : HTm Γ .prop → HTm Γ .prop
  | imp {Γ} : HTm Γ .prop → HTm Γ .prop → HTm Γ .prop
  | box {Γ} : HTm Γ .prop → HTm Γ .prop
  | all {Γ a} : HTm (a :: Γ) .prop → HTm Γ .prop

/-- An assignment of values to the variables of a context. -/
def HEnv (W ι : Type) (Γ : List HTy) : Type := ∀ a, HVar Γ a → HInterp W ι a

/-- Extend an assignment with a value for one more variable. -/
def HEnv.cons {W ι : Type} {Γ : List HTy} {a : HTy} (x : HInterp W ι a)
    (e : HEnv W ι Γ) : HEnv W ι (a :: Γ)
  | _, .z => x
  | _, .s v => e _ v

/-- The assignment for the empty context. -/
def HEnv.nil {W ι : Type} : HEnv W ι [] := fun _ v => nomatch v

section Semantics

variable {W ι : Type}

/-- Domains: for every type, the objects over which its quantifiers range. -/
abbrev Domains (W ι : Type) : Type := ∀ a : HTy, HInterp W ι a → Prop

/-- The value of a term. The quantifiers of a type range over its domain. -/
def HTm.eval (R : W → W → Prop) (E : ι → W → Prop) (P : (ι → W → Prop) → W → Prop)
    (D : Domains W ι) : {Γ : List HTy} → {a : HTy} → HTm Γ a → HEnv W ι Γ → HInterp W ι a
  | _, _, .var v, e => e _ v
  | _, _, .app f t, e => (f.eval R E P D e) (t.eval R E P D e)
  | _, _, .lam t, e => fun x => t.eval R E P D (e.cons x)
  | _, _, .exi, _ => E
  | _, _, .pos, _ => P
  | _, _, .eq s t, e => fun _ => s.eval R E P D e = t.eval R E P D e
  | _, _, .neg t, e => fun w => ¬ t.eval R E P D e w
  | _, _, .imp s t, e => fun w => s.eval R E P D e w → t.eval R E P D e w
  | _, _, .box t, e => fun w => ∀ v, R w v → t.eval R E P D e v
  | _, _, .all t, e => fun w => ∀ x, D _ x → t.eval R E P D (e.cons x) w

/-- **Comprehension**: every individual is in the domain of individuals, and the value
    of every term whose parameters are in the domains is in the domains. -/
structure Comprehensive (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  indiv : ∀ x : ι, D .indiv x
  term : ∀ {Γ : List HTy} {a : HTy} (t : HTm Γ a) (e : HEnv W ι Γ),
    (∀ b v, D b (e b v)) → D a (t.eval R E P D e)

/-! ## 2. Scott's axioms with restricted quantifiers -/

/-- Being God-like, with the quantifier over the domain of properties. -/
def HGodlike (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) : ι → W → Prop :=
  fun x w => ∀ φ, D .property φ → P φ w → φ x w

/-- Being an essence, with the quantifier over the domain of properties. -/
def HEssence (R : W → W → Prop) (E : ι → W → Prop) (D : Domains W ι)
    (φ : ι → W → Prop) (x : ι) : W → Prop :=
  fun w => φ x w ∧ ∀ ψ, D .property ψ → ψ x w →
    ∀ v, R w v → ∀ y, E y v → φ y v → ψ y v

/-- Necessary existence, with the quantifier over the domain of properties. -/
def HNecExistence (R : W → W → Prop) (E : ι → W → Prop) (D : Domains W ι) :
    ι → W → Prop :=
  fun x w => ∀ φ, D .property φ → HEssence R E D φ x w →
    ∀ v, R w v → ∃ y, E y v ∧ φ y v

/-- Scott's axioms, with the higher-order quantifiers over the domains. -/
structure HenkinScott (R : W → W → Prop) (E : ι → W → Prop)
    (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  A1 : ∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)
  A2 : ∀ w φ ψ, D .property φ → D .property ψ → P φ w →
    (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w
  A3 : ∀ w, P (HGodlike P D) w
  A4 : ∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v
  A5 : ∀ w, P (HNecExistence R E D) w

/-- If the domains contain everything, the axioms are Scott's axioms in standard
    semantics. -/
theorem henkinScott_full_iff {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} :
    HenkinScott R E P (fun _ _ => True) ↔ ScottAxioms W ι R E P := by
  have hG : HGodlike P (fun _ _ => True) = Godlike P := by
    funext x w
    exact propext ⟨fun h φ hφ => h φ trivial hφ, fun h φ _ hφ => h φ hφ⟩
  have hEss : ∀ φ x w, HEssence R E (fun _ _ => True) φ x w ↔ Essence R E φ x w :=
    fun φ x w => ⟨fun h => ⟨h.1, fun ψ hψ => h.2 ψ trivial hψ⟩,
      fun h => ⟨h.1, fun ψ _ hψ => h.2 ψ hψ⟩⟩
  have hNE : HNecExistence R E (fun _ _ => True) = NecExistence R E := by
    funext x w
    exact propext ⟨fun h φ hφ => h φ trivial ((hEss φ x w).mpr hφ),
      fun h φ _ hφ => h φ ((hEss φ x w).mp hφ)⟩
  constructor
  · intro h
    exact ⟨h.R_refl, h.R_symm, h.R_trans, fun w φ => h.A1 w φ trivial,
      fun w φ ψ => h.A2 w φ ψ trivial trivial, fun w => hG ▸ h.A3 w,
      fun w φ => h.A4 w φ trivial, fun w => hNE ▸ h.A5 w⟩
  · intro h
    exact ⟨h.R_refl, h.R_symm, h.R_trans, fun w φ _ => h.A1 w φ,
      fun w φ ψ _ _ => h.A2 w φ ψ, fun w => hG.symm ▸ h.A3 w,
      fun w φ _ => h.A4 w φ, fun w => hNE.symm ▸ h.A5 w⟩

/-! ## 3. The axioms force a constant domain -/

section Forced

variable {R : W → W → Prop} {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
  {D : Domains W ι}

/-- An assignment for one variable. -/
abbrev env₁ {a : HTy} (x : HInterp W ι a) : HEnv W ι [a] := HEnv.nil.cons x

theorem env₁_mem {a : HTy} {x : HInterp W ι a} (hx : D a x) :
    ∀ b v, D b (env₁ x b v)
  | _, .z => hx
  | _, .s v => nomatch v

theorem nil_mem : ∀ b v, D b ((HEnv.nil : HEnv W ι []) b v) := fun _ v => nomatch v

/-- The domain of properties is closed under negation. -/
theorem Comprehensive.neg (hC : Comprehensive R E P D) {φ : ι → W → Prop}
    (hφ : D .property φ) : D .property (fun x v => ¬ φ x v) :=
  hC.term (Γ := [.property]) (.lam (.neg (.app (.var (.s .z)) (.var .z)))) (env₁ φ)
    (env₁_mem hφ)

/-- Being God-like is in the domain of properties. -/
theorem Comprehensive.godlike (hC : Comprehensive R E P D) :
    D .property (HGodlike P D) :=
  hC.term (a := .property) (.lam (.all (a := .property)
    (.imp (.app .pos (.var .z)) (.app (.var .z) (.var (.s .z)))))) HEnv.nil nil_mem

/-- The constant property that a proposition gives is in the domain of properties. -/
theorem Comprehensive.const (hC : Comprehensive R E P D) {p : W → Prop}
    (hp : D .prop p) : D .property (fun _ v => p v) :=
  hC.term (Γ := [.prop]) (a := .property) (.lam (.var (.s .z))) (env₁ p) (env₁_mem hp)

/-- The proposition that a given individual exists is in the domain. -/
theorem Comprehensive.exists_indiv (hC : Comprehensive R E P D) (a : ι) :
    D .prop (E a) :=
  hC.term (Γ := [.indiv]) (.app .exi (.var .z)) (env₁ a) (env₁_mem (hC.indiv a))

/-- Scott's theorem `T1`: a positive property is possibly exemplified. -/
theorem henkinScott_T1 (hC : Comprehensive R E P D) (h : HenkinScott R E P D)
    {w : W} {φ : ι → W → Prop} (hφ : D .property φ) (hP : P φ w) :
    ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  by_contra hn
  exact (h.A1 w φ hφ).mpr
    (h.A2 w φ _ hφ (hC.neg hφ) hP fun v hv y hy hyφ => (hn ⟨v, hv, y, hy, hyφ⟩).elim) hP

/-- Scott's theorem `T2`: being God-like is an essence of everything God-like. -/
theorem henkinScott_T2 (hC : Comprehensive R E P D) (h : HenkinScott R E P D)
    {w : W} {x : ι} (hx : HGodlike P D x w) : HEssence R E D (HGodlike P D) x w := by
  refine ⟨hx, fun ψ hψ hψx v hv y _ hy => ?_⟩
  have hP : P ψ w := by
    by_contra hn
    exact hx _ (hC.neg hψ) ((h.A1 w ψ hψ).mp hn) hψx
  exact hy ψ hψ (h.A4 w ψ hψ hP v hv)

/-- Scott's theorem `T3`: necessarily, something God-like exists. -/
theorem henkinScott_T3 (hC : Comprehensive R E P D) (h : HenkinScott R E P D) (w : W) :
    ∃ x, E x w ∧ HGodlike P D x w := by
  have hNE : D .property (HNecExistence R E D) := by
    -- the actualist quantifier and the conjunction are written with `∀`, `→` and `¬`
    have ht := hC.term (a := .property)
      (.lam (.all (a := .property) (.imp
        (.neg (.imp (.app (.var .z) (.var (.s .z)))
          (.neg (.all (a := .property) (.imp (.app (.var .z) (.var (.s (.s .z))))
            (.box (.all (a := .indiv) (.imp (.app .exi (.var .z))
              (.imp (.app (.var (.s (.s .z))) (.var .z))
                (.app (.var (.s .z)) (.var .z)))))))))))
        (.box (.neg (.all (a := .indiv) (.imp (.app .exi (.var .z))
          (.neg (.app (.var (.s .z)) (.var .z)))))))))) HEnv.nil nil_mem
    refine Eq.mp (congrArg (D .property) ?_) ht
    funext x w
    refine propext (forall_congr' fun φ => imp_congr_right fun _ => imp_congr ?_ ?_)
    · constructor
      · intro hh
        obtain ⟨h1, h2⟩ := Classical.not_imp.mp hh
        exact ⟨h1, fun ψ hψ hψx v hv y hy hyφ =>
          Classical.not_not.mp h2 ψ hψ hψx v hv y (hC.indiv y) hy hyφ⟩
      · rintro ⟨h1, h2⟩ hh
        exact hh h1 fun ψ hψ hψx v hv y _ hy hyφ => h2 ψ hψ hψx v hv y hy hyφ
    · refine forall_congr' fun v => imp_congr_right fun _ => ?_
      constructor
      · intro hh
        by_contra hn
        exact hh fun y _ hy hyφ => hn ⟨y, hy, hyφ⟩
      · rintro ⟨y, hy, hyφ⟩ hh
        exact hh y (hC.indiv y) hy hyφ
  obtain ⟨v, hv, x, _, hx⟩ := henkinScott_T1 hC h hC.godlike (h.A3 w)
  exact hx _ hNE (h.A5 v) _ hC.godlike (henkinScott_T2 hC h hx) w (h.R_symm w v hv)

/-- **The modal collapse in Henkin semantics**: every proposition of the domain that is
    true is necessarily true. -/
theorem henkinScott_collapse (hC : Comprehensive R E P D) (h : HenkinScott R E P D)
    {p : W → Prop} (hp : D .prop p) {w v : W} (hpw : p w) (hv : R w v) : p v := by
  obtain ⟨x, _, hx⟩ := henkinScott_T3 hC h w
  obtain ⟨y, hy, hyG⟩ := henkinScott_T3 hC h v
  exact (henkinScott_T2 hC h hx).2 _ (hC.const hp) hpw v hv y hy hyG

/-- **The axioms force a constant domain in Henkin semantics**: apply the collapse to
    the proposition that a given individual exists. -/
theorem henkinScott_constant_domain (hC : Comprehensive R E P D)
    (h : HenkinScott R E P D) {w v : W} (a : ι) (hv : R w v) (ha : E a w) : E a v :=
  henkinScott_collapse hC h (hC.exists_indiv a) ha hv

end Forced

/-! ## 4. A model on every frame of tier 3 -/

section Model

variable {R : W → W → Prop} {E : ι → W → Prop}

/-- The domains of the model: a proposition is admitted if it has the same truth value
    at all worlds of a cluster, and a function is admitted if it sends admitted objects
    to admitted objects. -/
def clusterDomains (R : W → W → Prop) : Domains W ι
  | .indiv => fun _ => True
  | .prop => fun p => ∀ w v, R w v → (p w ↔ p v)
  | .arr a b => fun f => ∀ x, clusterDomains R a x → clusterDomains R b (f x)

/-- The domains satisfy comprehension on every S5 frame with a constant domain. -/
theorem clusterDomains_comprehensive (hS : S5Frame R)
    (hc : ∀ w v x, R w v → E x w → E x v) {P : (ι → W → Prop) → W → Prop}
    (hP : ∀ φ, clusterDomains R .property φ → ∀ w v, R w v → (P φ w ↔ P φ v)) :
    Comprehensive R E P (clusterDomains R) where
  indiv := fun _ => trivial
  term := by
    obtain ⟨_, hsymm, htrans⟩ := hS
    intro Γ a t
    induction t with
    | var v => exact fun _ he => he _ v
    | app f s ihf ihs => exact fun e he => ihf e he _ (ihs e he)
    | lam t ih =>
      intro e he x hx
      refine ih (e.cons x) fun b v => ?_
      cases v with
      | z => exact hx
      | s v => exact he _ v
    | exi => exact fun _ _ x _ w v hv => ⟨hc w v x hv, hc v w x (hsymm w v hv)⟩
    | pos => exact fun _ _ φ hφ => hP φ hφ
    | eq s t _ _ => exact fun _ _ _ _ _ => Iff.rfl
    | neg t ih => exact fun e he w v hv => not_congr (ih e he w v hv)
    | imp s t ihs iht => exact fun e he w v hv => imp_congr (ihs e he w v hv) (iht e he w v hv)
    | box t _ =>
      exact fun _ _ w v hv =>
        ⟨fun h u hu => h u (htrans w v u hv hu),
         fun h u hu => h u (htrans v w u (hsymm w v hv) hu)⟩
    | all t ih =>
      intro e he w v hv
      refine forall_congr' fun x => imp_congr_right fun hx => ih (e.cons x) ?_ w v hv
      intro b u
      cases u with
      | z => exact hx
      | s u => exact he _ u

/-- On every frame of tier 3, Scott's axioms hold in a Henkin model. A property is
    positive if one chosen existing individual, the same for all worlds of a cluster,
    has it. -/
theorem henkinScott_of_tier_three (hF : FrameClass R E .three) :
    ∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinScott R E P D := by
  classical
  obtain ⟨hS, hc, hn⟩ := hF
  have hS' := hS
  obtain ⟨hrefl, hsymm, htrans⟩ := hS'
  by_cases hW : Nonempty W
  swap
  · exact ⟨fun _ _ => True, clusterDomains R,
      clusterDomains_comprehensive hS hc fun _ _ _ _ _ => Iff.rfl,
      ⟨hrefl, hsymm, htrans, fun w => (hW ⟨w⟩).elim, fun w => (hW ⟨w⟩).elim,
        fun w => (hW ⟨w⟩).elim, fun w => (hW ⟨w⟩).elim, fun w => (hW ⟨w⟩).elim⟩⟩
  haveI : Nonempty ι := hW.elim fun w => (hn w).elim fun x _ => ⟨x⟩
  let c : W → ι := fun w => Classical.epsilon (fun x => E x w)
  have hcE : ∀ w, E (c w) w := fun w => Classical.epsilon_spec (hn w)
  have hcc : ∀ w v, R w v → c w = c v := by
    intro w v h
    have hE : (fun x => E x w) = (fun x => E x v) :=
      funext fun x => propext ⟨hc w v x h, hc v w x (hsymm w v h)⟩
    exact congrArg Classical.epsilon hE
  have hP : ∀ φ : ι → W → Prop, clusterDomains R .property φ →
      ∀ w v, R w v → (φ (c w) w ↔ φ (c v) v) := by
    intro φ hφ w v h
    rw [← hcc w v h]
    exact hφ (c w) trivial w v h
  refine ⟨fun φ w => φ (c w) w, clusterDomains R,
    clusterDomains_comprehensive hS hc hP, hrefl, hsymm, htrans,
    fun _ _ _ => Iff.rfl, ?_, fun _ _ _ h => h, fun w φ hφ h v hv => (hP φ hφ w v hv).mp h,
    ?_⟩
  · exact fun w _ _ _ _ h1 h2 => h2 w (hrefl w) (c w) (hcE w) h1
  · exact fun w φ hφ he v hv => ⟨c v, hcE v, (hP φ hφ w v hv).mp he.1⟩

end Model

/-! ## 5. The frames of Scott's system in Henkin semantics -/

/-- **The frames of Scott's system in Henkin semantics** are exactly the frames of
    tier 3. -/
theorem henkinScott_iff_tier_three (R : W → W → Prop) (E : ι → W → Prop) :
    (∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E P D ∧ HenkinScott R E P D) ↔ FrameClass R E .three := by
  constructor
  · rintro ⟨P, D, hC, h⟩
    refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩,
      fun w v x hv hx => henkinScott_constant_domain hC h x hv hx, fun w => ?_⟩
    obtain ⟨x, hx, _⟩ := henkinScott_T3 hC h w
    exact ⟨x, hx⟩
  · exact henkinScott_of_tier_three

end Semantics

/-- Some frame supports Scott's system in Henkin semantics and not in standard
    semantics: two worlds that have access to each other, and one individual that
    exists at both. -/
theorem henkin_not_standard :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      (∃ (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
        Comprehensive R E P D ∧ HenkinScott R E P D) ∧
      ¬ ∃ P, ScottAxioms W ι R E P := by
  refine ⟨Bool, Unit, fun _ _ => True, fun _ _ => True,
    (henkinScott_iff_tier_three _ _).mpr ⟨⟨fun _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ _ _ => trivial⟩, fun _ _ _ _ h => h, fun _ => ⟨(), trivial⟩⟩, ?_⟩
  rintro ⟨P, h⟩
  exact Bool.false_ne_true (scott_collapse h (fun u => u = true) true rfl false trivial)

end HenkinSemantics
