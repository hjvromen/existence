/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.InvariantTranslations

/-!
# Definable translations: the language of definitions and the invariance lemma

`InvariantTranslations` shows that certain interpretations cannot be fixed by a
symmetry. This file supplies the missing link: the value of an explicit
definition *is* fixed by every symmetry.

* `Ty` and `Tm` are the types and the terms of simple type theory over a type of
  worlds and a type of individuals. The constants are the accessibility relation,
  existence and the primitives of a system. There is no choice operator.
* `Tm.eval` gives the value of a term in standard semantics.
* `act` lets a permutation of the worlds and a permutation of the individuals act
  on the objects of every type.
* `invariance` is the lemma of the paper: if the permutations preserve `R`, `E`
  and the primitives, they preserve the value of every closed term.
* `System.Interprets` says that one system interprets another by closed terms.
-/

open Modal FrameClassification Separations InvariantTranslations

namespace DefinableTranslations

/-! ## 1. The language of definitions -/

/-- The types: worlds, individuals, truth values, functions. -/
inductive Ty : Type
  | world : Ty
  | indiv : Ty
  | prop : Ty
  | arr : Ty → Ty → Ty

/-- The objects of a type, in standard semantics. -/
@[reducible] def Interp (W ι : Type) : Ty → Type
  | .world => W
  | .indiv => ι
  | .prop => Prop
  | .arr a b => Interp W ι a → Interp W ι b

/-- Variables, as positions in a context. -/
inductive Var : List Ty → Ty → Type
  | z {Γ a} : Var (a :: Γ) a
  | s {Γ a b} : Var Γ a → Var (b :: Γ) a

/-- The terms of the language, with constants for accessibility, for existence and
    for the primitives of a system, whose types are given by `χ`. -/
inductive Tm {κ : Type} (χ : κ → Ty) : List Ty → Ty → Type
  | var {Γ a} : Var Γ a → Tm χ Γ a
  | app {Γ a b} : Tm χ Γ (.arr a b) → Tm χ Γ a → Tm χ Γ b
  | lam {Γ a b} : Tm χ (a :: Γ) b → Tm χ Γ (.arr a b)
  | acc {Γ} : Tm χ Γ (.arr .world (.arr .world .prop))
  | exi {Γ} : Tm χ Γ (.arr .indiv (.arr .world .prop))
  | prim {Γ} (k : κ) : Tm χ Γ (χ k)
  | eq {Γ a} : Tm χ Γ a → Tm χ Γ a → Tm χ Γ .prop
  | neg {Γ} : Tm χ Γ .prop → Tm χ Γ .prop
  | imp {Γ} : Tm χ Γ .prop → Tm χ Γ .prop → Tm χ Γ .prop
  | and {Γ} : Tm χ Γ .prop → Tm χ Γ .prop → Tm χ Γ .prop
  | iff {Γ} : Tm χ Γ .prop → Tm χ Γ .prop → Tm χ Γ .prop
  | all {Γ a} : Tm χ (a :: Γ) .prop → Tm χ Γ .prop
  | ex {Γ a} : Tm χ (a :: Γ) .prop → Tm χ Γ .prop

/-- An assignment of values to the variables of a context. -/
def Env (W ι : Type) (Γ : List Ty) : Type := ∀ a, Var Γ a → Interp W ι a

/-- Extend an assignment with a value for one more variable. -/
def Env.cons {W ι : Type} {Γ : List Ty} {a : Ty} (x : Interp W ι a) (e : Env W ι Γ) :
    Env W ι (a :: Γ)
  | _, .z => x
  | _, .s v => e _ v

/-- The assignment for the empty context. -/
def Env.nil {W ι : Type} : Env W ι [] := fun _ v => nomatch v

section Eval

variable {W ι κ : Type} {χ : κ → Ty}

/-- The value of a term, in standard semantics: the quantifiers of a type range
    over all objects of that type. -/
def Tm.eval (R : W → W → Prop) (E : ι → W → Prop) (X : ∀ k, Interp W ι (χ k)) :
    {Γ : List Ty} → {a : Ty} → Tm χ Γ a → Env W ι Γ → Interp W ι a
  | _, _, .var v, e => e _ v
  | _, _, .app f t, e => (f.eval R E X e) (t.eval R E X e)
  | _, _, .lam t, e => fun x => t.eval R E X (e.cons x)
  | _, _, .acc, _ => R
  | _, _, .exi, _ => E
  | _, _, .prim k, _ => X k
  | _, _, .eq s t, e => s.eval R E X e = t.eval R E X e
  | _, _, .neg t, e => ¬ t.eval R E X e
  | _, _, .imp s t, e => s.eval R E X e → t.eval R E X e
  | _, _, .and s t, e => s.eval R E X e ∧ t.eval R E X e
  | _, _, .iff s t, e => s.eval R E X e ↔ t.eval R E X e
  | _, _, .all t, e => ∀ x, t.eval R E X (e.cons x)
  | _, _, .ex t, e => ∃ x, t.eval R E X (e.cons x)

/-- The value of a definition, that is, of a closed term. -/
def Tm.value (R : W → W → Prop) (E : ι → W → Prop) (X : ∀ k, Interp W ι (χ k))
    {a : Ty} (d : Tm χ [] a) : Interp W ι a :=
  d.eval R E X Env.nil

/-! ## 2. The invariance lemma -/

/-- The action of a permutation of the worlds and a permutation of the individuals
    on the objects of every type. Truth values stay as they are, and a function `f`
    becomes `σ ∘ f ∘ σ⁻¹`. -/
def act (σw : W ≃ W) (σi : ι ≃ ι) : (a : Ty) → Interp W ι a ≃ Interp W ι a
  | .world => σw
  | .indiv => σi
  | .prop => Equiv.refl Prop
  | .arr a b => Equiv.arrowCongr (act σw σi a) (act σw σi b)

/-- The action commutes with application. -/
theorem act_app (σw : W ≃ W) (σi : ι ≃ ι) {a b : Ty} (f : Interp W ι (.arr a b))
    (x : Interp W ι a) :
    act σw σi b (f x) = act σw σi (.arr a b) f (act σw σi a x) := by
  show act σw σi b (f x) = act σw σi b (f ((act σw σi a).symm (act σw σi a x)))
  rw [Equiv.symm_apply_apply]

/-- The action on the values of the variables. -/
def Env.act (σw : W ≃ W) (σi : ι ≃ ι) {Γ : List Ty} (e : Env W ι Γ) : Env W ι Γ :=
  fun a v => DefinableTranslations.act σw σi a (e a v)

theorem Env.act_cons (σw : W ≃ W) (σi : ι ≃ ι) {Γ : List Ty} {a : Ty}
    (x : Interp W ι a) (e : Env W ι Γ) :
    (e.cons x).act σw σi = (e.act σw σi).cons (DefinableTranslations.act σw σi a x) := by
  funext b v
  cases v <;> rfl

/-- **The invariance lemma, for open terms**: if the permutations preserve `R`, `E`
    and the primitives, then applying them to the values of the variables changes
    the value of the term in the same way. -/
theorem eval_act (σw : W ≃ W) (σi : ι ≃ ι)
    {R : W → W → Prop} {E : ι → W → Prop} {X : ∀ k, Interp W ι (χ k)}
    (hR : act σw σi (.arr .world (.arr .world .prop)) R = R)
    (hE : act σw σi (.arr .indiv (.arr .world .prop)) E = E)
    (hX : ∀ k, act σw σi (χ k) (X k) = X k)
    {Γ : List Ty} {a : Ty} (t : Tm χ Γ a) (e : Env W ι Γ) :
    act σw σi a (t.eval R E X e) = t.eval R E X (e.act σw σi) := by
  induction t with
  | var v => rfl
  | @app Γ a b f s ihf ihs =>
    show act σw σi b ((f.eval R E X e) (s.eval R E X e)) =
      (f.eval R E X (e.act σw σi)) (s.eval R E X (e.act σw σi))
    rw [act_app, ihf e, ihs e]
  | @lam Γ a b t ih =>
    funext y
    have h := ih (e.cons ((act σw σi a).symm y))
    rw [Env.act_cons, Equiv.apply_symm_apply] at h
    exact h
  | acc => exact hR
  | exi => exact hE
  | prim k => exact hX k
  | eq s t ihs iht =>
    show (s.eval R E X e = t.eval R E X e) =
      (s.eval R E X (e.act σw σi) = t.eval R E X (e.act σw σi))
    rw [← ihs e, ← iht e]
    exact propext (Equiv.apply_eq_iff_eq _).symm
  | neg t ih => exact congrArg Not (ih e)
  | imp s t ihs iht =>
    exact congrArg₂ (fun p q : Prop => p → q) (ihs e) (iht e)
  | and s t ihs iht => exact congrArg₂ And (ihs e) (iht e)
  | iff s t ihs iht => exact congrArg₂ Iff (ihs e) (iht e)
  | all t ih =>
    refine propext ((act σw σi _).forall_congr fun {x} => ?_)
    have h := ih (e.cons x)
    rw [Env.act_cons] at h
    exact Iff.of_eq h
  | ex t ih =>
    refine propext ((act σw σi _).exists_congr fun x => ?_)
    have h := ih (e.cons x)
    rw [Env.act_cons] at h
    exact Iff.of_eq h

/-- **The invariance lemma**: a pair of permutations that preserves `R`, `E` and the
    primitives also preserves the value of every definition. -/
theorem invariance (σw : W ≃ W) (σi : ι ≃ ι)
    {R : W → W → Prop} {E : ι → W → Prop} {X : ∀ k, Interp W ι (χ k)}
    (hR : act σw σi (.arr .world (.arr .world .prop)) R = R)
    (hE : act σw σi (.arr .indiv (.arr .world .prop)) E = E)
    (hX : ∀ k, act σw σi (χ k) (X k) = X k)
    {a : Ty} (d : Tm χ [] a) :
    act σw σi a (d.value R E X) = d.value R E X := by
  have h := eval_act σw σi hR hE hX d Env.nil
  have hnil : (Env.nil : Env W ι []).act σw σi = Env.nil := by
    funext a v; exact nomatch v
  rw [hnil] at h
  exact h

end Eval

/-! ## 3. Interpretation of one system in another -/

/-- The type of properties of individuals. -/
abbrev Ty.property : Ty := .arr .indiv (.arr .world .prop)

/-- An axiom system: the types of its primitives, and its axioms. -/
structure System where
  κ : Type
  χ : κ → Ty
  Ax : ∀ (W ι : Type) (_ : W → W → Prop) (_ : ι → W → Prop),
    (∀ k, Interp W ι (χ k)) → Prop

/-- `s` interprets `t` if there are closed terms, one for each primitive of `t`, whose
    values satisfy the axioms of `t` whenever the axioms of `s` hold. -/
def System.Interprets (s t : System) : Prop :=
  ∃ d : ∀ k, Tm s.χ [] (t.χ k),
    ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (X : ∀ k, Interp W ι (s.χ k)),
      s.Ax W ι R E X → t.Ax W ι R E (fun k => (d k).value R E X)

/-- A system with one primitive. -/
def System.one (a : Ty)
    (Ax : ∀ (W ι : Type) (_ : W → W → Prop) (_ : ι → W → Prop), Interp W ι a → Prop) :
    System where
  κ := Unit
  χ := fun _ => a
  Ax := fun W ι R E X => Ax W ι R E (X ())

/-- The types of two primitives. -/
@[reducible] def two (a b : Ty) : Bool → Ty
  | true => a
  | false => b

/-- A system with two primitives. -/
def System.two (a b : Ty)
    (Ax : ∀ (W ι : Type) (_ : W → W → Prop) (_ : ι → W → Prop),
      Interp W ι a → Interp W ι b → Prop) :
    System where
  κ := Bool
  χ := DefinableTranslations.two a b
  Ax := fun W ι R E X => Ax W ι R E (X true) (X false)

/-- The swap of the two individuals of the symmetric frame. -/
def swap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The action of the swap on the objects of the symmetric frame. -/
abbrev swapAct (a : Ty) : Interp Unit Bool a ≃ Interp Unit Bool a :=
  act (Equiv.refl Unit) swap a

/-- **The obstruction**: if a system has a model on the symmetric frame that the swap
    leaves fixed, and another system has no such model there, then the first does not
    interpret the second. -/
theorem not_interprets {s t : System} (X : ∀ k, Interp Unit Bool (s.χ k))
    (hs : s.Ax Unit Bool symR symE X) (hX : ∀ k, swapAct (s.χ k) (X k) = X k)
    (ht : ∀ Y : ∀ k, Interp Unit Bool (t.χ k),
      (∀ k, swapAct (t.χ k) (Y k) = Y k) → ¬ t.Ax Unit Bool symR symE Y) :
    ¬ s.Interprets t := by
  rintro ⟨d, hd⟩
  exact ht _ (fun k => invariance (Equiv.refl Unit) swap rfl rfl hX (d k)) (hd _ _ _ _ X hs)

/-! ## 4. The fourteen systems -/

/-- The type of a positivity predicate. -/
abbrev Ty.positivity : Ty := .arr .property (.arr .world .prop)

/-- The type of a positivity predicate on sets of individuals. -/
abbrev Ty.positivitySets : Ty := .arr (.arr .indiv .prop) (.arr .world .prop)

/-- The fourteen compared systems, with the types of their primitives. -/
def sys : ComparedSystem → System
  | .base .anderson => .one .positivity Anderson1990Axioms
  | .base .scott => .one .positivity ScottAxioms
  | .base .maydole =>
    .two (.arr .indiv (.arr .indiv (.arr .world .prop))) .positivity MaydoleMPA
  | .base .leibnizCore => .one .positivity LeibnizAxioms
  | .base .leibnizExt => .one .positivity LeibnizAxiomsExt
  | .base .descartes => .one .positivity DescartesAxioms
  | .base .plantinga => .one .property PlantingaUniqueAxioms
  | .base .spinoza => .one .positivity SpinozaAxioms
  | .base .anselm => .one .property AnselmAxioms
  | .base .malcolm => .one .property MalcolmAxioms
  | .base .hartshorne => .one .property HartshorneAxioms
  | .fitting => .one .positivitySets FittingExtAxioms
  | .descartesMaydole =>
    .two .property (.arr .property (.arr .property (.arr .world .prop)))
      DescartesMaydoleAxioms
  | .leibniz1676 => .one .positivity Leibniz1676Axioms

/-- The pointed systems: those that single out one individual at each world. -/
def pointed : ComparedSystem → Bool
  | .base .anderson => true
  | .base .scott => true
  | .base .maydole => true
  | .base .leibnizExt => true
  | .base .plantinga => true
  | .base .spinoza => true
  | .fitting => true
  | _ => false

/-- A model of a system lives on a frame that supports the system. -/
theorem comparedFrame_of_sys {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (s : ComparedSystem) (X : ∀ k, Interp W ι ((sys s).χ k))
    (h : (sys s).Ax W ι R E X) : ComparedFrame R E s := by
  cases s with
  | base s => cases s <;> first | exact ⟨_, h⟩ | exact ⟨_, _, h⟩
  | fitting => exact ⟨_, h⟩
  | descartesMaydole => exact ⟨_, _, h⟩
  | leibniz1676 => exact ⟨_, h⟩

/-- A frame that supports a system carries a model of it. -/
theorem sys_of_comparedFrame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (s : ComparedSystem) (h : ComparedFrame R E s) :
    ∃ X : ∀ k, Interp W ι ((sys s).χ k), (sys s).Ax W ι R E X := by
  cases s with
  | base s =>
    cases s <;> first
      | (obtain ⟨P, h⟩ := h; exact ⟨fun _ => P, h⟩)
      | (obtain ⟨G, P, h⟩ := h
         exact ⟨fun k => match k with | true => G | false => P, h⟩)
  | fitting => obtain ⟨P, h⟩ := h; exact ⟨fun _ => P, h⟩
  | descartesMaydole =>
    obtain ⟨G, P, h⟩ := h
    exact ⟨fun k => match k with | true => G | false => P, h⟩
  | leibniz1676 => obtain ⟨P, h⟩ := h; exact ⟨fun _ => P, h⟩

/-- Interpretation implies frame-entailment, so the tiers bound it. -/
theorem tier_le_of_interprets {s t : ComparedSystem}
    (h : (sys s).Interprets (sys t)) : t.tier.rank ≤ s.tier.rank := by
  refine (frame_classification_fourteen s t).mp fun W ι R E hs => ?_
  obtain ⟨X, hX⟩ := sys_of_comparedFrame s hs
  obtain ⟨d, hd⟩ := h
  exact comparedFrame_of_sys t _ (hd W ι R E X hX)

/-! ## 5. The definitions, written as terms -/

section Terms

variable {κ : Type} {χ : κ → Ty} {Γ : List Ty} {a b c d e : Ty}

/-- The variable bound by the nearest quantifier or abstraction. -/
abbrev v0 : Tm χ (a :: Γ) a := .var .z
/-- The variable bound one step further out. -/
abbrev v1 : Tm χ (b :: a :: Γ) a := .var (.s .z)
/-- The variable bound two steps further out. -/
abbrev v2 : Tm χ (c :: b :: a :: Γ) a := .var (.s (.s .z))
/-- The variable bound three steps further out. -/
abbrev v3 : Tm χ (d :: c :: b :: a :: Γ) a := .var (.s (.s (.s .z)))
/-- The variable bound four steps further out. -/
abbrev v4 : Tm χ (e :: d :: c :: b :: a :: Γ) a := .var (.s (.s (.s (.s .z))))

/-- Application to two arguments. -/
abbrev Tm.app₂ (f : Tm χ Γ (.arr a (.arr b c))) (s : Tm χ Γ a) (t : Tm χ Γ b) :
    Tm χ Γ c := (f.app s).app t

/-- `framePerf` as a term. -/
def tmFramePerf : Tm χ [] .positivity :=
  .lam (.lam (.all (.imp (Tm.acc.app₂ v1 v0) (.all (.imp (Tm.exi.app₂ v0 v1)
    (v3.app₂ v0 v1))))))

/-- `frameSP` as a term. -/
def tmFrameSP : Tm χ [] .property :=
  .lam (.lam (.all (.imp (Tm.acc.app₂ v1 v0) (Tm.exi.app₂ v2 v0))))

/-- `frameC` as a term. -/
def tmFrameC : Tm χ [] (.arr .property (.arr .property (.arr .world .prop))) :=
  .lam (.lam (.lam (.all (.imp (Tm.acc.app₂ v1 v0)
    (.all (.imp (v3.app₂ v0 v1) (v4.app₂ v0 v1)))))))

/-- Being God-like, for a positivity predicate given as a term. -/
def tmGodlike (P : ∀ {Γ}, Tm χ Γ .positivity) : Tm χ [] .property :=
  .lam (.lam (.all (.imp (P.app₂ v0 v1) (v0.app₂ v2 v1))))

/-- Anderson's `G*` as a term. -/
def tmGStar (P : ∀ {Γ}, Tm χ Γ .positivity) : Tm χ [] .property :=
  .lam (.lam (.all (.iff (P.app₂ v0 v1)
    (.all (.imp (Tm.acc.app₂ v2 v0) (v1.app₂ v3 v0))))))

/-- Maximal greatness as a term. -/
def tmMaxGreat (M : ∀ {Γ}, Tm χ Γ .property) : Tm χ [] .property :=
  .lam (.lam (.all (.imp (Tm.acc.app₂ v1 v0)
    (.and (Tm.exi.app₂ v2 v0) (M.app₂ v2 v0)))))

/-- Being a substance as a term. -/
def tmSubstance (A : ∀ {Γ}, Tm χ Γ .positivity) : Tm χ [] .property :=
  .lam (.lam (.and (Tm.exi.app₂ v1 v0)
    (.all (.imp (A.app₂ v0 v1) (v0.app₂ v2 v1)))))

/-- Fitting's God-likeness as a term. -/
def tmFittingGodlike (P : ∀ {Γ}, Tm χ Γ .positivitySets) : Tm χ [] .property :=
  .lam (.lam (.all (.imp (P.app₂ v0 v1) (v0.app v2))))

/-- Being the existing supreme being as a term. -/
def tmSupreme (G : ∀ {Γ}, Tm χ Γ (.arr .indiv (.arr .indiv (.arr .world .prop)))) :
    Tm χ [] .property :=
  .lam (.lam (.and (Tm.exi.app₂ v1 v0) (.and
    (.neg (.ex (.and (Tm.acc.app₂ v1 v0)
      (.ex (.and (Tm.exi.app₂ v0 v1) ((G.app₂ v0 v3).app v1))))))
    (.neg (.ex (.and (Tm.acc.app₂ v1 v0)
      (.ex (.and (Tm.exi.app₂ v0 v1) (.and (.neg (.eq v0 v3))
        (.neg ((G.app₂ v3 v0).app v1)))))))))))

/-- `pointedPos` as a term. -/
def tmPointedPos : Tm χ [] (.arr .property .positivity) :=
  .lam (.lam (.lam (.all (.imp (v3.app₂ v0 v1)
    (.all (.imp (Tm.acc.app₂ v2 v0) (v3.app₂ v1 v0)))))))

/-- `pointedScott` as a term. -/
def tmPointedScott : Tm χ [] (.arr .property .positivity) :=
  .lam (.lam (.lam (.all (.imp (v3.app₂ v0 v1) (v2.app₂ v0 v1)))))

/-- `pointedAttr` as a term. -/
def tmPointedAttr : Tm χ [] (.arr .property .positivity) :=
  .lam (.lam (.lam (.all (.iff (v2.app₂ v0 v1) (v3.app₂ v0 v1)))))

/-- `pointedSets` as a term. -/
def tmPointedSets : Tm χ [] (.arr .property .positivitySets) :=
  .lam (.lam (.lam (.all (.imp (v3.app₂ v0 v1) (v2.app v0)))))

/-- `pointedGr` as a term. -/
def tmPointedGr :
    Tm χ [] (.arr .property (.arr .indiv (.arr .indiv (.arr .world .prop)))) :=
  .lam (.lam (.lam (.lam (.and (v3.app₂ v2 v0) (.neg (v3.app₂ v1 v0))))))

end Terms

/-- **Every pointed system defines a distinguished individual** by a closed term. -/
theorem pointed_defines (s : ComparedSystem) (hs : pointed s = true) :
    ∃ d : Tm (sys s).χ [] .property,
      ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (X : ∀ k, Interp W ι ((sys s).χ k)),
        (sys s).Ax W ι R E X → Pointed R E (d.value R E X) := by
  cases s with
  | base s =>
    cases s with
    | anderson => exact ⟨tmGStar (.prim ()), fun _ _ _ _ _ h => anderson_pointed h⟩
    | scott => exact ⟨tmGodlike (.prim ()), fun _ _ _ _ _ h => scott_pointed h⟩
    | maydole => exact ⟨tmSupreme (.prim true), fun _ _ _ _ _ h => maydole_pointed h⟩
    | leibnizExt =>
      exact ⟨tmGodlike (.prim ()), fun _ _ _ _ _ h => leibnizExt_pointed h⟩
    | plantinga =>
      exact ⟨tmMaxGreat (.prim ()), fun _ _ _ _ _ h => plantinga_pointed h⟩
    | spinoza =>
      exact ⟨tmSubstance (.prim ()), fun _ _ _ _ _ h => spinoza_pointed h⟩
    | leibnizCore => cases hs
    | descartes => cases hs
    | anselm => cases hs
    | malcolm => cases hs
    | hartshorne => cases hs
  | fitting =>
    exact ⟨tmFittingGodlike (.prim ()), fun _ _ _ _ _ h => fitting_pointed h⟩
  | descartesMaydole => cases hs
  | leibniz1676 => cases hs

/-- **Every pointed system is interpreted through a distinguished individual**: on a
    frame of its tier, its axioms are satisfied by primitives that closed terms define
    from any distinguished individual. -/
theorem pointed_defined (t : ComparedSystem) (ht : pointed t = true)
    {κ : Type} (χ : κ → Ty) :
    ∃ b : ∀ k, Tm χ [] (.arr .property ((sys t).χ k)),
      ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (X : ∀ k, Interp W ι (χ k))
        (D : ι → W → Prop), Pointed R E D → FrameClass R E t.tier →
        (sys t).Ax W ι R E (fun k => (b k).value R E X D) := by
  cases t with
  | base t =>
    cases t with
    | anderson =>
      exact ⟨fun _ => tmPointedPos, fun _ _ _ _ _ _ h _ => anderson_of_pointed h⟩
    | scott =>
      exact ⟨fun _ => tmPointedScott, fun _ _ _ _ _ _ h hf => scott_of_pointed h hf.2.1⟩
    | maydole =>
      exact ⟨fun k => match k with | true => tmPointedGr | false => tmPointedPos,
        fun _ _ _ _ _ _ h hf => maydole_of_pointed h hf.2.1⟩
    | leibnizExt =>
      exact ⟨fun _ => tmPointedScott,
        fun _ _ _ _ _ _ h hf => leibnizExt_of_pointed h hf.2.1⟩
    | plantinga => exact ⟨fun _ => .lam v0, fun _ _ _ _ _ _ h _ => plantinga_of_pointed h⟩
    | spinoza =>
      exact ⟨fun _ => tmPointedAttr, fun _ _ _ _ _ _ h _ => spinoza_of_pointed h⟩
    | leibnizCore => cases ht
    | descartes => cases ht
    | anselm => cases ht
    | malcolm => cases ht
    | hartshorne => cases ht
  | fitting =>
    exact ⟨fun _ => tmPointedSets, fun _ _ _ _ _ _ h _ => fitting_of_pointed h⟩
  | descartesMaydole => cases ht
  | leibniz1676 => cases ht

/-- **The systems that are not pointed**, except Descartes's system with `D3`, are
    interpreted on every frame of their tier by closed terms without primitives. -/
theorem frame_defined (t : ComparedSystem) (ht : pointed t = false)
    (hD : t ≠ .base .descartes) {κ : Type} (χ : κ → Ty) :
    ∃ d : ∀ k, Tm χ [] ((sys t).χ k),
      ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (X : ∀ k, Interp W ι (χ k)),
        FrameClass R E t.tier → (sys t).Ax W ι R E (fun k => (d k).value R E X) := by
  cases t with
  | base t =>
    cases t with
    | leibnizCore =>
      exact ⟨fun _ => tmFramePerf, fun _ _ _ _ _ h =>
        leibnizCore_of_frame h.1.1 h.1.2.1 h.1.2.2 h.2⟩
    | anselm =>
      exact ⟨fun _ => .exi, fun _ _ _ _ _ h => anselm_of_frame h.1.1 h.1.2.1 h.1.2.2 h.2⟩
    | malcolm =>
      exact ⟨fun _ => .exi, fun _ _ _ _ _ h => malcolm_of_frame h.1.1 h.1.2.1 h.1.2.2 h.2⟩
    | hartshorne =>
      exact ⟨fun _ => .exi, fun _ _ _ _ _ h =>
        hartshorne_of_frame h.1.1 h.1.2.1 h.1.2.2 h.2⟩
    | descartes => exact absurd rfl hD
    | anderson => cases ht
    | scott => cases ht
    | maydole => cases ht
    | leibnizExt => cases ht
    | plantinga => cases ht
    | spinoza => cases ht
  | fitting => cases ht
  | descartesMaydole =>
    refine ⟨fun k => match k with | true => tmFrameSP | false => tmFrameC,
      fun W ι R E _ h => ?_⟩
    obtain ⟨ME, hME⟩ := (tierFrame_iff_class R E .two).mpr h
    refine descartesMaydole_of_frame h.1.1 h.1.2.1 h.1.2.2 fun w => ?_
    obtain ⟨v, hv, x, _, hx⟩ := hME.possibility w
    exact ⟨x, fun u hu => (hx u (h.1.2.2 v w u (h.1.2.1 w v hv) hu)).1⟩
  | leibniz1676 =>
    exact ⟨fun _ => tmFramePerf, fun _ _ _ _ _ h =>
      leibniz1676_of_frame h.1.1 h.1.2.1 h.1.2.2 h.2⟩

/-! ## 6. The two systems for Descartes interpret no pointed system -/

/-- No pointed system has a model on the symmetric frame that the swap leaves
    fixed. -/
theorem no_invariant_model (t : ComparedSystem) (ht : pointed t = true)
    (Y : ∀ k, Interp Unit Bool ((sys t).χ k))
    (hY : ∀ k, swapAct ((sys t).χ k) (Y k) = Y k) :
    ¬ (sys t).Ax Unit Bool symR symE Y := by
  intro h
  cases t with
  | base t =>
    cases t with
    | anderson =>
      exact no_invariant_anderson
        ⟨Y (), fun φ w => Iff.of_eq (congrFun (congrFun (hY ()) φ) w), h⟩
    | scott =>
      exact no_invariant_scott
        ⟨Y (), fun φ w => Iff.of_eq (congrFun (congrFun (hY ()) φ) w), h⟩
    | maydole =>
      exact no_invariant_maydole ⟨Y true, Y false,
        fun x y w => Iff.of_eq (congrFun (congrFun (congrFun (hY true) x) y) w), h⟩
    | leibnizExt =>
      exact no_invariant_leibnizExt
        ⟨Y (), fun φ w => Iff.of_eq (congrFun (congrFun (hY ()) φ) w), h⟩
    | plantinga =>
      exact no_invariant_plantinga
        ⟨Y (), fun x w => Iff.of_eq (congrFun (congrFun (hY ()) x) w), h⟩
    | spinoza =>
      exact no_invariant_spinoza
        ⟨Y (), fun φ w => Iff.of_eq (congrFun (congrFun (hY ()) φ) w), h⟩
    | leibnizCore => cases ht
    | descartes => cases ht
    | anselm => cases ht
    | malcolm => cases ht
    | hartshorne => cases ht
  | fitting =>
    exact no_invariant_fitting
      ⟨Y (), fun φ w => Iff.of_eq (congrFun (congrFun (hY ()) φ) w), h⟩
  | descartesMaydole => cases ht
  | leibniz1676 => cases ht

/-- Descartes's system with `D3` interprets no pointed system. -/
theorem descartes_not_interprets (t : ComparedSystem) (ht : pointed t = true) :
    ¬ (sys (.base .descartes)).Interprets (sys t) :=
  not_interprets (s := sys (.base .descartes)) (fun _ => symPerf) sym_descartes
    (fun _ => funext fun φ => funext fun w => propext (symPerf_invariant φ w))
    (no_invariant_model t ht)

/-- Maydole's reconstruction of Descartes interprets no pointed system. -/
theorem descartesMaydole_not_interprets (t : ComparedSystem) (ht : pointed t = true) :
    ¬ (sys .descartesMaydole).Interprets (sys t) := by
  refine not_interprets (s := sys .descartesMaydole)
    (fun k => match k with | true => frameSP symR symE | false => frameC symR)
    sym_descartesMaydole ?_ (no_invariant_model t ht)
  rintro (_ | _)
  · funext Y Z w
    exact propext (forall_congr' fun v => imp_congr_right fun _ =>
      ⟨fun h z => by simpa [swap, act] using h (!z), fun h z => h (!z)⟩)
  · rfl

/-! ## 7. The classification of definable interpretations -/

/-- **When does one system interpret another?** `s` interprets `t` by closed terms
    exactly when the tier of `t` is at most the tier of `s` and, if `t` is pointed,
    `s` is pointed too. -/
theorem interprets_iff (s t : ComparedSystem) :
    (sys s).Interprets (sys t) ↔
      t.tier.rank ≤ s.tier.rank ∧ (pointed t = true → pointed s = true) := by
  constructor
  · intro h
    refine ⟨tier_le_of_interprets h, fun ht => ?_⟩
    have hle := tier_le_of_interprets h
    by_contra hs
    have h2 : 2 ≤ t.tier.rank := by
      revert ht; clear h hle; rcases t with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> decide
    rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _
    all_goals first
      | exact hs rfl
      | exact descartes_not_interprets t ht h
      | exact descartesMaydole_not_interprets t ht h
      | exact absurd (h2.trans hle) (by decide)
  · rintro ⟨hle, hp⟩
    have hframe : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
        (X : ∀ k, Interp W ι ((sys s).χ k)), (sys s).Ax W ι R E X →
        FrameClass R E t.tier := fun W ι R E X h =>
      (comparedFrame_iff_class R E t).mp
        ((frame_classification_fourteen s t).mpr hle W ι R E (comparedFrame_of_sys s X h))
    cases ht : pointed t with
    | true =>
      obtain ⟨d, hd⟩ := pointed_defines s (hp ht)
      obtain ⟨b, hb⟩ := pointed_defined t ht (sys s).χ
      exact ⟨fun k => (b k).app d, fun W ι R E X h =>
        hb W ι R E X _ (hd W ι R E X h) (hframe W ι R E X h)⟩
    | false =>
      by_cases hD : t = .base .descartes
      · subst hD
        rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _
        all_goals first
          | exact absurd hle (by decide)
          | exact ⟨fun _ => .prim (), fun _ _ _ _ _ h => h⟩
          | exact ⟨fun _ => .prim (), fun _ _ _ _ _ h => scott_implies_descartes h⟩
          | exact ⟨fun _ => .prim (), fun _ _ _ _ _ h =>
              scott_implies_descartes (LeibnizExt_iff_Scott.mp h)⟩
      · obtain ⟨d, hd⟩ := frame_defined t ht hD (sys s).χ
        exact ⟨d, fun W ι R E X h => hd W ι R E X (hframe W ι R E X h)⟩

/-- The list of the fourteen systems. -/
def allSystems : List ComparedSystem :=
  [.base .anderson, .base .scott, .base .maydole, .base .leibnizCore,
   .base .leibnizExt, .base .descartes, .base .plantinga, .base .spinoza,
   .base .anselm, .base .malcolm, .base .hartshorne, .fitting, .descartesMaydole,
   .leibniz1676]

/-- The list is complete. -/
theorem mem_allSystems (s : ComparedSystem) : s ∈ allSystems := by
  rcases s with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> decide

/-- Of the 196 ordered pairs of systems, exactly eleven satisfy the tier condition
    and not the condition on pointed systems. By `interprets_iff`, these are the pairs
    in which the first system frame-entails the second without interpreting it. -/
theorem eleven_pairs :
    ((allSystems.product allSystems).filter fun p =>
      decide (p.2.tier.rank ≤ p.1.tier.rank) && (pointed p.2 && !pointed p.1)).length
      = 11 := by
  decide

end DefinableTranslations
