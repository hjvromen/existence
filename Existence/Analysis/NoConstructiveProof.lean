import Existence.Analysis.ConstructiveAnalysis

/-!
# Scott's Theorems Have No Proof in Intuitionistic Higher-Order Logic

`ConstructiveAnalysis.lean` shows, inside Lean, that a constructive proof of T1, T2, T3 or
modal collapse from Scott's axioms would give excluded middle from its double negation.
It cannot say that there is no such proof, because the logic there is Lean's own.

In this file the logic is an object. We define the types, terms and proof rules of
intuitionistic higher-order logic with extensionality (Sections 1 and 2), interpret them in
Kripke models with two stages (Section 3), and prove soundness (Section 4). Then we write
Scott's axioms in this logic (Section 5) and give three models in which they are true,
whereas T1, T2, T3 or modal collapse is not (Section 6). So none of these four statements
can be derived (Section 7). As a test of the logic, we derive T2 from the axioms with a
disjunctive form of A1 (Section 8).

The metatheory is classical: we use Lean's classical logic to reason *about* the
intuitionistic logic.
-/

namespace DeepHOL

/-! ## Section 1: Types and Terms -/

/-- Simple types over propositions, worlds and individuals. -/
inductive Ty
  | prop | world | ind
  | arr (a b : Ty)

infixr:60 " ⇒ " => Ty.arr

/-- The type of properties. -/
abbrev Ty.property : Ty := .ind ⇒ .world ⇒ .prop

/-- A context lists the types of the free variables. -/
abbrev Cx := List Ty

/-- Variables, as positions in the context. -/
inductive Var : Cx → Ty → Type
  | z {Γ a} : Var (a :: Γ) a
  | s {Γ a b} : Var Γ a → Var (b :: Γ) a

/-- The three primitive symbols: accessibility, existence and positivity. -/
inductive Sym : Ty → Type
  | R : Sym (.world ⇒ .world ⇒ .prop)
  | E : Sym .property
  | P : Sym (.property ⇒ .world ⇒ .prop)

/-- Well-typed terms. Formulas are the terms of type `prop`. -/
inductive Tm : Cx → Ty → Type
  | var {Γ a} : Var Γ a → Tm Γ a
  | sym {Γ a} : Sym a → Tm Γ a
  | app {Γ a b} : Tm Γ (a ⇒ b) → Tm Γ a → Tm Γ b
  | lam {Γ a b} : Tm (a :: Γ) b → Tm Γ (a ⇒ b)
  | bot {Γ} : Tm Γ .prop
  | and {Γ} : Tm Γ .prop → Tm Γ .prop → Tm Γ .prop
  | or {Γ} : Tm Γ .prop → Tm Γ .prop → Tm Γ .prop
  | imp {Γ} : Tm Γ .prop → Tm Γ .prop → Tm Γ .prop
  | all {Γ} (a : Ty) : Tm (a :: Γ) .prop → Tm Γ .prop
  | ex {Γ} (a : Ty) : Tm (a :: Γ) .prop → Tm Γ .prop
  | eq {Γ a} : Tm Γ a → Tm Γ a → Tm Γ .prop

/-- Formulas. -/
abbrev Fm (Γ : Cx) := Tm Γ .prop

/-- Negation. -/
abbrev Tm.not {Γ} (p : Fm Γ) : Fm Γ := .imp p .bot

/-- Renamings of variables. -/
abbrev Ren (Γ Δ : Cx) := ∀ a, Var Γ a → Var Δ a
/-- Substitutions of terms for variables. -/
abbrev Sub (Γ Δ : Cx) := ∀ a, Var Γ a → Tm Δ a

/-- A renaming under a binder. -/
def Ren.lift {Γ Δ} (ρ : Ren Γ Δ) (b : Ty) : Ren (b :: Γ) (b :: Δ)
  | _, .z => .z
  | _, .s x => .s (ρ _ x)

/-- Apply a renaming to a term. -/
def Tm.ren {Γ a} : Tm Γ a → ∀ {Δ}, Ren Γ Δ → Tm Δ a
  | .var x, _, ρ => .var (ρ _ x)
  | .sym c, _, _ => .sym c
  | .app t s, _, ρ => .app (t.ren ρ) (s.ren ρ)
  | .lam t, _, ρ => .lam (t.ren (ρ.lift _))
  | .bot, _, _ => .bot
  | .and p q, _, ρ => .and (p.ren ρ) (q.ren ρ)
  | .or p q, _, ρ => .or (p.ren ρ) (q.ren ρ)
  | .imp p q, _, ρ => .imp (p.ren ρ) (q.ren ρ)
  | .all a p, _, ρ => .all a (p.ren (ρ.lift _))
  | .ex a p, _, ρ => .ex a (p.ren (ρ.lift _))
  | .eq t s, _, ρ => .eq (t.ren ρ) (s.ren ρ)

/-- Weakening: add an unused variable. -/
def Tm.wk {Γ a} (b : Ty) (t : Tm Γ a) : Tm (b :: Γ) a := t.ren fun _ => .s

/-- A substitution under a binder. -/
def Sub.lift {Γ Δ} (σ : Sub Γ Δ) (b : Ty) : Sub (b :: Γ) (b :: Δ)
  | _, .z => .var .z
  | _, .s x => (σ _ x).wk b

/-- Apply a substitution to a term. -/
def Tm.sub {Γ a} : Tm Γ a → ∀ {Δ}, Sub Γ Δ → Tm Δ a
  | .var x, _, σ => σ _ x
  | .sym c, _, _ => .sym c
  | .app t s, _, σ => .app (t.sub σ) (s.sub σ)
  | .lam t, _, σ => .lam (t.sub (σ.lift _))
  | .bot, _, _ => .bot
  | .and p q, _, σ => .and (p.sub σ) (q.sub σ)
  | .or p q, _, σ => .or (p.sub σ) (q.sub σ)
  | .imp p q, _, σ => .imp (p.sub σ) (q.sub σ)
  | .all a p, _, σ => .all a (p.sub (σ.lift _))
  | .ex a p, _, σ => .ex a (p.sub (σ.lift _))
  | .eq t s, _, σ => .eq (t.sub σ) (s.sub σ)

/-- The substitution of one term for the last variable. -/
def Sub.one {Γ b} (s : Tm Γ b) : Sub (b :: Γ) Γ
  | _, .z => s
  | _, .s x => .var x

/-- `t.inst s` is `t` with `s` for the last variable. -/
def Tm.inst {Γ a b} (t : Tm (b :: Γ) a) (s : Tm Γ b) : Tm Γ a := t.sub (Sub.one s)

/-! ## Section 2: Proof Rules -/

/-- Natural deduction for intuitionistic higher-order logic, with β-conversion and with
    extensionality for functions and for propositions. `Prv Φ p` says that `p` can be
    derived from the assumptions `Φ`. -/
inductive Prv : ∀ {Γ : Cx}, List (Fm Γ) → Fm Γ → Prop
  | hyp {Γ} {Φ : List (Fm Γ)} {p} : p ∈ Φ → Prv Φ p
  | botE {Γ} {Φ : List (Fm Γ)} {p} : Prv Φ .bot → Prv Φ p
  | andI {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ p → Prv Φ q → Prv Φ (.and p q)
  | andE₁ {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ (.and p q) → Prv Φ p
  | andE₂ {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ (.and p q) → Prv Φ q
  | orI₁ {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ p → Prv Φ (.or p q)
  | orI₂ {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ q → Prv Φ (.or p q)
  | orE {Γ} {Φ : List (Fm Γ)} {p q r} :
      Prv Φ (.or p q) → Prv (p :: Φ) r → Prv (q :: Φ) r → Prv Φ r
  | impI {Γ} {Φ : List (Fm Γ)} {p q} : Prv (p :: Φ) q → Prv Φ (.imp p q)
  | impE {Γ} {Φ : List (Fm Γ)} {p q} : Prv Φ (.imp p q) → Prv Φ p → Prv Φ q
  | allI {Γ a} {Φ : List (Fm Γ)} {p : Fm (a :: Γ)} :
      Prv (Φ.map (Tm.wk a)) p → Prv Φ (.all a p)
  | allE {Γ a} {Φ : List (Fm Γ)} {p : Fm (a :: Γ)} (t : Tm Γ a) :
      Prv Φ (.all a p) → Prv Φ (p.inst t)
  | exI {Γ a} {Φ : List (Fm Γ)} {p : Fm (a :: Γ)} (t : Tm Γ a) :
      Prv Φ (p.inst t) → Prv Φ (.ex a p)
  | exE {Γ a} {Φ : List (Fm Γ)} {p : Fm (a :: Γ)} {q : Fm Γ} :
      Prv Φ (.ex a p) → Prv (p :: Φ.map (Tm.wk a)) (q.wk a) → Prv Φ q
  | refl {Γ a} {Φ : List (Fm Γ)} (t : Tm Γ a) : Prv Φ (.eq t t)
  | leibniz {Γ a} {Φ : List (Fm Γ)} {t s : Tm Γ a} (p : Fm (a :: Γ)) :
      Prv Φ (.eq t s) → Prv Φ (p.inst t) → Prv Φ (p.inst s)
  | beta {Γ a b} {Φ : List (Fm Γ)} (t : Tm (a :: Γ) b) (s : Tm Γ a) :
      Prv Φ (.eq (.app (.lam t) s) (t.inst s))
  | funext {Γ a b} {Φ : List (Fm Γ)} {f g : Tm Γ (a ⇒ b)} :
      Prv Φ (.all a (.eq (.app (f.wk a) (.var .z)) (.app (g.wk a) (.var .z)))) →
      Prv Φ (.eq f g)
  | propext {Γ} {Φ : List (Fm Γ)} {p q : Fm Γ} :
      Prv Φ (.imp p q) → Prv Φ (.imp q p) → Prv Φ (.eq p q)

/-! ## Section 3: Kripke Models with Two Stages

An object consists of the elements at the first stage, the elements at the second stage,
and a function that says what becomes of the former at the second stage. -/

/-- A set that develops over two stages. -/
structure Obj where
  /-- the elements at the first stage -/
  A : Type
  /-- the elements at the second stage -/
  B : Type
  /-- from the first stage to the second -/
  r : A → B

/-- A function between two such sets: a function at each stage, which agree. -/
structure Hom (X Y : Obj) where
  f : X.A → Y.A
  g : X.B → Y.B
  nat : ∀ x, Y.r (f x) = g (X.r x)

/-- A proposition at the first stage: whether it is true now, and whether it is true at the
    second stage. What is true now remains true. -/
structure Om where
  now : Prop
  later : Prop
  mono : now → later

/-- The propositions. At the second stage they are classical. -/
def Omega : Obj := ⟨Om, Prop, Om.later⟩

/-- Function spaces. A function at the first stage also says what it does at the second. -/
def Exp (X Y : Obj) : Obj := ⟨Hom X Y, X.B → Y.B, Hom.g⟩

/-- Pairs. -/
def Pair (X Y : Obj) : Obj := ⟨X.A × Y.A, X.B × Y.B, fun x => (X.r x.1, Y.r x.2)⟩

/-- One element at each stage. -/
def One : Obj := ⟨Unit, Unit, id⟩

namespace Hom
variable {X Y Z A B : Obj}

/-- Composition. -/
def comp (h : Hom Y Z) (k : Hom X Y) : Hom X Z :=
  ⟨fun x => h.f (k.f x), fun x => h.g (k.g x), fun x => by rw [h.nat, k.nat]⟩
def fst : Hom (Pair X Y) X := ⟨Prod.fst, Prod.fst, fun _ => rfl⟩
def snd : Hom (Pair X Y) Y := ⟨Prod.snd, Prod.snd, fun _ => rfl⟩
def pair (h : Hom X Y) (k : Hom X Z) : Hom X (Pair Y Z) :=
  ⟨fun x => (h.f x, k.f x), fun x => (h.g x, k.g x), fun x => Prod.ext (h.nat x) (k.nat x)⟩
/-- The global element given by an element at the first stage. -/
def const (y : Y.A) : Hom X Y := ⟨fun _ => y, fun _ => Y.r y, fun _ => rfl⟩
def lam (t : Hom (Pair X A) B) : Hom X (Exp A B) :=
  ⟨fun x => ⟨fun a => t.f (x, a), fun b => t.g (X.r x, b), fun a => t.nat (x, a)⟩,
   fun x b => t.g (x, b), fun _ => rfl⟩
def app (t : Hom X (Exp A B)) (s : Hom X A) : Hom X B :=
  ⟨fun x => (t.f x).f (s.f x), fun x => t.g x (s.g x), fun x => by
    rw [(t.f x).nat, s.nat]; exact congrFun (t.nat x) _⟩
def bot : Hom X Omega := ⟨fun _ => ⟨False, False, id⟩, fun _ => False, fun _ => rfl⟩

theorem up (t : Hom X Omega) (x : X.A) (h : (t.f x).now) : t.g (X.r x) :=
  (iff_of_eq (t.nat x)).mp ((t.f x).mono h)

def and (t s : Hom X Omega) : Hom X Omega :=
  ⟨fun x => ⟨(t.f x).now ∧ (s.f x).now, t.g (X.r x) ∧ s.g (X.r x),
    fun h => ⟨t.up x h.1, s.up x h.2⟩⟩, fun x => t.g x ∧ s.g x, fun _ => rfl⟩
def or (t s : Hom X Omega) : Hom X Omega :=
  ⟨fun x => ⟨(t.f x).now ∨ (s.f x).now, t.g (X.r x) ∨ s.g (X.r x),
    fun h => h.imp (t.up x) (s.up x)⟩, fun x => t.g x ∨ s.g x, fun _ => rfl⟩
/-- An implication is true now if it is preserved at both stages. -/
def imp (t s : Hom X Omega) : Hom X Omega :=
  ⟨fun x => ⟨((t.f x).now → (s.f x).now) ∧ (t.g (X.r x) → s.g (X.r x)),
    t.g (X.r x) → s.g (X.r x), And.right⟩, fun x => t.g x → s.g x, fun _ => rfl⟩
/-- A universal statement is true now if it is true of all elements at both stages. -/
def all (t : Hom (Pair X A) Omega) : Hom X Omega :=
  ⟨fun x => ⟨(∀ a, (t.f (x, a)).now) ∧ ∀ b, t.g (X.r x, b), ∀ b, t.g (X.r x, b),
    And.right⟩, fun x => ∀ b, t.g (x, b), fun _ => rfl⟩
/-- An existential statement is true now if there is an example now. -/
def ex (t : Hom (Pair X A) Omega) : Hom X Omega :=
  ⟨fun x => ⟨∃ a, (t.f (x, a)).now, ∃ b, t.g (X.r x, b),
    fun ⟨a, h⟩ => ⟨A.r a, t.up (x, a) h⟩⟩, fun x => ∃ b, t.g (x, b), fun _ => rfl⟩
def eq (t s : Hom X A) : Hom X Omega :=
  ⟨fun x => ⟨t.f x = s.f x, t.g (X.r x) = s.g (X.r x),
    fun h => by rw [← t.nat, ← s.nat, h]⟩, fun x => t.g x = s.g x, fun _ => rfl⟩

theorem ext' {h k : Hom X Y} (hf : ∀ x, h.f x = k.f x) (hg : ∀ x, h.g x = k.g x) :
    h = k := by
  cases h; cases k; congr
  · exact _root_.funext hf
  · exact _root_.funext hg

end Hom

theorem Om.ext' {p q : Om} (h : p.now ↔ q.now) (k : p.later ↔ q.later) : p = q := by
  cases p; cases q; congr
  · exact _root_.propext h
  · exact _root_.propext k

/-- The interpretation of the types. -/
def Ty.den (W I : Obj) : Ty → Obj
  | .prop => Omega
  | .world => W
  | .ind => I
  | .arr a b => Exp (a.den W I) (b.den W I)

/-- A Kripke model with two stages: worlds, individuals, and the primitive symbols. -/
structure Model where
  W : Obj
  I : Obj
  R : (Ty.den W I (.world ⇒ .world ⇒ .prop)).A
  E : (Ty.den W I .property).A
  P : (Ty.den W I (.property ⇒ .world ⇒ .prop)).A

variable (M : Model)

abbrev Model.ty (a : Ty) : Obj := a.den M.W M.I

/-- The interpretation of the contexts. -/
def Model.cx : Cx → Obj
  | [] => One
  | a :: Γ => Pair (Model.cx Γ) (M.ty a)

def Var.den : ∀ {Γ a}, Var Γ a → Hom (M.cx Γ) (M.ty a)
  | _, _, .z => Hom.snd
  | _, _, .s x => (Var.den x).comp Hom.fst

def Sym.den : ∀ {a}, Sym a → (M.ty a).A
  | _, .R => M.R
  | _, .E => M.E
  | _, .P => M.P

/-- The interpretation of the terms. -/
def Tm.den : ∀ {Γ a}, Tm Γ a → Hom (M.cx Γ) (M.ty a)
  | _, _, .var x => x.den M
  | _, _, .sym c => Hom.const (c.den M)
  | _, _, .app t s => (Tm.den t).app (Tm.den s)
  | _, _, .lam t => (Tm.den t).lam
  | _, _, .bot => Hom.bot
  | _, _, .and p q => (Tm.den p).and (Tm.den q)
  | _, _, .or p q => (Tm.den p).or (Tm.den q)
  | _, _, .imp p q => (Tm.den p).imp (Tm.den q)
  | _, _, .all _ p => (Tm.den p).all
  | _, _, .ex _ p => (Tm.den p).ex
  | _, _, .eq t s => (Tm.den t).eq (Tm.den s)

/-! ## Section 4: Soundness -/

namespace Hom
variable {X Y A B : Obj} (h : Hom X Y)

/-- `h` under a binder. -/
def lift (A : Obj) : Hom (Pair X A) (Pair Y A) := (h.comp fst).pair snd

theorem const_comp (y : B.A) : (const y : Hom Y B).comp h = const y := rfl
theorem app_comp (t : Hom Y (Exp A B)) (s : Hom Y A) :
    (t.app s).comp h = (t.comp h).app (s.comp h) := rfl
theorem lam_comp (t : Hom (Pair Y A) B) : t.lam.comp h = (t.comp (h.lift A)).lam :=
  ext' (fun x => ext' (fun _ => rfl) (fun b => congrArg (fun y => t.g (y, b)) (h.nat x)))
    (fun _ => rfl)
theorem bot_comp : (bot : Hom Y Omega).comp h = bot := rfl
theorem and_comp (t s : Hom Y Omega) : (t.and s).comp h = (t.comp h).and (s.comp h) :=
  ext' (fun x => Om.ext' Iff.rfl
    (iff_of_eq (congrArg (fun y => t.g y ∧ s.g y) (h.nat x)))) (fun _ => rfl)
theorem or_comp (t s : Hom Y Omega) : (t.or s).comp h = (t.comp h).or (s.comp h) :=
  ext' (fun x => Om.ext' Iff.rfl
    (iff_of_eq (congrArg (fun y => t.g y ∨ s.g y) (h.nat x)))) (fun _ => rfl)
theorem imp_comp (t s : Hom Y Omega) : (t.imp s).comp h = (t.comp h).imp (s.comp h) :=
  ext' (fun x => Om.ext'
    (and_congr_right' (iff_of_eq (congrArg (fun y => t.g y → s.g y) (h.nat x))))
    (iff_of_eq (congrArg (fun y => t.g y → s.g y) (h.nat x)))) (fun _ => rfl)
theorem all_comp (t : Hom (Pair Y A) Omega) :
    t.all.comp h = (t.comp (h.lift A)).all :=
  ext' (fun x => Om.ext'
    (and_congr_right' (iff_of_eq (congrArg (fun y => ∀ b, t.g (y, b)) (h.nat x))))
    (iff_of_eq (congrArg (fun y => ∀ b, t.g (y, b)) (h.nat x)))) (fun _ => rfl)
theorem ex_comp (t : Hom (Pair Y A) Omega) :
    t.ex.comp h = (t.comp (h.lift A)).ex :=
  ext' (fun x => Om.ext' Iff.rfl
    (iff_of_eq (congrArg (fun y => ∃ b, t.g (y, b)) (h.nat x)))) (fun _ => rfl)
theorem eq_comp (t s : Hom Y A) : (t.eq s).comp h = (t.comp h).eq (s.comp h) :=
  ext' (fun x => Om.ext' Iff.rfl
    (iff_of_eq (congrArg (fun y => t.g y = s.g y) (h.nat x)))) (fun _ => rfl)

end Hom

/-- Renaming a term composes its interpretation with that of the renaming. -/
theorem Tm.den_ren {Γ a} (t : Tm Γ a) : ∀ {Δ} (ρ : Ren Γ Δ) (h : Hom (M.cx Δ) (M.cx Γ)),
    (∀ a (x : Var Γ a), (ρ a x).den M = (x.den M).comp h) →
    (t.ren ρ).den M = (t.den M).comp h := by
  have lft : ∀ {Γ Δ} (ρ : Ren Γ Δ) (h : Hom (M.cx Δ) (M.cx Γ)) (b : Ty),
      (∀ a (x : Var Γ a), (ρ a x).den M = (x.den M).comp h) →
      ∀ a (x : Var (b :: Γ) a), (ρ.lift b a x).den M = (x.den M).comp (h.lift (M.ty b)) := by
    intro Γ Δ ρ h b H a x
    cases x with
    | z => rfl
    | s x => exact congrArg (fun k => Hom.comp k Hom.fst) (H _ x)
  induction t with
  | var x => intro Δ ρ h H; exact H _ x
  | sym c => intro Δ ρ h H; rfl
  | app t s iht ihs => intro Δ ρ h H; exact congr (congrArg Hom.app (iht ρ h H)) (ihs ρ h H)
  | lam t ih =>
    intro Δ ρ h H; exact (congrArg Hom.lam (ih _ _ (lft ρ h _ H))).trans (Hom.lam_comp h _).symm
  | bot => intro Δ ρ h H; rfl
  | and t s iht ihs =>
    intro Δ ρ h H
    exact (congr (congrArg Hom.and (iht ρ h H)) (ihs ρ h H)).trans (Hom.and_comp h _ _).symm
  | or t s iht ihs =>
    intro Δ ρ h H
    exact (congr (congrArg Hom.or (iht ρ h H)) (ihs ρ h H)).trans (Hom.or_comp h _ _).symm
  | imp t s iht ihs =>
    intro Δ ρ h H
    exact (congr (congrArg Hom.imp (iht ρ h H)) (ihs ρ h H)).trans (Hom.imp_comp h _ _).symm
  | all a t ih =>
    intro Δ ρ h H; exact (congrArg Hom.all (ih _ _ (lft ρ h _ H))).trans (Hom.all_comp h _).symm
  | ex a t ih =>
    intro Δ ρ h H; exact (congrArg Hom.ex (ih _ _ (lft ρ h _ H))).trans (Hom.ex_comp h _).symm
  | eq t s iht ihs =>
    intro Δ ρ h H
    exact (congr (congrArg Hom.eq (iht ρ h H)) (ihs ρ h H)).trans (Hom.eq_comp h _ _).symm

theorem Tm.den_wk {Γ a} (b : Ty) (t : Tm Γ a) :
    (t.wk b).den M = (t.den M).comp (Hom.fst (X := M.cx Γ) (Y := M.ty b)) :=
  t.den_ren M (Δ := b :: Γ) _ (Hom.fst (X := M.cx Γ) (Y := M.ty b)) fun _ _ => rfl

/-- Substitution in a term composes its interpretation with that of the substitution. -/
theorem Tm.den_sub {Γ a} (t : Tm Γ a) : ∀ {Δ} (σ : Sub Γ Δ) (h : Hom (M.cx Δ) (M.cx Γ)),
    (∀ a (x : Var Γ a), (σ a x).den M = (x.den M).comp h) →
    (t.sub σ).den M = (t.den M).comp h := by
  have lft : ∀ {Γ Δ} (σ : Sub Γ Δ) (h : Hom (M.cx Δ) (M.cx Γ)) (b : Ty),
      (∀ a (x : Var Γ a), (σ a x).den M = (x.den M).comp h) →
      ∀ a (x : Var (b :: Γ) a), (σ.lift b a x).den M = (x.den M).comp (h.lift (M.ty b)) := by
    intro Γ Δ σ h b H a x
    cases x with
    | z => rfl
    | s x => exact ((σ _ x).den_wk M b).trans (congrArg (fun k => Hom.comp k Hom.fst) (H _ x))
  induction t with
  | var x => intro Δ σ h H; exact H _ x
  | sym c => intro Δ σ h H; rfl
  | app t s iht ihs => intro Δ σ h H; exact congr (congrArg Hom.app (iht σ h H)) (ihs σ h H)
  | lam t ih =>
    intro Δ σ h H; exact (congrArg Hom.lam (ih _ _ (lft σ h _ H))).trans (Hom.lam_comp h _).symm
  | bot => intro Δ σ h H; rfl
  | and t s iht ihs =>
    intro Δ σ h H
    exact (congr (congrArg Hom.and (iht σ h H)) (ihs σ h H)).trans (Hom.and_comp h _ _).symm
  | or t s iht ihs =>
    intro Δ σ h H
    exact (congr (congrArg Hom.or (iht σ h H)) (ihs σ h H)).trans (Hom.or_comp h _ _).symm
  | imp t s iht ihs =>
    intro Δ σ h H
    exact (congr (congrArg Hom.imp (iht σ h H)) (ihs σ h H)).trans (Hom.imp_comp h _ _).symm
  | all a t ih =>
    intro Δ σ h H; exact (congrArg Hom.all (ih _ _ (lft σ h _ H))).trans (Hom.all_comp h _).symm
  | ex a t ih =>
    intro Δ σ h H; exact (congrArg Hom.ex (ih _ _ (lft σ h _ H))).trans (Hom.ex_comp h _).symm
  | eq t s iht ihs =>
    intro Δ σ h H
    exact (congr (congrArg Hom.eq (iht σ h H)) (ihs σ h H)).trans (Hom.eq_comp h _ _).symm

/-- The identity. -/
def Hom.id (X : Obj) : Hom X X := ⟨fun x => x, fun x => x, fun _ => rfl⟩

theorem Tm.den_inst {Γ a b} (t : Tm (b :: Γ) a) (s : Tm Γ b) :
    (t.inst s).den M = (t.den M).comp ((Hom.id _).pair (s.den M)) :=
  t.den_sub M _ _ fun _ x => by cases x <;> rfl

/-- A formula is true at the first stage, for given values of the variables. -/
def Now {Γ} (p : Fm Γ) (x : (M.cx Γ).A) : Prop := ((p.den M).f x).now
/-- A formula is true at the second stage, for given values of the variables. -/
def Later {Γ} (p : Fm Γ) (y : (M.cx Γ).B) : Prop := (p.den M).g y

theorem now_later {Γ} {p : Fm Γ} {x : (M.cx Γ).A} (h : Now M p x) :
    Later M p ((M.cx Γ).r x) := (p.den M).up x h

theorem now_wk {Γ a} {p : Fm Γ} {x : (M.cx Γ).A} {c : (M.ty a).A} :
    Now M (p.wk a) (x, c) ↔ Now M p x := by unfold Now; rw [p.den_wk M a]; rfl
theorem later_wk {Γ a} {p : Fm Γ} {y : (M.cx Γ).B} {c : (M.ty a).B} :
    Later M (p.wk a) (y, c) ↔ Later M p y := by unfold Later; rw [p.den_wk M a]; rfl
theorem now_inst {Γ a} {p : Fm (a :: Γ)} {t : Tm Γ a} {x : (M.cx Γ).A} :
    Now M (p.inst t) x ↔ Now M p (x, (t.den M).f x) := by
  unfold Now; rw [p.den_inst M t]; rfl
theorem later_inst {Γ a} {p : Fm (a :: Γ)} {t : Tm Γ a} {y : (M.cx Γ).B} :
    Later M (p.inst t) y ↔ Later M p (y, (t.den M).g y) := by
  unfold Later; rw [p.den_inst M t]; rfl

/-- **Soundness at the second stage.** -/
theorem sound_later {Γ} {Φ : List (Fm Γ)} {p : Fm Γ} (h : Prv Φ p) :
    ∀ y, (∀ q ∈ Φ, Later M q y) → Later M p y := by
  induction h with
  | hyp hp => exact fun y H => H _ hp
  | botE _ ih => exact fun y H => (ih y H).elim
  | andI _ _ ih₁ ih₂ => exact fun y H => ⟨ih₁ y H, ih₂ y H⟩
  | andE₁ _ ih => exact fun y H => (ih y H).1
  | andE₂ _ ih => exact fun y H => (ih y H).2
  | orI₁ _ ih => exact fun y H => Or.inl (ih y H)
  | orI₂ _ ih => exact fun y H => Or.inr (ih y H)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact fun y H => (ih y H).elim (fun k => ih₁ y (List.forall_mem_cons.2 ⟨k, H⟩))
      (fun k => ih₂ y (List.forall_mem_cons.2 ⟨k, H⟩))
  | impI _ ih => exact fun y H k => ih y (List.forall_mem_cons.2 ⟨k, H⟩)
  | impE _ _ ih₁ ih₂ => exact fun y H => ih₁ y H (ih₂ y H)
  | allI _ ih =>
    exact fun y H c => ih (y, c) (List.forall_mem_map.2 fun q hq => (later_wk M).2 (H q hq))
  | allE t _ ih => exact fun y H => (later_inst M).2 (ih y H _)
  | exI t _ ih => exact fun y H => ⟨_, (later_inst M).1 (ih y H)⟩
  | exE _ _ ih₁ ih₂ =>
    intro y H
    obtain ⟨c, hc⟩ := ih₁ y H
    exact (later_wk M).1 (ih₂ (y, c) (List.forall_mem_cons.2
      ⟨hc, List.forall_mem_map.2 fun q hq => (later_wk M).2 (H q hq)⟩))
  | refl t => exact fun y _ => rfl
  | leibniz p _ _ ih₁ ih₂ =>
    intro y H
    have e := ih₁ y H
    have k := (later_inst M).1 (ih₂ y H)
    exact (later_inst M).2 (e ▸ k)
  | beta t s =>
    intro y _
    show _ = ((t.inst s).den M).g y
    rw [t.den_inst M s]; rfl
  | @funext Γ a b Φ f g _ ih =>
    intro y H
    refine _root_.funext fun c => ?_
    have k : ((f.wk a).den M).g (y, c) c = ((g.wk a).den M).g (y, c) c := ih y H c
    rw [f.den_wk M a, g.den_wk M a] at k
    exact k
  | propext _ _ ih₁ ih₂ => exact fun y H => _root_.propext ⟨ih₁ y H, ih₂ y H⟩

/-- **Soundness at the first stage.** -/
theorem sound_now {Γ} {Φ : List (Fm Γ)} {p : Fm Γ} (h : Prv Φ p) :
    ∀ x, (∀ q ∈ Φ, Now M q x) → Now M p x := by
  have up : ∀ {Γ} {Φ : List (Fm Γ)} {x : (M.cx Γ).A}, (∀ q ∈ Φ, Now M q x) →
      ∀ q ∈ Φ, Later M q ((M.cx Γ).r x) := fun H q hq => now_later M (H q hq)
  induction h with
  | hyp hp => exact fun x H => H _ hp
  | botE _ ih => exact fun x H => (ih x H).elim
  | andI _ _ ih₁ ih₂ => exact fun x H => ⟨ih₁ x H, ih₂ x H⟩
  | andE₁ _ ih => exact fun x H => (ih x H).1
  | andE₂ _ ih => exact fun x H => (ih x H).2
  | orI₁ _ ih => exact fun x H => Or.inl (ih x H)
  | orI₂ _ ih => exact fun x H => Or.inr (ih x H)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact fun x H => (ih x H).elim (fun k => ih₁ x (List.forall_mem_cons.2 ⟨k, H⟩))
      (fun k => ih₂ x (List.forall_mem_cons.2 ⟨k, H⟩))
  | impI h ih =>
    exact fun x H => ⟨fun k => ih x (List.forall_mem_cons.2 ⟨k, H⟩),
      fun k => sound_later M h _ (List.forall_mem_cons.2 ⟨k, up H⟩)⟩
  | impE _ _ ih₁ ih₂ => exact fun x H => (ih₁ x H).1 (ih₂ x H)
  | allI h ih =>
    exact fun x H => ⟨fun c => ih (x, c)
        (List.forall_mem_map.2 fun q hq => (now_wk M).2 (H q hq)),
      fun c => sound_later M h (_, c)
        (List.forall_mem_map.2 fun q hq => (later_wk M).2 (up H q hq))⟩
  | allE t _ ih => exact fun x H => (now_inst M).2 ((ih x H).1 _)
  | exI t _ ih => exact fun x H => ⟨_, (now_inst M).1 (ih x H)⟩
  | exE _ _ ih₁ ih₂ =>
    intro x H
    obtain ⟨c, hc⟩ := ih₁ x H
    exact (now_wk M).1 (ih₂ (x, c) (List.forall_mem_cons.2
      ⟨hc, List.forall_mem_map.2 fun q hq => (now_wk M).2 (H q hq)⟩))
  | refl t => exact fun x _ => rfl
  | leibniz p _ _ ih₁ ih₂ =>
    intro x H
    have e := ih₁ x H
    have k := (now_inst M).1 (ih₂ x H)
    exact (now_inst M).2 (e ▸ k)
  | beta t s =>
    intro x _
    show _ = ((t.inst s).den M).f x
    rw [t.den_inst M s]; rfl
  | @funext Γ a b Φ f g h ih =>
    intro x H
    have k := ih x H
    refine Hom.ext' (fun c => ?_) (fun c => ?_)
    · have k : (((f.wk a).den M).f (x, c)).f c = (((g.wk a).den M).f (x, c)).f c := k.1 c
      rw [f.den_wk M a, g.den_wk M a] at k
      exact k
    · have k : ((f.wk a).den M).g (_, c) c = ((g.wk a).den M).g (_, c) c := k.2 c
      rw [f.den_wk M a, g.den_wk M a] at k
      have hf := congrFun ((f.den M).nat x) c
      have hg := congrFun ((g.den M).nat x) c
      exact hf.trans (k.trans hg.symm)
  | @propext Γ Φ p q _ _ ih₁ ih₂ =>
    intro x H
    refine Om.ext' ⟨(ih₁ x H).1, (ih₂ x H).1⟩ ?_
    have hp : ((p.den M).f x).later = _ := (p.den M).nat x
    have hq : ((q.den M).f x).later = _ := (q.den M).nat x
    rw [hp, hq]
    exact ⟨(ih₁ x H).2, (ih₂ x H).2⟩

/-! ## Section 5: Scott's Axioms as Formulas

Variables are positions in the context, counted from the innermost binder. The comments
name the variables, with the innermost one first. -/

section Formulas
variable {Γ : Cx}

abbrev v0 {a} : Tm (a :: Γ) a := .var .z
abbrev v1 {a b} : Tm (b :: a :: Γ) a := .var (.s .z)
abbrev v2 {a b c} : Tm (c :: b :: a :: Γ) a := .var (.s (.s .z))
abbrev v3 {a b c d} : Tm (d :: c :: b :: a :: Γ) a := .var (.s (.s (.s .z)))
abbrev v4 {a b c d e} : Tm (e :: d :: c :: b :: a :: Γ) a := .var (.s (.s (.s (.s .z))))
abbrev v5 {a b c d e f} : Tm (f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.s (.s (.s (.s (.s .z)))))

/-- `R w v` -/
abbrev Acc (w v : Tm Γ .world) : Fm Γ := .app (.app (.sym .R) w) v
/-- `E x w` -/
abbrev Ext (x : Tm Γ .ind) (w : Tm Γ .world) : Fm Γ := .app (.app (.sym .E) x) w
/-- `P φ w` -/
abbrev Pos (φ : Tm Γ .property) (w : Tm Γ .world) : Fm Γ := .app (.app (.sym .P) φ) w
/-- `φ x w` -/
abbrev Has (φ : Tm Γ .property) (x : Tm Γ .ind) (w : Tm Γ .world) : Fm Γ :=
  .app (.app φ x) w

/-- `λ x w. ∀ φ. P φ w → φ x w` -/
def god : Tm Γ .property :=
  .lam (.lam (.all .property /- φ w x -/ (.imp (Pos v0 v1) (Has v0 v2 v1))))

/-- `λ x w. ¬ φ x w`, where `φ` is the last variable. -/
def negLast : Tm (.property :: Γ) .property :=
  .lam (.lam /- w x φ -/ (.not (Has v2 v1 v0)))

/-- `λ φ x w. φ x w ∧ ∀ ψ. ψ x w → ∀ v. R w v → ∀ y. E y v → φ y v → ψ y v` -/
def ess : Tm Γ (.property ⇒ .property) :=
  .lam (.lam (.lam /- w x φ -/ (.and (Has v2 v1 v0)
    (.all .property /- ψ w x φ -/ (.imp (Has v0 v2 v1)
      (.all .world /- v ψ w x φ -/ (.imp (Acc v2 v0)
        (.all .ind /- y v ψ w x φ -/ (.imp (Ext v0 v1)
          (.imp (Has v5 v0 v1) (Has v2 v0 v1)))))))))))

/-- `λ x w. ∀ φ. ess φ x w → ∀ v. R w v → ∃ y. E y v ∧ φ y v` -/
def necEx : Tm Γ .property :=
  .lam (.lam (.all .property /- φ w x -/ (.imp (Has (.app ess v0) v2 v1)
    (.all .world /- v φ w x -/ (.imp (Acc v2 v0)
      (.ex .ind /- y v φ w x -/ (.and (Ext v0 v1) (Has v2 v0 v1))))))))

end Formulas

/-- `∀ w. R w w` -/
def fRefl : Fm [] := .all .world (Acc v0 v0)
/-- `∀ w v. R w v → R v w` -/
def fSymm : Fm [] := .all .world (.all .world /- v w -/ (.imp (Acc v1 v0) (Acc v0 v1)))
/-- `∀ w v u. R w v → R v u → R w u` -/
def fTrans : Fm [] := .all .world (.all .world (.all .world /- u v w -/
  (.imp (Acc v2 v1) (.imp (Acc v1 v0) (Acc v2 v0)))))
/-- A1: `∀ w φ. ¬ P φ w ↔ P (¬φ) w` -/
def fA1 : Fm [] := .all .world (.all .property /- φ w -/
  (.and (.imp (.not (Pos v0 v1)) (Pos negLast v1)) (.imp (Pos negLast v1) (.not (Pos v0 v1)))))
/-- A1 as an exclusive disjunction: `∀ w φ. (P φ w ∨ P (¬φ) w) ∧ ¬ (P φ w ∧ P (¬φ) w)` -/
def fA1or : Fm [] := .all .world (.all .property /- φ w -/
  (.and (.or (Pos v0 v1) (Pos negLast v1)) (.not (.and (Pos v0 v1) (Pos negLast v1)))))
/-- A2: `∀ w φ ψ. P φ w → (∀ v. R w v → ∀ y. E y v → φ y v → ψ y v) → P ψ w` -/
def fA2 : Fm [] := .all .world (.all .property (.all .property /- ψ φ w -/
  (.imp (Pos v1 v2) (.imp
    (.all .world /- v ψ φ w -/ (.imp (Acc v3 v0) (.all .ind /- y v ψ φ w -/
      (.imp (Ext v0 v1) (.imp (Has v3 v0 v1) (Has v2 v0 v1))))))
    (Pos v0 v2)))))
/-- A3: `∀ w. P god w` -/
def fA3 : Fm [] := .all .world (Pos god v0)
/-- A4: `∀ w φ. P φ w → ∀ v. R w v → P φ v` -/
def fA4 : Fm [] := .all .world (.all .property /- φ w -/ (.imp (Pos v0 v1)
  (.all .world /- v φ w -/ (.imp (Acc v2 v0) (Pos v1 v0)))))
/-- A5: `∀ w. P necEx w` -/
def fA5 : Fm [] := .all .world (Pos necEx v0)

/-- T1: `∀ w φ. P φ w → ∃ v. R w v ∧ ∃ x. E x v ∧ φ x v` -/
def fT1 : Fm [] := .all .world (.all .property /- φ w -/ (.imp (Pos v0 v1)
  (.ex .world /- v φ w -/ (.and (Acc v2 v0) (.ex .ind /- x v φ w -/
    (.and (Ext v0 v1) (Has v2 v0 v1)))))))
/-- T2: `∀ w x. god x w → ess god x w` -/
def fT2 : Fm [] := .all .world (.all .ind /- x w -/
  (.imp (Has god v0 v1) (Has (.app ess god) v0 v1)))
/-- T3: `∀ w v. R w v → ∃ x. E x v ∧ god x v` -/
def fT3 : Fm [] := .all .world (.all .world /- v w -/ (.imp (Acc v1 v0)
  (.ex .ind /- x v w -/ (.and (Ext v0 v1) (Has god v0 v1)))))
/-- Modal collapse: `∀ p w v. R w v → p w → p v` -/
def fMC : Fm [] := .all (.world ⇒ .prop) (.all .world (.all .world /- v w p -/
  (.imp (Acc v1 v0) (.imp (.app v2 v1) (.app v2 v0)))))

/-- Scott's axioms, with the conditions on accessibility for S5. -/
def scott : List (Fm []) := [fRefl, fSymm, fTrans, fA1, fA2, fA3, fA4, fA5]
/-- The same with the disjunctive form of A1. -/
def scottOr : List (Fm []) := [fRefl, fSymm, fTrans, fA1or, fA2, fA3, fA4, fA5]

/-- Excluded middle: `∀ p. p ∨ ¬p` -/
def fEM : Fm [] := .all .prop (.or v0 (.not v0))
/-- Weak excluded middle: `∀ p. ¬p ∨ ¬¬p` -/
def fWEM : Fm [] := .all .prop (.or (.not v0) (.not (.not v0)))

/-! ### The formulas say what they should

In ordinary set-theoretic semantics, the formulas are true if and only if `ScottAxioms`,
and the statements T1, T2, T3 and modal collapse as we have formalised them elsewhere,
are true. -/

section Standard
variable (W I : Type)

/-- The ordinary interpretation of the types. -/
def Ty.std : Ty → Type
  | .prop => Prop
  | .world => W
  | .ind => I
  | .arr a b => a.std → b.std

/-- Values for the variables. -/
def Env (Γ : Cx) := ∀ a, Var Γ a → a.std W I

variable {W I}
def Env.cons {Γ b} (e : Env W I Γ) (c : b.std W I) : Env W I (b :: Γ)
  | _, .z => c
  | _, .s x => e _ x

variable (R : W → W → Prop) (E : I → W → Prop) (P : (I → W → Prop) → W → Prop)

/-- The ordinary interpretation of the terms. -/
def Tm.std : ∀ {Γ a}, Tm Γ a → Env W I Γ → a.std W I
  | _, _, .var x, e => e _ x
  | _, _, .sym .R, _ => R
  | _, _, .sym .E, _ => E
  | _, _, .sym .P, _ => P
  | _, _, .app t s, e => t.std e (s.std e)
  | _, _, .lam t, e => fun c => t.std (e.cons c)
  | _, _, .bot, _ => False
  | _, _, .and p q, e => p.std e ∧ q.std e
  | _, _, .or p q, e => p.std e ∨ q.std e
  | _, _, .imp p q, e => p.std e → q.std e
  | _, _, .all _ p, e => ∀ c, p.std (e.cons c)
  | _, _, .ex _ p, e => ∃ c, p.std (e.cons c)
  | _, _, .eq t s, e => t.std e = s.std e

theorem scott_std (e : Env W I []) :
    (∀ p ∈ scott, p.std R E P e) ↔ ScottAxioms W I R E P := by
  constructor
  · intro h
    simp only [scott, List.forall_mem_cons] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := h
    exact ⟨h1, h2, h3, fun w φ => ⟨(h4 w φ).1, (h4 w φ).2⟩, h5, h6, h7, h8⟩
  · intro S
    simp only [scott, List.forall_mem_cons]
    exact ⟨S.R_refl, S.R_symm, S.R_trans, fun w φ => ⟨(S.A1 w φ).1, (S.A1 w φ).2⟩, S.A2,
      S.A3, S.A4, S.A5, fun _ h => nomatch h⟩

theorem A1or_std (e : Env W I []) : fA1or.std R E P e ↔ A1Disjunctive P := Iff.rfl

theorem T1_std (e : Env W I []) : fT1.std R E P e ↔
    ∀ w φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := Iff.rfl

theorem T2_std (e : Env W I []) : fT2.std R E P e ↔
    ∀ w x, Godlike P x w → Essence R E (Godlike P) x w := Iff.rfl

theorem T3_std (e : Env W I []) : fT3.std R E P e ↔
    ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v := Iff.rfl

theorem collapse_std (e : Env W I []) : fMC.std R E P e ↔
    ∀ (p : W → Prop) w v, R w v → p w → p v := Iff.rfl

end Standard

/-! ## Section 6: Three Models

In each model there is one world and one individual at the second stage. At the first
stage, either the individual does not exist yet, or there are two individuals or two
worlds, which become identical at the second stage. -/

/-- The elements of `A` at the first stage, which all become one at the second. -/
def Merge (A : Type) : Obj := ⟨A, Unit, fun _ => ()⟩

/-- What is true at both stages. -/
def Om.top : Om := ⟨True, True, id⟩
/-- What is true at the second stage only. -/
def Om.mid : Om := ⟨False, True, False.elim⟩

/-- Every world has access to every world. -/
def total (W : Obj) : (Exp W (Exp W Omega)).A :=
  (Hom.const (X := Pair W W) (Y := Omega) .top).lam

/-- A property with the same value for all individuals and worlds. -/
def constProp (I W : Obj) (p : Om) : (Exp I (Exp W Omega)).A :=
  (Hom.const (X := Pair I W) (Y := Omega) p).lam

/-- A property is positive if it is impossible that the only individual lacks it. -/
def posNN (W : Obj) : (Exp (Exp (Merge Unit) (Exp W Omega)) (Exp W Omega)).A :=
  ((((Hom.fst.app (Hom.const (Y := Merge Unit) ())).app Hom.snd).imp Hom.bot).imp
    Hom.bot).lam

/-- A property is positive if every individual has it. -/
def posAll (I W : Obj) : (Exp (Exp I (Exp W Omega)) (Exp W Omega)).A :=
  (Hom.all (A := I)
    (((Hom.fst.comp Hom.fst).app Hom.snd).app (Hom.snd.comp Hom.fst))).lam

/-- One individual, whose existence is `p`; the worlds are the elements of `A`, which
    become one at the second stage. -/
def modelN (A : Type) (p : Om) : Model :=
  ⟨Merge A, Merge Unit, total _, constProp _ _ p, posNN _⟩

/-- The model for T1 and T3: the individual exists at the second stage only. -/
def modelE : Model := modelN Unit .mid
/-- The model for modal collapse: two worlds that become identical. -/
def modelW : Model := modelN Bool .top
/-- The model for T2: two individuals that become identical. -/
def modelI : Model :=
  ⟨Merge Unit, Merge Bool, total _, constProp _ _ .top, posAll _ _⟩

/-! ### The models for T1, T3 and modal collapse -/

section ModelN
variable {A : Type} {p : Om}

/-- In these models, a property is positive now iff the individual has it later. -/
theorem posNN_now {φ : (Exp (Merge Unit) (Exp (Merge A) Omega)).A} {w : A} :
    (((posNN (Merge A)).f φ).f w).now ↔ φ.g () () :=
  ⟨fun h => Classical.not_not.1 h.2, fun h => ⟨fun k => k.2 h, fun k => k h⟩⟩

theorem modelN_later (hp : p.later) :
    ∀ q ∈ fA1or :: scott, Later (modelN A p) q () := by
  simp only [scott, List.forall_mem_cons]
  refine ⟨?_, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
  · exact fun w φ => ⟨(Classical.em (φ () ())).elim (fun h => Or.inl fun k => k h)
      (fun h => Or.inr fun k => k h), fun h => h.2 h.1⟩
  · exact fun w φ => ⟨id, id⟩
  · exact fun w φ ψ h k n => h fun hφ => n (k () trivial () hp hφ)
  · exact fun w h => h fun φ k => Classical.not_not.1 k
  · exact fun w φ h v _ => h
  · exact fun w h => h fun φ k v _ => ⟨(), hp, k.1⟩

theorem modelN_now (hp : p.later) :
    ∀ q ∈ fA1or :: scott, Now (modelN A p) q () := by
  have L := modelN_later (A := A) hp
  simp only [scott, List.forall_mem_cons] at L ⊢
  obtain ⟨L0, L1, L2, L3, L4, L5, L6, L7, L8, _⟩ := L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
  · refine ⟨fun w => ⟨fun φ => ⟨?_, ?_, ?_⟩, L0 ()⟩, L0⟩
    · exact (Classical.em (φ.g () ())).elim (fun h => Or.inl (posNN_now.2 h))
        (fun h => Or.inr (posNN_now.2 h))
    · exact fun h => posNN_now.1 h.2 (posNN_now.1 h.1)
    · exact fun h => h.2 h.1
  · exact ⟨fun _ => trivial, L1⟩
  · exact ⟨fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, L2 ()⟩, L2⟩
  · exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩,
      fun _ _ => trivial⟩, L3 () ()⟩, L3 ()⟩, L3⟩
  · refine ⟨fun w => ⟨fun φ => ⟨⟨fun h => posNN_now.2 fun k => h.2 fun n => n k, id⟩,
      ⟨fun h => ⟨fun k => posNN_now.1 h (posNN_now.1 k), fun k => k (posNN_now.1 h)⟩, id⟩⟩,
      L4 ()⟩, L4⟩
  · refine ⟨fun w => ⟨fun φ => ⟨fun ψ => ⟨fun h => ⟨fun k =>
      posNN_now.2 (k.2 () trivial () hp (posNN_now.1 h)),
      L5 () φ.g ψ.g fun n => n (posNN_now.1 h)⟩, L5 () φ.g ψ.g⟩, L5 () φ.g⟩, L5 ()⟩, L5⟩
  · exact ⟨fun w => posNN_now.2 fun φ k => Classical.not_not.1 k, L6⟩
  · refine ⟨fun w => ⟨fun φ => ⟨fun h => ⟨fun v => ⟨fun _ => posNN_now.2 (posNN_now.1 h),
      fun _ n => n (posNN_now.1 h)⟩, fun v _ n => n (posNN_now.1 h)⟩, L7 () φ.g⟩, L7 ()⟩, L7⟩
  · exact ⟨fun w => posNN_now.2 fun φ k v _ => ⟨(), hp, k.1⟩, L8⟩

end ModelN

/-! ### The model for T2 -/

/-- What an individual has now, it has later. -/
theorem val_up {A B : Type} (φ : (Exp (Merge A) (Exp (Merge B) Omega)).A) {i : A} {w : B}
    (h : ((φ.f i).f w).now) : φ.g () () := by
  have e₁ : ((φ.f i).f w).later = (φ.f i).g () := (φ.f i).nat w
  have e₂ : (φ.f i).g = φ.g () := φ.nat i
  exact (iff_of_eq (e₁.trans (congrFun e₂ ()))).mp (((φ.f i).f w).mono h)

theorem modelI_later : ∀ q ∈ scott, Later modelI q () := by
  simp only [scott, List.forall_mem_cons]
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
  · exact fun w φ => ⟨fun h j k => h fun _ => k, fun h k => h () (k ())⟩
  · exact fun w φ ψ h k j => k () trivial j trivial (h j)
  · exact fun w j φ h => h j
  · exact fun w φ h v _ => h
  · exact fun w j φ k v _ => ⟨j, trivial, k.1⟩

theorem modelI_now : ∀ q ∈ scott, Now modelI q () := by
  have L := modelI_later
  simp only [scott, List.forall_mem_cons] at L ⊢
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, _⟩ := L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
  · exact ⟨fun _ => trivial, L1⟩
  · exact ⟨fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, L2 ()⟩, L2⟩
  · exact ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩,
      fun _ _ => trivial⟩, L3 () ()⟩, L3 ()⟩, L3⟩
  · refine ⟨fun w => ⟨fun φ => ⟨⟨fun h => ⟨fun i => ⟨fun k => ?_, fun k => ?_⟩, fun j k => ?_⟩,
      (L4 () φ.g).1⟩, ⟨fun h => ⟨fun k => (h.1 true).1 (k.1 true), fun k => h.2 () (k ())⟩,
      (L4 () φ.g).2⟩⟩, L4 ()⟩, L4⟩
    · exact h.2 fun _ => val_up φ k
    · exact h.2 fun _ => k
    · exact h.2 fun _ => k
  · refine ⟨fun w => ⟨fun φ => ⟨fun ψ => ⟨fun h => ⟨fun k => ⟨fun i => ?_, fun j => ?_⟩,
      L5 () φ.g ψ.g h.2⟩, L5 () φ.g ψ.g⟩, L5 () φ.g⟩, L5 ()⟩, L5⟩
    · exact (((((k.1 w).1 trivial).1 i).1 trivial).1 (h.1 i))
    · exact k.2 () trivial j trivial (h.2 j)
  · exact ⟨fun w => ⟨fun i => ⟨fun φ => ⟨fun h => h.1 i, fun h => h ()⟩, fun φ h => h ()⟩,
      fun j φ h => h j⟩, L6⟩
  · exact ⟨fun w => ⟨fun φ => ⟨fun h => ⟨fun v => ⟨fun _ => h, fun _ => h.2⟩,
      fun v _ => h.2⟩, L7 () φ.g⟩, L7 ()⟩, L7⟩
  · refine ⟨fun w => ⟨fun i => ⟨fun φ => ⟨fun h => ⟨fun v => ⟨fun _ => ⟨i, trivial, h.1⟩,
      fun _ => ⟨(), trivial, val_up φ h.1⟩⟩, fun v _ => ⟨(), trivial, val_up φ h.1⟩⟩,
      L8 () () φ.g⟩, L8 () ()⟩, L8 ()⟩, L8⟩

/-! ### The four statements are not true at the first stage -/

theorem T1_not_now : ¬ Now modelE fT1 () := fun h =>
  have ⟨_, _, _, hE, _⟩ := ((h.1 ()).1 (constProp _ _ .top)).1 (posNN_now.2 trivial)
  hE

theorem T3_not_now : ¬ Now modelE fT3 () := fun h =>
  have ⟨_, hE, _⟩ := ((h.1 ()).1 ()).1 trivial
  hE

/-- True now of `true` only, and later of everything. -/
def onlyTrue : (Exp (Merge Bool) Omega).A :=
  ⟨fun b => ⟨b = true, True, fun _ => trivial⟩, fun _ => True, fun _ => rfl⟩

theorem collapse_not_now : ¬ Now modelW fMC () := fun h =>
  Bool.false_ne_true ((((h.1 onlyTrue).1 true).1 false).1 trivial |>.1 rfl)

/-- Being identical to `true`. -/
def isTrue : (Exp (Merge Bool) (Exp (Merge Unit) Omega)).A :=
  Hom.lam ((onlyTrue).comp Hom.fst)

theorem T2_not_now : ¬ Now modelI fT2 () := fun h =>
  have g : ∀ i : Bool, ((((god (Γ := [])).den modelI).f ()).f i |>.f ()).now := fun i =>
    ⟨fun _ => ⟨fun k => k.1 i, fun k => k ()⟩, fun _ k => k ()⟩
  have k := (((h.1 ()).1 true).1 (g true)).2
  Bool.false_ne_true ((((((k.1 isTrue).1 rfl).1 ()).1 trivial).1 false).1 trivial |>.1 (g false))

/-! ## Section 7: The Theorem -/

/-- What is true at the first stage of a model of the assumptions is all that can be
    derived from them. -/
theorem not_derivable (M : Model) {Φ : List (Fm [])} {p : Fm []}
    (hΦ : ∀ q ∈ Φ, Now M q ()) (hp : ¬ Now M p ()) : ¬ Prv Φ p :=
  fun h => hp (sound_now M h () hΦ)

theorem scott_of_all {M : Model} (h : ∀ q ∈ fA1or :: scott, Now M q ()) :
    ∀ q ∈ scott, Now M q () := fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem scottOr_of_all {M : Model} (h : ∀ q ∈ fA1or :: scott, Now M q ()) :
    ∀ q ∈ scottOr, Now M q () := fun q hq => h q (by
  simp only [scott, scottOr, List.mem_cons] at hq ⊢; tauto)

/-- **No constructive proof (1).** None of T1, T2, T3 and modal collapse can be derived from
    Scott's axioms in intuitionistic higher-order logic with extensionality. -/
theorem no_constructive_proof :
    ¬ Prv scott fT1 ∧ ¬ Prv scott fT2 ∧ ¬ Prv scott fT3 ∧ ¬ Prv scott fMC :=
  ⟨not_derivable modelE (scott_of_all (modelN_now trivial)) T1_not_now,
   not_derivable modelI modelI_now T2_not_now,
   not_derivable modelE (scott_of_all (modelN_now trivial)) T3_not_now,
   not_derivable modelW (scott_of_all (modelN_now trivial)) collapse_not_now⟩

/-- **No constructive proof (2).** T1, T3 and modal collapse cannot be derived either if A1
    is written as an exclusive disjunction. -/
theorem no_constructive_proof_disjunctive :
    ¬ Prv scottOr fT1 ∧ ¬ Prv scottOr fT3 ∧ ¬ Prv scottOr fMC :=
  ⟨not_derivable modelE (scottOr_of_all (modelN_now trivial)) T1_not_now,
   not_derivable modelE (scottOr_of_all (modelN_now trivial)) T3_not_now,
   not_derivable modelW (scottOr_of_all (modelN_now trivial)) collapse_not_now⟩

/-- Excluded middle cannot be derived from its double negation, not even together with weak
    excluded middle. -/
theorem em_not_derivable : ¬ Prv [.not (.not fEM), fWEM] fEM := by
  have hL : Later modelE fEM () := fun p => Classical.em p
  refine not_derivable modelE ?_ fun h => ?_
  · simp only [List.forall_mem_cons]
    refine ⟨⟨fun h => h.2 hL, fun h => h hL⟩, ⟨fun p => ?_, fun p => ?_⟩, fun _ h => nomatch h⟩
    · by_cases h : p.later
      · exact Or.inr ⟨fun k => k.2 h, fun k => k h⟩
      · exact Or.inl ⟨fun k => h (p.mono k), h⟩
    · exact Classical.em _
  · exact (h.1 .mid).elim id fun k => k.2 trivial

#print axioms no_constructive_proof
#print axioms no_constructive_proof_disjunctive
#print axioms em_not_derivable

/-! ## Section 8: A Test of the Logic

A proof that something cannot be derived is of no interest if the logic is too weak. As a
test, we derive T2 from Scott's axioms with the disjunctive form of A1. So the difference
between the two forms of A1 is visible in the logic itself. -/

theorem Ren.sub_lift {Γ Δ Θ} (ρ : Ren Γ Δ) (σ : Sub Δ Θ) (b : Ty) :
    (fun a (x : Var (b :: Γ) a) => σ.lift b a (ρ.lift b a x)) =
      Sub.lift (fun a x => σ a (ρ a x)) b := by
  funext a x; cases x <;> rfl

theorem Tm.ren_sub {Γ a} (t : Tm Γ a) : ∀ {Δ Θ} (ρ : Ren Γ Δ) (σ : Sub Δ Θ),
    (t.ren ρ).sub σ = t.sub fun a x => σ a (ρ a x) := by
  induction t with
  | var x | sym c | bot => intro Δ Θ ρ σ; rfl
  | app t s iht ihs => intro Δ Θ ρ σ; exact congr (congrArg Tm.app (iht ρ σ)) (ihs ρ σ)
  | and t s iht ihs => intro Δ Θ ρ σ; exact congr (congrArg Tm.and (iht ρ σ)) (ihs ρ σ)
  | or t s iht ihs => intro Δ Θ ρ σ; exact congr (congrArg Tm.or (iht ρ σ)) (ihs ρ σ)
  | imp t s iht ihs => intro Δ Θ ρ σ; exact congr (congrArg Tm.imp (iht ρ σ)) (ihs ρ σ)
  | eq t s iht ihs => intro Δ Θ ρ σ; exact congr (congrArg Tm.eq (iht ρ σ)) (ihs ρ σ)
  | lam t ih =>
    intro Δ Θ ρ σ
    exact congrArg Tm.lam ((ih _ _).trans (congrArg (fun τ => t.sub τ) (ρ.sub_lift σ _)))
  | all a t ih =>
    intro Δ Θ ρ σ
    exact congrArg (Tm.all a) ((ih _ _).trans (congrArg (fun τ => t.sub τ) (ρ.sub_lift σ _)))
  | ex a t ih =>
    intro Δ Θ ρ σ
    exact congrArg (Tm.ex a) ((ih _ _).trans (congrArg (fun τ => t.sub τ) (ρ.sub_lift σ _)))

theorem Sub.lift_var {Γ} (b : Ty) :
    Sub.lift (fun a (x : Var Γ a) => Tm.var x) b = fun _ x => Tm.var x := by
  funext a x; cases x <;> rfl

theorem Tm.sub_var {Γ a} (t : Tm Γ a) : (t.sub fun _ x => .var x) = t := by
  induction t with
  | var x | sym c | bot => rfl
  | app t s iht ihs => exact congr (congrArg Tm.app iht) ihs
  | and t s iht ihs => exact congr (congrArg Tm.and iht) ihs
  | or t s iht ihs => exact congr (congrArg Tm.or iht) ihs
  | imp t s iht ihs => exact congr (congrArg Tm.imp iht) ihs
  | eq t s iht ihs => exact congr (congrArg Tm.eq iht) ihs
  | lam t ih => exact congrArg Tm.lam ((congrArg (fun τ => t.sub τ) (Sub.lift_var _)).trans ih)
  | all a t ih =>
    exact congrArg (Tm.all a) ((congrArg (fun τ => t.sub τ) (Sub.lift_var _)).trans ih)
  | ex a t ih =>
    exact congrArg (Tm.ex a) ((congrArg (fun τ => t.sub τ) (Sub.lift_var _)).trans ih)

theorem Tm.wk_inst {Γ a b} (t : Tm Γ a) (s : Tm Γ b) : (t.wk b).inst s = t :=
  (t.ren_sub _ _).trans t.sub_var

namespace Prv
variable {Γ : Cx} {Φ : List (Fm Γ)}

/-- Identical propositions can be replaced by each other. -/
theorem conv {p q : Fm Γ} (h : Prv Φ (.eq p q)) (hp : Prv Φ p) : Prv Φ q :=
  leibniz (t := p) (s := q) v0 h hp

theorem symm {a} {t s : Tm Γ a} (h : Prv Φ (.eq t s)) : Prv Φ (.eq s t) := by
  have k := leibniz (.eq v0 (t.wk a)) h
  simp only [Tm.inst, Tm.sub] at k
  rw [show (t.wk a).sub (Sub.one t) = t from t.wk_inst t,
    show (t.wk a).sub (Sub.one s) = t from t.wk_inst s] at k
  exact k (refl t)

theorem trans {a} {t s u : Tm Γ a} (h : Prv Φ (.eq t s)) (k : Prv Φ (.eq s u)) :
    Prv Φ (.eq t u) := by
  have l := leibniz (.eq (t.wk a) v0) k
  simp only [Tm.inst, Tm.sub] at l
  rw [show (t.wk a).sub (Sub.one s) = t from t.wk_inst s,
    show (t.wk a).sub (Sub.one u) = t from t.wk_inst u] at l
  exact l h

theorem congrApp {a b} {f g : Tm Γ (a ⇒ b)} (h : Prv Φ (.eq f g)) (s : Tm Γ a) :
    Prv Φ (.eq (.app f s) (.app g s)) := by
  have l := leibniz (.eq (.app (f.wk _) (s.wk _)) (.app v0 (s.wk _))) h
  simp only [Tm.inst, Tm.sub] at l
  rw [show (f.wk (a ⇒ b)).sub (Sub.one f) = f from f.wk_inst f,
    show (f.wk (a ⇒ b)).sub (Sub.one g) = f from f.wk_inst g,
    show (s.wk (a ⇒ b)).sub (Sub.one f) = s from s.wk_inst f,
    show (s.wk (a ⇒ b)).sub (Sub.one g) = s from s.wk_inst g] at l
  exact l (refl _)

theorem beta₂ {a b c} (t : Tm (b :: a :: Γ) c) (x : Tm Γ a) (w : Tm Γ b) :
    Prv Φ (.eq (.app (.app (.lam (.lam t)) x) w) ((t.sub ((Sub.one x).lift b)).inst w)) :=
  ((beta (.lam t) x).congrApp w).trans (beta _ w)

theorem beta₃ {a b c d} (t : Tm (c :: b :: a :: Γ) d) (f : Tm Γ a) (x : Tm Γ b) (w : Tm Γ c) :
    Prv Φ (.eq (.app (.app (.app (.lam (.lam (.lam t))) f) x) w)
      (((t.sub (((Sub.one f).lift b).lift c)).sub ((Sub.one x).lift c)).inst w)) :=
  (((beta (.lam (.lam t)) f).congrApp x).congrApp w).trans (beta₂ _ x w)

end Prv

/-- The context `y v ψ x w`. -/
abbrev cxT2 : Cx := [.ind, .world, .property, .ind, .world]

/-- The main step of T2: if `x` is God-like at `w` and has `ψ` there, and `y` is God-like at
    an accessible world `v`, then `y` has `ψ` at `v`. -/
theorem T2_step {Φ : List (Fm cxT2)}
    (hA1 : .all .world (.all .property (.and (.or (Pos v0 v1) (Pos negLast v1))
      (.not (.and (Pos v0 v1) (Pos negLast v1))))) ∈ Φ)
    (hA4 : .all .world (.all .property (.imp (Pos v0 v1)
      (.all .world (.imp (Acc v2 v0) (Pos v1 v0))))) ∈ Φ)
    (hx : Has god v3 v4 ∈ Φ) (hψ : Has v2 v3 v4 ∈ Φ) (hR : Acc v4 v1 ∈ Φ)
    (hy : Has god v0 v1 ∈ Φ) : Prv Φ (Has v2 v0 v1) := by
  have weak : ∀ {p q : Fm cxT2}, q ∈ Φ → Prv (p :: Φ) q := fun h => .hyp (.tail _ h)
  refine .orE (p := Pos v2 v4) (q := Pos (negLast.inst v2) v4)
    (.andE₁ (.allE v2 (.allE v4 (.hyp hA1)))) ?_ ?_
  · -- `ψ` is positive at `w`, so by A4 also at `v`, and `y` is God-like at `v`
    have hP : Prv (Pos v2 v4 :: Φ) (Pos v2 v1) :=
      .impE (.allE v1 (.impE (.allE v2 (.allE v4 (weak hA4))) (.hyp (.head _)))) (weak hR)
    exact .impE (.allE v2 (.conv (.beta₂ _ v0 v1) (weak hy))) hP
  · -- the negation of `ψ` is positive at `w`, but `x` is God-like and has `ψ` there
    have hN : Prv (Pos (negLast.inst v2) v4 :: Φ) (Has (negLast.inst v2) v3 v4) :=
      .impE (.allE (negLast.inst v2) (.conv (.beta₂ _ v3 v4) (weak hx))) (.hyp (.head _))
    have hN' : Prv (Pos (negLast.inst v2) v4 :: Φ) (.not (Has v2 v3 v4)) :=
      .conv (.beta₂ _ v3 v4) hN
    exact .botE (.impE hN' (weak hψ))

/-- T2 can be derived from Scott's axioms with the disjunctive form of A1. -/
theorem T2_derivable_disjunctive : Prv scottOr fT2 := by
  refine .allI (.allI (.impI ?_))
  refine .conv (.symm (.beta₃ _ god v0 v1)) (.andI (.hyp (.head _)) ?_)
  refine .allI (.impI (.allI (.impI (.allI (.impI (.impI ?_))))))
  refine T2_step ?_ ?_ ?_ ?_ ?_ ?_
  -- the assumptions are, in this order: `god y v`, `E y v`, `R w v`, `ψ x w`, `god x w`,
  -- and the axioms
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.head _)))))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.head _))
  · exact .head _

#print axioms T2_derivable_disjunctive

end DeepHOL
