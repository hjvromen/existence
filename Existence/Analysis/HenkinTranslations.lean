/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.HenkinTiers

/-!
# Scott, Maydole and Descartes in Henkin semantics

In Henkin semantics, Scott's system and Maydole's system are supported by the same
frames (`henkinScott_iff_tier_three`, `henkinMaydole_iff_class`). This file shows that
they are still not equally strong, if we compare them by translations that keep the
domains of the model.

* `maydole_of_henkinScott`: the object language has terms `grTerm` and `perfTerm`, built
  from Scott's positivity, whose values satisfy Maydole's axioms in every Henkin model of
  Scott's system, with the same domains.
* `scott_not_of_henkinMaydole`: some Henkin model of Maydole's system has domains with
  which no interpretation of positivity satisfies Scott's axioms.
* `henkin_descartes_no_collapse`: in Henkin semantics, Descartes's system with `D3` does
  not entail modal collapse.
-/

open Modal FrameClassification Separations

namespace HenkinSemantics

/-! ## 1. Scott's system interprets Maydole's -/

/-- `x` is God-like, as a formula. -/
def godTerm {Γ : List HTy} (x : HVar Γ .indiv) : HTm Γ .prop :=
  .all (a := .property) (.imp (.app .pos (.var .z)) (.app (.var .z) (.var (.s x))))

/-- The definition of a perfection: every God-like being necessarily has the property. -/
def perfTerm {Γ : List HTy} : HTm Γ (.arr .property .prop) :=
  .lam (.box (.all (a := .indiv)
    (.imp (godTerm .z) (.app (.var (.s .z)) (.var .z)))))

/-- The definition of `greater than`: `x` is God-like and `x` is not `y`. -/
def grTerm {Γ : List HTy} : HTm Γ .relation :=
  .lam (.lam (.neg (.imp (godTerm (.s .z)) (.eq (.var (.s .z)) (.var .z)))))

/-- Replace positivity by the definition of a perfection. -/
def HTm.trans : {Γ : List HTy} → {a : HTy} → HTm Γ a → HTm Γ a
  | _, _, .var v => .var v
  | _, _, .app f t => .app f.trans t.trans
  | _, _, .lam t => .lam t.trans
  | _, _, .exi => .exi
  | _, _, .pos => perfTerm
  | _, _, .eq s t => .eq s.trans t.trans
  | _, _, .neg t => .neg t.trans
  | _, _, .imp s t => .imp s.trans t.trans
  | _, _, .box t => .box t.trans
  | _, _, .all t => .all t.trans

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop} {D : Domains W ι}

/-- The value of `perfTerm`. -/
abbrev PerfOf (R : W → W → Prop) (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) :
    (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ v, R w v → ∀ x, D .indiv x → HGodlike P D x v → φ x v

/-- The value of `grTerm`. -/
abbrev GrOf (P : (ι → W → Prop) → W → Prop) (D : Domains W ι) : ι → ι → W → Prop :=
  fun x y w => ¬ (HGodlike P D x w → x = y)

theorem eval_trans {Γ : List HTy} {a : HTy} (t : HTm Γ a) :
    ∀ e : HEnv W ι Γ, t.trans.eval R E P D e = t.eval R E (PerfOf R P D) D e := by
  induction t with
  | var v => exact fun _ => rfl
  | app f s ihf ihs => intro e; simp only [HTm.trans, HTm.eval, ihf, ihs]
  | lam t ih => intro e; simp only [HTm.trans, HTm.eval, ih]
  | exi => exact fun _ => rfl
  | pos => exact fun _ => rfl
  | eq s t ihs iht => intro e; simp only [HTm.trans, HTm.eval, ihs, iht]
  | neg t ih => intro e; simp only [HTm.trans, HTm.eval, ih]
  | imp s t ihs iht => intro e; simp only [HTm.trans, HTm.eval, ihs, iht]
  | box t ih => intro e; simp only [HTm.trans, HTm.eval, ih]
  | all t ih => intro e; simp only [HTm.trans, HTm.eval, ih]

/-- The domains also satisfy comprehension for the defined notion of a perfection. -/
theorem Comprehensive.perfOf (hC : Comprehensive R E P D) :
    Comprehensive R E (PerfOf R P D) D where
  indiv := hC.indiv
  term := fun t e he => eval_trans (R := R) (E := E) (P := P) t e ▸ hC.term t.trans e he

/-- At most one individual is God-like. -/
theorem henkinScott_unique (hC : Comprehensive R E P D) (h : HenkinScott R E P D)
    {w : W} {x y : ι} (hx : HGodlike P D x w) (hy : HGodlike P D y w) : y = x := by
  have hm := hC.eqTo x
  have hP : P (fun z _ => z = x) w := by
    by_contra hn
    exact hx _ (hC.neg hm) ((h.A1 w _ hm).mp hn) rfl
  exact hy _ hm hP

/-- What is God-like is God-like at every accessible world. -/
theorem henkinScott_rigid (hC : Comprehensive R E P D) (h : HenkinScott R E P D)
    {w v : W} {x : ι} (hx : HGodlike P D x w) (hv : R w v) : HGodlike P D x v :=
  fun φ hφ hP => by
    have hp : D .prop (φ x) :=
      hC.term (Γ := [.property, .indiv]) (a := .prop) (.app (.var .z) (.var (.s .z)))
        ((env₁ (a := .indiv) x).cons φ) fun b u => by
          cases u with
          | z => exact hφ
          | s u => exact env₁_mem (a := .indiv) (hC.indiv x) b u
    exact henkinScott_collapse hC h hp (hx φ hφ (h.A4 v φ hφ hP w (h.R_symm w v hv))) hv

/-- **Scott's system interprets Maydole's in Henkin semantics.** In every Henkin model of
    Scott's system, the defined notions satisfy Maydole's axioms, with the same domains. -/
theorem maydole_of_henkinScott (hC : Comprehensive R E P D) (h : HenkinScott R E P D) :
    Comprehensive R E (PerfOf R P D) D ∧ D .relation (GrOf P D) ∧
      HenkinMaydole R E (GrOf P D) (PerfOf R P D) D := by
  refine ⟨hC.perfOf, hC.term (a := .relation) grTerm HEnv.nil nil_mem,
    h.R_refl, h.R_symm, h.R_trans, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro w φ _ ⟨v, hv, x, hx, hφ⟩
    exact ⟨x, henkinScott_constant_domain hC h x (h.R_symm w v hv) hx, v, hv, hφ⟩
  · intro w φ _ h1 h2
    obtain ⟨x, _, hx⟩ := henkinScott_T3 hC h w
    exact h2 w (h.R_refl w) x (hC.indiv x) hx (h1 w (h.R_refl w) x (hC.indiv x) hx)
  · intro w φ ψ _ _ h1 he v hv x hxD hx
    obtain ⟨y, hy, hyG⟩ := henkinScott_T3 hC h v
    have hyx : y = x := henkinScott_unique hC h hx hyG
    exact he v hv x (hyx ▸ hy) (h1 v hv x hxD hx)
  · intro w v _ x _ hx
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, y, _, hG⟩
      exact hG fun hy => henkinScott_unique hC h (henkinScott_rigid hC h hx hu) hy
    · rintro ⟨u, hu, y, _, hne, hG⟩
      exact hG fun hh => hne (hh (henkinScott_rigid hC h hx hu)).symm
  · exact fun w x hG => hG fun _ => rfl
  · intro w x y z h1 h2 _
    have hx : HGodlike P D x w := by by_contra hn; exact h1 fun hh => (hn hh).elim
    have hy : HGodlike P D y w := by by_contra hn; exact h2 fun hh => (hn hh).elim
    exact h1 fun _ => henkinScott_unique hC h hy hx

/-! ## 2. Maydole's system does not interpret Scott's -/

/-- **Maydole's system does not interpret Scott's in Henkin semantics.** There is a Henkin
    model of Maydole's system such that, with the same frame and the same domains, no
    interpretation of positivity satisfies Scott's axioms. -/
theorem scott_not_of_henkinMaydole :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop) (G : ι → ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ D .relation G ∧ HenkinMaydole R E G Perf D ∧
      ∀ P : (ι → W → Prop) → W → Prop, ¬ HenkinScott R E P D := by
  refine ⟨Bool, Unit, fun _ _ => True, fun _ _ => True, fun _ _ _ => False,
    fun φ _ => ∀ v, φ () v, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
    trivial, ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, ?_,
      fun _ _ _ h1 h2 => h2 true (h1 true), fun _ _ _ _ _ h1 he v => he v trivial () trivial (h1 v),
      fun _ _ => ⟨?_, ?_⟩, fun _ _ h => h, fun _ _ _ _ h _ => h⟩, ?_⟩
  · rintro w φ _ ⟨v, _, x, _, hφ⟩
    exact ⟨x, trivial, v, trivial, hφ⟩
  · rintro ⟨_, _, _, _, h⟩; exact h
  · rintro ⟨_, _, _, _, hne, _⟩; exact hne rfl
  · intro P h
    have := henkinScott_collapse (p := fun w => w = true)
      ⟨fun _ => trivial, fun _ _ _ => trivial⟩ h trivial (w := true) (v := false) rfl trivial
    exact Bool.false_ne_true this

/-! ## 3. Descartes's system with `D3` -/

open BitModel in
/-- **No collapse for Descartes in Henkin semantics.** Descartes's system with `D3` has a
    Henkin model in which some admitted proposition is true but not necessarily true. -/
theorem henkin_descartes_no_collapse :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ HenkinDescartes R E Perf D ∧
      ¬ ∀ p, D .prop p → ∀ w v, p w → R w v → p v :=
  ⟨Seq, Unit, total, sometimes, hasItThere, supportDomains, hasItThere_comprehensive,
    hasItThere_descartes, fun h => Bool.false_ne_true
      (h _ firstBit_mem (fun _ => true) (fun _ => false) rfl trivial)⟩

end HenkinSemantics
