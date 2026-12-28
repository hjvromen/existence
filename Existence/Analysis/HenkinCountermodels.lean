/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.HenkinSemantics
import Existence.Variants.DescartesVariant

/-!
# Two countermodels in Henkin semantics

`HenkinSemantics` determines the frames of Scott's system in the Henkin semantics of the
object language. This file answers two further questions about that semantics.

* Does `A4` follow from Scott's other axioms, as it does in standard semantics? No
  (`henkin_A4_independent`).
* Is Descartes's system with `D3` supported by the same frames as Scott's system? No
  (`henkin_descartes_not_tier_one`): it is supported by a frame on which nothing exists
  at some worlds, so that not even its conclusion follows.

Both models have the same worlds, the infinite sequences of bits, which all have access
to one another, and a single individual. The domains contain exactly the objects that do
not change when bits beyond some finite position are flipped (`supportDomains`). So an
admitted proposition depends on finitely many bits only. Therefore no admitted property
is an essence: one can always add a condition on one further bit.
-/

open Modal FrameClassification Separations

namespace HenkinSemantics

namespace BitModel

/-! ## 1. Flipping bits -/

/-- The worlds: infinite sequences of bits. -/
abbrev Seq : Type := ℕ → Bool

/-- Flip the bits of `w` at the positions where `g` is true. -/
def flip (g w : Seq) : Seq := fun n => xor (g n) (w n)

theorem flip_flip (g w : Seq) : flip g (flip g w) = w := by
  funext n; simp [flip]

theorem flip_comm (g h w : Seq) : flip g (flip h w) = flip h (flip g w) := by
  funext n; simp only [flip]; cases g n <;> cases h n <;> cases w n <;> rfl

/-- The action of a flip on the objects of every type. -/
def act (g : Seq) : (a : HTy) → HInterp Seq Unit a → HInterp Seq Unit a
  | .indiv => fun x => x
  | .prop => fun p w => p (flip g w)
  | .arr a b => fun f x => act g b (f (act g a x))

theorem act_act (g : Seq) : ∀ (a : HTy) (x : HInterp Seq Unit a), act g a (act g a x) = x
  | .indiv, _ => rfl
  | .prop, p => by funext w; exact congrArg p (flip_flip g w)
  | .arr a b, f => by
      funext x
      show act g b (act g b (f (act g a (act g a x)))) = f x
      rw [act_act g b, act_act g a]

theorem act_comm (g h : Seq) :
    ∀ (a : HTy) (x : HInterp Seq Unit a), act g a (act h a x) = act h a (act g a x)
  | .indiv, _ => rfl
  | .prop, p => by funext w; exact congrArg p (flip_comm h g w)
  | .arr a b, f => by
      funext x
      show act g b (act h b (f (act h a (act g a x)))) =
        act h b (act g b (f (act g a (act h a x))))
      rw [act_comm g h b, act_comm g h a]

/-- The flip `g` leaves the first `n` bits alone. -/
def Beyond (n : ℕ) (g : Seq) : Prop := ∀ m, m < n → g m = false

theorem Beyond.mono {m n : ℕ} (h : m ≤ n) {g : Seq} (hg : Beyond n g) : Beyond m g :=
  fun k hk => hg k (lt_of_lt_of_le hk h)

/-- **The domains**: an object is admitted if, for some `n`, it does not change when bits
    beyond the first `n` are flipped. -/
def supportDomains : Domains Seq Unit :=
  fun a x => ∃ n, ∀ g, Beyond n g → act g a x = x

theorem supportDomains_act {a : HTy} {x : HInterp Seq Unit a} (g : Seq)
    (hx : supportDomains a x) : supportDomains a (act g a x) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, fun h hh => by rw [act_comm, hn h hh]⟩

/-! ## 2. Comprehension -/

/-- All worlds have access to one another. -/
abbrev total : Seq → Seq → Prop := fun _ _ => True

variable {E : Unit → Seq → Prop} {P : (Unit → Seq → Prop) → Seq → Prop}

/-- The action of a flip on an assignment. -/
def actEnv (g : Seq) {Γ : List HTy} (e : HEnv Seq Unit Γ) : HEnv Seq Unit Γ :=
  fun b v => act g b (e b v)

theorem actEnv_cons (g : Seq) {Γ : List HTy} {a : HTy} (x : HInterp Seq Unit a)
    (e : HEnv Seq Unit Γ) : actEnv g (e.cons x) = (actEnv g e).cons (act g a x) := by
  funext b v; cases v <;> rfl

/-- If a flip leaves existence and positivity unchanged, it commutes with the value of
    every term. -/
theorem eval_act (g : Seq) (hE : act g .property E = E)
    (hP : act g (.arr .property .prop) P = P) :
    ∀ {Γ : List HTy} {a : HTy} (t : HTm Γ a) (e : HEnv Seq Unit Γ),
      act g a (t.eval total E P supportDomains e) =
        t.eval total E P supportDomains (actEnv g e) := by
  intro Γ a t
  induction t with
  | var v => exact fun _ => rfl
  | @app _ a b f s ihf ihs =>
    intro e
    show act g b (f.eval total E P supportDomains e (s.eval total E P supportDomains e)) =
      f.eval total E P supportDomains (actEnv g e)
        (s.eval total E P supportDomains (actEnv g e))
    rw [← ihf e, ← ihs e]
    show _ = act g b (f.eval total E P supportDomains e (act g a (act g a _)))
    rw [act_act]
  | @lam _ a b t ih =>
    intro e
    funext x
    show act g b (t.eval total E P supportDomains (e.cons (act g a x))) =
      t.eval total E P supportDomains ((actEnv g e).cons x)
    rw [ih, actEnv_cons, act_act]
  | exi => exact fun _ => hE
  | pos => exact fun _ => hP
  | eq s t ihs iht =>
    intro e
    funext w
    exact congrArg₂ (fun x y : Unit => x = y) (ihs e) (iht e)
  | neg t ih =>
    intro e
    funext w
    exact congrArg Not (congrFun (ih e) w)
  | imp s t ihs iht =>
    intro e
    funext w
    exact congrArg₂ (fun p q : Prop => p → q) (congrFun (ihs e) w) (congrFun (iht e) w)
  | box t ih =>
    intro e
    funext w
    show (∀ v, True → t.eval total E P supportDomains e v) =
      (∀ v, True → t.eval total E P supportDomains (actEnv g e) v)
    rw [← ih e]
    refine propext ⟨fun h v _ => h (flip g v) trivial, fun h v _ => ?_⟩
    have h1 : t.eval total E P supportDomains e (flip g (flip g v)) := h (flip g v) trivial
    rwa [flip_flip] at h1
  | @all _ a t ih =>
    intro e
    funext w
    show (∀ x, supportDomains a x →
        t.eval total E P supportDomains (e.cons x) (flip g w)) =
      (∀ x, supportDomains a x →
        t.eval total E P supportDomains ((actEnv g e).cons x) w)
    refine propext ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have h1 := h (act g a x) (supportDomains_act g hx)
      have h2 := congrFun (ih (e.cons (act g a x))) w
      rw [actEnv_cons, act_act] at h2
      exact h2 ▸ h1
    · have h1 := h (act g a x) (supportDomains_act g hx)
      have h2 := congrFun (ih (e.cons x)) w
      rw [actEnv_cons] at h2
      exact Eq.mpr h2 h1

/-- An assignment of admitted objects to finitely many variables has a common bound. -/
theorem env_bound : ∀ (Γ : List HTy) (e : HEnv Seq Unit Γ),
    (∀ b v, supportDomains b (e b v)) → ∃ n, ∀ g, Beyond n g → actEnv g e = e
  | [], _, _ => ⟨0, fun _ _ => by funext b v; cases v⟩
  | _ :: Γ, e, he => by
      obtain ⟨n, hn⟩ := env_bound Γ (fun b v => e b (.s v)) fun b v => he b (.s v)
      obtain ⟨m, hm⟩ := he _ .z
      refine ⟨max n m, fun g hg => ?_⟩
      funext b v
      cases v with
      | z => exact hm g (hg.mono (le_max_right n m))
      | s v => exact congrFun (congrFun (hn g (hg.mono (le_max_left n m))) b) v

/-- **Comprehension** holds if existence and positivity do not change when bits beyond
    some position `k` are flipped. -/
theorem supportDomains_comprehensive (k : ℕ)
    (hE : ∀ g, Beyond k g → act g .property E = E)
    (hP : ∀ g, Beyond k g → act g (.arr .property .prop) P = P) :
    Comprehensive total E P supportDomains where
  indiv := fun _ => ⟨0, fun _ _ => rfl⟩
  term := by
    intro Γ a t e he
    obtain ⟨n, hn⟩ := env_bound Γ e he
    refine ⟨max k n, fun g hg => ?_⟩
    rw [eval_act g (hE g (hg.mono (le_max_left k n))) (hP g (hg.mono (le_max_left k n))) t e,
      hn g (hg.mono (le_max_right k n))]

/-! ## 3. There are no essences -/

/-- The flip of the single bit `n`. -/
def single (n : ℕ) : Seq := fun m => decide (m = n)

theorem single_beyond (n : ℕ) : Beyond n (single n) :=
  fun _ hm => decide_eq_false (Nat.ne_of_lt hm)

/-- No admitted property is an essence at a world where the individual exists, if
    existence depends on the first `k` bits only. -/
theorem no_essence (k : ℕ) (hE : ∀ g, Beyond k g → act g .property E = E) {w : Seq}
    (hw : E () w) {φ : Unit → Seq → Prop} (hφ : supportDomains .property φ) :
    ¬ HEssence total E supportDomains φ () w := by
  rintro ⟨h1, h2⟩
  obtain ⟨m, hm⟩ := hφ
  -- a bit on which neither `φ` nor existence depends
  let n := max k m
  have hgm : Beyond m (single n) := (single_beyond n).mono (le_max_right k m)
  have hgk : Beyond k (single n) := (single_beyond n).mono (le_max_left k m)
  have hψ : supportDomains .property (fun _ v => v n = w n) := by
    refine ⟨n + 1, fun g hg => ?_⟩
    funext _ v
    show (xor (g n) (v n) = w n) = (v n = w n)
    rw [hg n (Nat.lt_succ_self n), Bool.false_xor]
  have hEv : E () (flip (single n) w) := by
    have h := congrFun (congrFun (hE _ hgk) ()) w
    exact Eq.mpr h hw
  have hφv : φ () (flip (single n) w) := by
    have h := congrFun (congrFun (hm _ hgm) ()) w
    exact Eq.mpr h h1
  have h : xor (single n n) (w n) = w n := h2 _ hψ rfl _ trivial () hEv hφv
  simp [single] at h

theorem s5_total : S5Frame total :=
  ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- The proposition that the first bit is 1 is admitted. -/
theorem firstBit_mem : supportDomains .prop (fun w => w 0 = true) :=
  ⟨1, fun g hg => by
    funext w
    show (xor (g 0) (w 0) = true) = (w 0 = true)
    rw [hg 0 Nat.zero_lt_one, Bool.false_xor]⟩

/-! ## 4. `A4` does not follow from the other axioms -/

/-- The individual exists at every world. -/
abbrev always : Unit → Seq → Prop := fun _ _ => True

/-- A property is positive at a world if the individual has it there. -/
abbrev hasIt : (Unit → Seq → Prop) → Seq → Prop := fun φ w => φ () w

theorem hasIt_comprehensive : Comprehensive total always hasIt supportDomains :=
  supportDomains_comprehensive 0 (fun _ _ => rfl) fun g _ => by
    funext φ w
    exact congrArg (φ ()) (flip_flip g w)

end BitModel

open BitModel

/-- **`A4` is independent in Henkin semantics.** There is an S5 frame with a Henkin model
    in which `A1`, `A2`, `A3` and `A5` hold, but not `A4`. In this model the collapse
    fails as well: some admitted proposition is true, but not necessarily true. -/
theorem henkin_A4_independent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Nonempty W ∧ S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      (¬ ∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v) ∧
      (¬ ∀ p, D .prop p → ∀ w v, p w → R w v → p v) := by
  refine ⟨Seq, Unit, total, always, hasIt, supportDomains, ⟨fun _ => true⟩, s5_total,
    hasIt_comprehensive, fun _ _ _ => Iff.rfl,
    fun w _ _ _ _ h1 h2 => h2 w trivial () trivial h1, fun _ _ _ h => h,
    fun _ _ hφ he => (no_essence 0 (fun _ _ => rfl) trivial hφ he).elim, fun h => ?_,
    fun h => ?_⟩
  · exact Bool.false_ne_true
      (h (fun _ => true) _ (hasIt_comprehensive.const firstBit_mem) rfl
        (fun _ => false) trivial)
  · exact Bool.false_ne_true
      (h _ firstBit_mem (fun _ => true) (fun _ => false) rfl trivial)

/-! ## 5. Descartes's system with `D3` -/

/-- The axioms of Descartes's system with `D3`, with the higher-order quantifiers over the
    domains. Being supremely perfect is having every perfection in the domain. -/
structure HenkinDescartes {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι) : Prop where
  R_refl : ∀ w, R w w
  R_symm : ∀ w v, R w v → R v w
  R_trans : ∀ w v u, R w v → R v u → R w u
  D1 : ∀ w, Perf (HGodlike Perf D) w
  D2 : ∀ w, Perf (HNecExistence R E D) w
  D3 : ∀ w, ∃ v, R w v ∧ ∃ x, E x v ∧ HGodlike Perf D x v

namespace BitModel

/-- The individual exists at the worlds whose first bit is 1. -/
abbrev sometimes : Unit → Seq → Prop := fun _ w => w 0 = true

/-- The world `w` with its first bit set to 1. -/
def setFirst (w : Seq) : Seq := fun n => if n = 0 then true else w n

/-- A property is a perfection at a world if the individual has it at the corresponding
    world whose first bit is 1. -/
abbrev hasItThere : (Unit → Seq → Prop) → Seq → Prop := fun φ w => φ () (setFirst w)

theorem setFirst_of {w : Seq} (h : w 0 = true) : setFirst w = w := by
  funext n
  by_cases hn : n = 0
  · subst hn; simp [setFirst, h]
  · simp [setFirst, hn]

theorem flip_setFirst {g : Seq} (hg : Beyond 1 g) (w : Seq) :
    flip g (setFirst (flip g w)) = setFirst w := by
  funext n
  by_cases hn : n = 0
  · subst hn; simp [flip, setFirst, hg 0 Nat.zero_lt_one]
  · simp [flip, setFirst, hn]

theorem sometimes_act {g : Seq} (hg : Beyond 1 g) : act g .property sometimes = sometimes := by
  funext _ w
  show (xor (g 0) (w 0) = true) = (w 0 = true)
  rw [hg 0 Nat.zero_lt_one, Bool.false_xor]

theorem hasItThere_comprehensive :
    Comprehensive total sometimes hasItThere supportDomains :=
  supportDomains_comprehensive 1 (fun _ hg => sometimes_act hg) fun _ hg => by
    funext φ w
    exact congrArg (φ ()) (flip_setFirst hg w)

/-- Wherever the individual exists, it is supremely perfect. -/
theorem supremelyPerfect_of {w : Seq} (h : w 0 = true) :
    HGodlike hasItThere supportDomains () w := by
  intro φ _ hP
  have hP' : φ () (setFirst w) := hP
  rwa [setFirst_of h] at hP'

theorem hasItThere_descartes : HenkinDescartes total sometimes hasItThere supportDomains where
  R_refl := s5_total.1
  R_symm := s5_total.2.1
  R_trans := s5_total.2.2
  D1 := fun w => supremelyPerfect_of (w := setFirst w) rfl
  D2 := fun _ _ hφ he => (no_essence 1 (fun _ hg => sometimes_act hg) rfl hφ he).elim
  D3 := fun _ => ⟨fun _ => true, trivial, (), rfl, supremelyPerfect_of rfl⟩

end BitModel

/-- If the domains contain everything, the axioms are those of Descartes's system with `D3`
    in standard semantics. -/
theorem henkinDescartes_full_iff {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {Perf : (ι → W → Prop) → W → Prop} :
    HenkinDescartes R E Perf (fun _ _ => True) ↔ DescartesAxioms W ι R E Perf := by
  have hG : HGodlike Perf (fun _ _ => True) = SupremelyPerfect Perf := by
    funext x w
    exact propext ⟨fun h φ hφ => h φ trivial hφ, fun h φ _ hφ => h φ hφ⟩
  have hNE : HNecExistence R E (fun _ _ => True) = NecExistence R E := by
    funext x w
    exact propext
      ⟨fun h φ hφ => h φ trivial ⟨hφ.1, fun ψ _ hψ => hφ.2 ψ hψ⟩,
        fun h φ _ hφ => h φ ⟨hφ.1, fun ψ hψ => hφ.2 ψ trivial hψ⟩⟩
  constructor
  · intro h
    exact ⟨h.R_refl, h.R_symm, h.R_trans, fun w => hG ▸ h.D1 w, fun w => hNE ▸ h.D2 w,
      fun w => hG ▸ h.D3 w⟩
  · intro h
    exact ⟨h.R_refl, h.R_symm, h.R_trans, fun w => hG.symm ▸ h.D1 w,
      fun w => hNE.symm ▸ h.D2 w, fun w => hG.symm ▸ h.D3 w⟩

/-- **Descartes's system with `D3` in Henkin semantics.** Some frame supports it that is a
    frame of tier 0, but not of tier 1. -/
theorem henkin_descartes_not_tier_one :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop),
      (∃ (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
        Comprehensive R E Perf D ∧ HenkinDescartes R E Perf D) ∧
      FrameClass R E .zero ∧ ¬ FrameClass R E .one := by
  refine ⟨Seq, Unit, total, sometimes,
    ⟨hasItThere, supportDomains, hasItThere_comprehensive, hasItThere_descartes⟩,
    ⟨s5_total, fun _ => ⟨fun _ => true, trivial, (), rfl⟩⟩, fun h => ?_⟩
  obtain ⟨_, hx⟩ := h.2 (fun _ => false)
  exact Bool.false_ne_true hx

/-- So in Henkin semantics, the conclusion of Descartes's argument does not follow from
    its axioms: at some world, no supremely perfect being exists. -/
theorem henkin_descartes_conclusion_fails :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (Perf : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Comprehensive R E Perf D ∧ HenkinDescartes R E Perf D ∧
      ¬ ∀ w, ∃ x, E x w ∧ HGodlike Perf D x w := by
  refine ⟨Seq, Unit, total, sometimes, hasItThere, supportDomains, hasItThere_comprehensive,
    hasItThere_descartes, fun h => ?_⟩
  obtain ⟨_, hx, _⟩ := h (fun _ => false)
  exact Bool.false_ne_true hx

/-! ## 6. `A4` and the conclusion `T3` -/

/-- **`T3` does not give back `A4` in Henkin semantics.** There is a Henkin model on an S5
    frame in which `A1`, `A2`, `A3`, `A5` and `T3` hold, but not `A4`. -/
theorem henkin_A4_not_from_T3 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Nonempty W ∧ S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      (∀ w v, R w v → ∃ x, E x v ∧ HGodlike P D x v) ∧
      ¬ ∀ w φ, D .property φ → P φ w → ∀ v, R w v → P φ v :=
  ⟨Seq, Unit, total, always, hasIt, supportDomains, ⟨fun _ => true⟩, s5_total,
    hasIt_comprehensive, fun _ _ _ => Iff.rfl,
    fun w _ _ _ _ h1 h2 => h2 w trivial () trivial h1, fun _ _ _ h => h,
    fun _ _ hφ he => (no_essence 0 (fun _ _ => rfl) trivial hφ he).elim,
    fun _ _ _ => ⟨(), trivial, fun _ _ h => h⟩,
    fun h => Bool.false_ne_true
      (h (fun _ => true) _ (hasIt_comprehensive.const firstBit_mem) rfl
        (fun _ => false) trivial)⟩

/-- **`T3` needs `A4` in Henkin semantics.** There is a Henkin model on an S5 frame in
    which `A1`, `A2`, `A3` and `A5` hold, but not `T3`. -/
theorem henkin_T3_needs_A4 :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop) (D : Domains W ι),
      Nonempty W ∧ S5Frame R ∧ Comprehensive R E P D ∧
      (∀ w φ, D .property φ → (¬ P φ w ↔ P (fun x v => ¬ φ x v) w)) ∧
      (∀ w φ ψ, D .property φ → D .property ψ → P φ w →
        (∀ v, R w v → ∀ y, E y v → φ y v → ψ y v) → P ψ w) ∧
      (∀ w, P (HGodlike P D) w) ∧
      (∀ w, P (HNecExistence R E D) w) ∧
      ¬ ∀ w v, R w v → ∃ x, E x v ∧ HGodlike P D x v :=
  ⟨Seq, Unit, total, sometimes, hasItThere, supportDomains, ⟨fun _ => true⟩, s5_total,
    hasItThere_comprehensive, fun _ _ _ => Iff.rfl,
    fun w _ _ _ _ h1 h2 => h2 (setFirst w) trivial () rfl h1,
    hasItThere_descartes.D1, hasItThere_descartes.D2, fun h => by
      obtain ⟨_, hx, _⟩ := h (fun _ => true) (fun _ => false) trivial
      exact Bool.false_ne_true hx⟩

end HenkinSemantics
