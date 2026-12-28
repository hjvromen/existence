/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.HenkinTiers
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The frames of Descartes's system with `D3` in Henkin semantics

`HenkinTiers.lean` shows that Descartes's system with `D3` lies strictly between tier 0
and tier 3 in Henkin semantics. This file determines its frames, provided that only
finitely many different domains occur in each cluster.

* `DescartesFrame`: the frame is S5, and in every cluster either the domain is constant
  and nonempty, or infinitely many worlds have one and the same nonempty domain.
* `henkinDescartes_of_descartesFrame`: every such frame supports the system, without any
  condition on the number of domains.
* `henkinDescartes_iff_descartesFrame`: if each cluster has finitely many different
  domains, no other frames support it.
* `henkinDescartes_iff_descartesFrame_of_finite`: the case of finitely many individuals.
* `henkinDescartes_iff_tier_three`: if all clusters are finite, the frames are exactly
  those of tier 3, as for Scott's and Maydole's systems.
-/

open FrameClassification

namespace HenkinSemantics

variable {W ι : Type}

/-- The worlds `v` and `u` have the same domain. -/
def SameDomain (E : ι → W → Prop) (v u : W) : Prop := ∀ x, E x v ↔ E x u

/-- In the cluster of `w`, the domain is constant and nonempty. -/
def ConstantAt (R : W → W → Prop) (E : ι → W → Prop) (w : W) : Prop :=
  (∃ x, E x w) ∧ ∀ v, R w v → SameDomain E v w

/-- The domain of `u` is nonempty, and infinitely many worlds of its cluster have it. -/
def RepeatedAt (R : W → W → Prop) (E : ι → W → Prop) (u : W) : Prop :=
  (∃ x, E x u) ∧ {v | R u v ∧ SameDomain E v u}.Infinite

/-- The condition on frames: every cluster has a constant nonempty domain, or it has
    infinitely many worlds with one and the same nonempty domain. -/
def DescartesFrame (R : W → W → Prop) (E : ι → W → Prop) : Prop :=
  S5Frame R ∧ ∀ w, ConstantAt R E w ∨ ∃ u, R w u ∧ RepeatedAt R E u

/-! ## 1. The condition is necessary -/

section Necessary

variable {R : W → W → Prop} {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
  {D : Domains W ι}

theorem Comprehensive.prop_and (hC : Comprehensive R E P D) {p q : W → Prop}
    (hp : D .prop p) (hq : D .prop q) : D .prop (fun v => p v ∧ q v) := by
  have h := hC.term (Γ := [.prop, .prop]) (a := .prop)
    (.and (.var (.s .z)) (.var .z)) ((env₁ p).cons q) (cons_mem hq (env₁_mem hp))
  refine cast (congrArg (D .prop) ?_) h
  funext v
  simp [HTm.eval, HEnv.cons]

theorem Comprehensive.prop_not (hC : Comprehensive R E P D) {p : W → Prop}
    (hp : D .prop p) : D .prop (fun v => ¬ p v) :=
  hC.term (Γ := [.prop]) (.neg (.var .z)) (env₁ p) (env₁_mem hp)

theorem Comprehensive.prop_app (hC : Comprehensive R E P D) {φ : ι → W → Prop}
    (hφ : D .property φ) (x : ι) : D .prop (φ x) :=
  hC.term (Γ := [.property, .indiv]) (a := .prop) (.app (.var .z) (.var (.s .z)))
    (HEnv.cons (a := .property) φ (env₁ (a := .indiv) x))
    (cons_mem hφ (env₁_mem (hC.indiv x)))

/-- Finitely many worlds that differ from `v` in some admitted proposition can be excluded
    by a single admitted proposition that is true at `v`. -/
theorem exists_separator (hC : Comprehensive R E P D) (v : W) {S : Set W} (hS : S.Finite) :
    ∃ p, D .prop p ∧ p v ∧
      ∀ u ∈ S, p u → ∀ q, D .prop q → q v → q u := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    by_cases hne : ∃ q, D .prop q ∧ q v
    · obtain ⟨q, hq, hqv⟩ := hne
      exact ⟨q, hq, hqv, fun _ h => h.elim⟩
    · -- some proposition is true at `v`
      refine ⟨fun u => ¬ (P E u ∧ ¬ P E u), hC.prop_not (hC.prop_and ?_ (hC.prop_not ?_)),
        fun h => h.2 h.1, fun _ h => h.elim⟩ <;>
      exact hC.term (a := .prop) (.app .pos .exi) HEnv.nil nil_mem
  | @insert a S _ _ ih =>
    obtain ⟨p, hp, hpv, hpS⟩ := ih
    by_cases ha : ∀ q, D .prop q → q v → q a
    · refine ⟨p, hp, hpv, fun u hu => ?_⟩
      rcases hu with rfl | hu
      · exact fun _ => ha
      · exact hpS u hu
    · push_neg at ha
      obtain ⟨q, hq, hqv, hqa⟩ := ha
      refine ⟨_, hC.prop_and hp hq, ⟨hpv, hqv⟩, fun u hu hpu => ?_⟩
      rcases hu with rfl | hu
      · exact (hqa hpu.2).elim
      · exact hpS u hu hpu.1

/-- If the cluster of `v` has finitely many domains, and only finitely many of its worlds
    have the domain of `v`, then some admitted proposition is true at `v` and entails, in
    this cluster, every admitted proposition that is true at `v`. -/
theorem exists_atom (hC : Comprehensive R E P D) (v : W)
    (hdom : {d : ι → Prop | ∃ u, R v u ∧ d = fun x => E x u}.Finite)
    (hfin : {u | R v u ∧ SameDomain E u v}.Finite) :
    ∃ p, D .prop p ∧ p v ∧ ∀ u, R v u → p u → ∀ q, D .prop q → q v → q u := by
  classical
  -- one world for every domain
  let f : (ι → Prop) → W := fun d =>
    if h : ∃ u, R v u ∧ d = fun x => E x u then h.choose else v
  obtain ⟨p, hp, hpv, hpS⟩ := exists_separator hC v hfin
  -- a proposition that excludes all other domains
  have hd : ∀ T : Set (ι → Prop), T.Finite → ∃ r, D .prop r ∧ r v ∧
      ∀ u, (fun x => E x u) ∈ T → r u → SameDomain E u v := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty => exact ⟨p, hp, hpv, fun _ h => h.elim⟩
    | @insert d T _ _ ih =>
      obtain ⟨r, hr, hrv, hrT⟩ := ih
      by_cases hdv : ∀ x, d x ↔ E x v
      · refine ⟨r, hr, hrv, fun u hu hru => ?_⟩
        rcases hu with hu | hu
        · exact fun x => (iff_of_eq (congrFun hu x)).trans (hdv x)
        · exact hrT u hu hru
      · push_neg at hdv
        obtain ⟨x, hx⟩ := hdv
        by_cases hxv : E x v
        · refine ⟨_, hC.prop_and hr (hC.exists_indiv x), ⟨hrv, hxv⟩, fun u hu hru => ?_⟩
          rcases hu with hu | hu
          · have h1 : E x u = d x := congrFun hu x
            have h2 : d x := h1 ▸ hru.2
            rcases hx with ⟨_, h⟩ | ⟨h, _⟩
            · exact (h hxv).elim
            · exact (h h2).elim
          · exact hrT u hu hru.1
        · refine ⟨_, hC.prop_and hr (hC.prop_not (hC.exists_indiv x)), ⟨hrv, hxv⟩,
            fun u hu hru => ?_⟩
          rcases hu with hu | hu
          · have h1 : E x u = d x := congrFun hu x
            have h2 : ¬ d x := h1 ▸ hru.2
            rcases hx with ⟨h, _⟩ | ⟨_, h⟩
            · exact (h2 h).elim
            · exact (hxv h).elim
          · exact hrT u hu hru.1
  obtain ⟨r, hr, hrv, hrT⟩ := hd _ hdom
  exact ⟨_, hC.prop_and hp hr, ⟨hpv, hrv⟩, fun u hu hpu =>
    hpS u ⟨hu, hrT u ⟨u, hu, rfl⟩ hpu.2⟩ hpu.1⟩

/-- **Necessity.** If each cluster has finitely many domains, a frame that supports
    Descartes's system with `D3` satisfies the condition. -/
theorem descartesFrame_of_henkinDescartes
    (hdom : ∀ w, {d : ι → Prop | ∃ u, R w u ∧ d = fun x => E x u}.Finite)
    (h : HenkinFrame R E (.base .descartes)) : DescartesFrame R E := by
  obtain ⟨P, D, hC, h⟩ := h
  refine ⟨⟨h.R_refl, h.R_symm, h.R_trans⟩, fun w => ?_⟩
  obtain ⟨v, hwv, x, hx, hG⟩ := h.D3 w
  by_cases hinf : {u | R v u ∧ SameDomain E u v}.Infinite
  · exact Or.inr ⟨v, hwv, ⟨x, hx⟩, hinf⟩
  left
  obtain ⟨p, hp, hpv, hatom⟩ := exists_atom hC v (hdom v) (Set.not_infinite.mp hinf)
  have hNE : HNecExistence R E D x v := hG _ hC.necExistence (h.D2 v)
  -- being `x`, together with the proposition `p`, is an essence of `x` at `v`
  have hess : HEssence R E D (fun y u => y = x ∧ p u) x v := by
    refine ⟨⟨rfl, hpv⟩, fun ψ hψ hψx u hu y _ hy => ?_⟩
    obtain ⟨rfl, hpu⟩ := hy
    exact hatom u hu hpu _ (hC.prop_app hψ y) hψx
  have hall : ∀ u, R v u → SameDomain E u v := by
    intro u hu
    obtain ⟨_, _, _, hpu⟩ := hNE _ (hC.and (hC.eqTo x) (hC.const hp)) hess u hu
    intro y
    constructor
    · intro hy
      by_contra hn
      exact hatom u hu hpu _ (hC.prop_not (hC.exists_indiv y)) hn hy
    · exact hatom u hu hpu _ (hC.exists_indiv y)
  have hvw := h.R_symm w v hwv
  exact ⟨⟨x, (hall w hvw x).mpr hx⟩, fun u hu y =>
    (hall u (h.R_trans v w u hvw hu) y).trans (hall w hvw y).symm⟩

end Necessary

/-! ## 2. Permutations of the worlds acting on all types -/

namespace PermModel

/-- The action of a permutation of the worlds on the objects of every type. -/
def act (σ : Equiv.Perm W) : (a : HTy) → HInterp W ι a → HInterp W ι a
  | .indiv => fun x => x
  | .prop => fun p w => p (σ⁻¹ w)
  | .arr a b => fun f x => act σ b (f (act σ⁻¹ a x))

theorem act_one : ∀ (a : HTy) (x : HInterp W ι a), act 1 a x = x
  | .indiv, _ => rfl
  | .prop, _ => rfl
  | .arr a b, f => by
      funext x
      show act 1 b (f (act (1 : Equiv.Perm W)⁻¹ a x)) = f x
      rw [inv_one, act_one a, act_one b]

theorem act_mul (σ τ : Equiv.Perm W) :
    ∀ (a : HTy) (x : HInterp W ι a), act (σ * τ) a x = act σ a (act τ a x)
  | .indiv, _ => rfl
  | .prop, p => by
      funext w
      show p ((σ * τ)⁻¹ w) = p (τ⁻¹ (σ⁻¹ w))
      rw [mul_inv_rev]; rfl
  | .arr a b, f => by
      funext x
      show act (σ * τ) b (f (act (σ * τ)⁻¹ a x)) =
        act σ b (act τ b (f (act τ⁻¹ a (act σ⁻¹ a x))))
      rw [mul_inv_rev, act_mul τ⁻¹ σ⁻¹ a, act_mul σ τ b]

theorem act_inv_act (σ : Equiv.Perm W) (a : HTy) (x : HInterp W ι a) :
    act σ⁻¹ a (act σ a x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (σ : Equiv.Perm W) (a : HTy) (x : HInterp W ι a) :
    act σ a (act σ⁻¹ a x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

/-- A decreasing sequence of equivalence relations on the worlds. Two worlds related by
    `Q n` cannot be told apart by an object of level `n`. -/
structure Levels (Q : ℕ → W → W → Prop) : Prop where
  symm : ∀ n v w, Q n v w → Q n w v
  trans : ∀ n u v w, Q n u v → Q n v w → Q n u w
  anti : ∀ m n v w, m ≤ n → Q n v w → Q m v w

/-- The permutations of level `n`: they preserve all the relations, the clusters and the
    domains, and they move a world only to a world that is related to it by `Q n`. -/
structure InLevel (R : W → W → Prop) (E : ι → W → Prop) (Q : ℕ → W → W → Prop) (n : ℕ)
    (σ : Equiv.Perm W) : Prop where
  cluster : ∀ w, R w (σ w)
  domain : ∀ x w, E x (σ w) ↔ E x w
  pres : ∀ m v w, Q m (σ v) (σ w) ↔ Q m v w
  level : ∀ w, Q n w (σ w)

variable {R : W → W → Prop} {E : ι → W → Prop} {Q : ℕ → W → W → Prop}

theorem InLevel.mono (hQ : Levels Q) {m n : ℕ} (hmn : m ≤ n) {σ : Equiv.Perm W}
    (h : InLevel R E Q n σ) : InLevel R E Q m σ :=
  ⟨h.cluster, h.domain, h.pres, fun w => hQ.anti m n _ _ hmn (h.level w)⟩

theorem InLevel.inv (hS : S5Frame R) (hQ : Levels Q) {n : ℕ} {σ : Equiv.Perm W}
    (h : InLevel R E Q n σ) : InLevel R E Q n σ⁻¹ := by
  have e : ∀ w, σ (σ⁻¹ w) = w := fun w => σ.apply_symm_apply w
  refine ⟨fun w => ?_, fun x w => ?_, fun m v w => ?_, fun w => ?_⟩
  · have := h.cluster (σ⁻¹ w)
    rw [e] at this
    exact hS.2.1 _ _ this
  · have := h.domain x (σ⁻¹ w)
    rw [e] at this
    exact this.symm
  · have := h.pres m (σ⁻¹ v) (σ⁻¹ w)
    rw [e, e] at this
    exact this.symm
  · have := h.level (σ⁻¹ w)
    rw [e] at this
    exact hQ.symm _ _ _ this

theorem InLevel.conj (hS : S5Frame R) (hQ : Levels Q) {n : ℕ} {σ τ : Equiv.Perm W}
    (hσ : InLevel R E Q 0 σ) (hτ : InLevel R E Q n τ) : InLevel R E Q n (σ⁻¹ * τ * σ) := by
  have hi := hσ.inv hS hQ
  have e : ∀ w, σ⁻¹ (σ w) = w := fun w => σ.symm_apply_apply w
  refine ⟨fun w => ?_, fun x w => ?_, fun m v w => ?_, fun w => ?_⟩
  · exact hS.2.2 _ _ _ (hσ.cluster w)
      (hS.2.2 _ _ _ (hτ.cluster (σ w)) (hi.cluster (τ (σ w))))
  · exact (hi.domain x _).trans ((hτ.domain x _).trans (hσ.domain x w))
  · exact (hi.pres m _ _).trans ((hτ.pres m _ _).trans (hσ.pres m v w))
  · have h1 := (hi.pres n (σ w) (τ (σ w))).mpr (hτ.level (σ w))
    rw [e] at h1
    exact h1

/-- **The domains**: an object is admitted if, for some `n`, all permutations of level `n`
    leave it unchanged. -/
def levelDomains (R : W → W → Prop) (E : ι → W → Prop) (Q : ℕ → W → W → Prop) :
    Domains W ι :=
  fun a x => ∃ n, ∀ σ, InLevel R E Q n σ → act σ a x = x

theorem levelDomains_act (hS : S5Frame R) (hQ : Levels Q) {a : HTy} {x : HInterp W ι a}
    {σ : Equiv.Perm W} (hσ : InLevel R E Q 0 σ) (hx : levelDomains R E Q a x) :
    levelDomains R E Q a (act σ a x) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, fun τ hτ => ?_⟩
  have h1 := hn _ (hσ.conj hS hQ hτ)
  have h2 : act σ a (act (σ⁻¹ * τ * σ) a x) = act τ a (act σ a x) := by
    rw [← act_mul, ← act_mul]
    congr 1
    group
  rw [← h2, h1]

variable {P : (ι → W → Prop) → W → Prop}

/-- The action on an assignment. -/
def actEnv (σ : Equiv.Perm W) {Γ : List HTy} (e : HEnv W ι Γ) : HEnv W ι Γ :=
  fun b v => act σ b (e b v)

theorem actEnv_cons (σ : Equiv.Perm W) {Γ : List HTy} {a : HTy} (x : HInterp W ι a)
    (e : HEnv W ι Γ) : actEnv σ (e.cons x) = (actEnv σ e).cons (act σ a x) := by
  funext b v; cases v <;> rfl

/-- A permutation of level 0 that leaves positivity unchanged commutes with the value of
    every term. -/
theorem eval_act (hS : S5Frame R) (hQ : Levels Q) {σ : Equiv.Perm W}
    (hσ : InLevel R E Q 0 σ) (hP : act σ (.arr .property .prop) P = P) :
    ∀ {Γ : List HTy} {a : HTy} (t : HTm Γ a) (e : HEnv W ι Γ),
      act σ a (t.eval R E P (levelDomains R E Q) e) =
        t.eval R E P (levelDomains R E Q) (actEnv σ e) := by
  have hi := hσ.inv hS hQ
  intro Γ a t
  induction t with
  | var v => exact fun _ => rfl
  | @app _ a b f s ihf ihs =>
    intro e
    show act σ b (f.eval R E P (levelDomains R E Q) e (s.eval R E P (levelDomains R E Q) e)) =
      f.eval R E P (levelDomains R E Q) (actEnv σ e)
        (s.eval R E P (levelDomains R E Q) (actEnv σ e))
    rw [← ihf e, ← ihs e]
    show _ = act σ b (f.eval R E P (levelDomains R E Q) e (act σ⁻¹ a (act σ a _)))
    rw [act_inv_act]
  | @lam _ a b t ih =>
    intro e
    funext x
    show act σ b (t.eval R E P (levelDomains R E Q) (e.cons (act σ⁻¹ a x))) =
      t.eval R E P (levelDomains R E Q) ((actEnv σ e).cons x)
    rw [ih, actEnv_cons, act_act_inv]
  | exi =>
    intro _
    funext x w
    exact propext (hi.domain x w)
  | pos => exact fun _ => hP
  | eq s t ihs iht =>
    intro e
    funext w
    exact congrArg₂ (fun x y : ι => x = y) (ihs e) (iht e)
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
    show (∀ v, R (σ⁻¹ w) v → t.eval R E P (levelDomains R E Q) e v) =
      (∀ v, R w v → t.eval R E P (levelDomains R E Q) (actEnv σ e) v)
    rw [← ih e]
    refine propext ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · exact h (σ⁻¹ v) (hS.2.2 _ _ _ (hS.2.1 _ _ (hi.cluster w))
        (hS.2.2 _ _ _ hv (hi.cluster v)))
    · have h1 : t.eval R E P (levelDomains R E Q) e (σ⁻¹ (σ v)) :=
        h (σ v) (hS.2.2 _ _ _ (hi.cluster w) (hS.2.2 _ _ _ hv (hσ.cluster v)))
      rwa [show σ⁻¹ (σ v) = v from σ.symm_apply_apply v] at h1
  | @all _ a t ih =>
    intro e
    funext w
    show (∀ x, levelDomains R E Q a x →
        t.eval R E P (levelDomains R E Q) (e.cons x) (σ⁻¹ w)) =
      (∀ x, levelDomains R E Q a x →
        t.eval R E P (levelDomains R E Q) ((actEnv σ e).cons x) w)
    refine propext ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have h1 := h (act σ⁻¹ a x) (levelDomains_act hS hQ hi hx)
      have h2 := congrFun (ih (e.cons (act σ⁻¹ a x))) w
      rw [actEnv_cons, act_act_inv] at h2
      exact h2 ▸ h1
    · have h1 := h (act σ a x) (levelDomains_act hS hQ hσ hx)
      have h2 := congrFun (ih (e.cons x)) w
      rw [actEnv_cons] at h2
      exact Eq.mpr h2 h1

/-- An assignment of admitted objects to finitely many variables has a common level. -/
theorem env_bound (hQ : Levels Q) : ∀ (Γ : List HTy) (e : HEnv W ι Γ),
    (∀ b v, levelDomains R E Q b (e b v)) →
      ∃ n, ∀ σ, InLevel R E Q n σ → actEnv σ e = e
  | [], _, _ => ⟨0, fun _ _ => by funext b v; cases v⟩
  | _ :: Γ, e, he => by
      obtain ⟨n, hn⟩ := env_bound hQ Γ (fun b v => e b (.s v)) fun b v => he b (.s v)
      obtain ⟨m, hm⟩ := he _ .z
      refine ⟨max n m, fun σ hσ => ?_⟩
      funext b v
      cases v with
      | z => exact hm σ (hσ.mono hQ (le_max_right n m))
      | s v => exact congrFun (congrFun (hn σ (hσ.mono hQ (le_max_left n m))) b) v

/-- **Comprehension** holds if positivity is left unchanged by all permutations of
    level 0. -/
theorem levelDomains_comprehensive (hS : S5Frame R) (hQ : Levels Q)
    (hP : ∀ σ, InLevel R E Q 0 σ → act σ (.arr .property .prop) P = P) :
    Comprehensive R E P (levelDomains R E Q) where
  indiv := fun _ => ⟨0, fun _ _ => rfl⟩
  term := by
    intro Γ a t e he
    obtain ⟨n, hn⟩ := env_bound hQ Γ e he
    refine ⟨n, fun σ hσ => ?_⟩
    have h0 := hσ.mono hQ (Nat.zero_le n)
    rw [eval_act hS hQ h0 (hP σ h0) t e, hn σ hσ]

/-- An admitted property of level `n` does not distinguish `w` from `σ w`. -/
theorem property_move (hS : S5Frame R) (hQ : Levels Q) {n : ℕ} {φ : ι → W → Prop}
    (hφ : ∀ σ, InLevel R E Q n σ → act σ .property φ = φ) {σ : Equiv.Perm W}
    (hσ : InLevel R E Q n σ) {x : ι} {w : W} (h : φ x w) : φ x (σ w) := by
  have h1 : φ x (σ⁻¹⁻¹ w) = φ x w := congrFun (congrFun (hφ _ (hσ.inv hS hQ)) x) w
  rw [inv_inv] at h1
  exact h1 ▸ h

/-! ## 3. Digits on an infinite set of worlds -/

/-- On an infinite set `K` of worlds, we can give every world a finite set of numbers, its
    digits, in such a way that every single digit can be changed by a permutation that
    leaves all worlds outside `K` in their place. -/
theorem exists_digits {K : Set W} (hK : K.Infinite) :
    ∃ (c : W → Finset ℕ) (t : ℕ → Equiv.Perm W),
      (∀ n v, v ∉ K → t n v = v) ∧
      (∀ n v, v ∈ K → t n v ∈ K ∧ ∀ m, m ∈ c (t n v) ↔ (m ∈ c v ↔ m ≠ n)) := by
  classical
  haveI : Infinite K := hK.to_subtype
  have hcard : Cardinal.mk K = Cardinal.mk (K × Finset ℕ) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_finset_of_infinite,
      Cardinal.mk_nat]
    exact (Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk K)).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let s : ℕ → Equiv.Perm (Finset ℕ) := fun n =>
    Function.Involutive.toPerm (fun a => symmDiff a {n}) fun a => symmDiff_symmDiff_cancel_right _ _
  let g : ℕ → Equiv.Perm K := fun n =>
    e.trans (((Equiv.refl K).prodCongr (s n)).trans e.symm)
  refine ⟨fun v => if h : v ∈ K then (e ⟨v, h⟩).2 else ∅, fun n => (g n).ofSubtype,
    fun n v hv => Equiv.Perm.ofSubtype_apply_of_not_mem _ hv, fun n v hv => ?_⟩
  have h1 : (g n).ofSubtype v = g n ⟨v, hv⟩ := Equiv.Perm.ofSubtype_apply_of_mem _ hv
  refine ⟨h1 ▸ (g n ⟨v, hv⟩).2, fun m => ?_⟩
  rw [h1]
  have h2 : (e (g n ⟨v, hv⟩)).2 = symmDiff (e ⟨v, hv⟩).2 {n} := by
    simp [g, s, Function.Involutive.toPerm]
  simp only [Subtype.coe_prop, dif_pos hv, dite_true, Subtype.coe_eta, h2, Finset.mem_symmDiff,
    Finset.mem_singleton]
  tauto

end PermModel

/-! ## 4. The condition is sufficient -/

section Sufficient

open PermModel

variable {R : W → W → Prop} {E : ι → W → Prop}

theorem SameDomain.symm {v u : W} (h : SameDomain E v u) : SameDomain E u v :=
  fun x => (h x).symm

theorem SameDomain.trans {v u z : W} (h : SameDomain E v u) (h' : SameDomain E u z) :
    SameDomain E v z := fun x => (h x).trans (h' x)

theorem ConstantAt.move (hS : S5Frame R) {w v : W} (hv : R w v) (h : ConstantAt R E w) :
    ConstantAt R E v :=
  ⟨h.1.imp fun x hx => (h.2 v hv x).mpr hx,
    fun u hu => (h.2 u (hS.2.2 _ _ _ hv hu)).trans (h.2 v hv).symm⟩

/-- **Sufficiency.** Every frame that satisfies the condition supports Descartes's system
    with `D3` in Henkin semantics. -/
theorem henkinDescartes_of_descartesFrame (hF : DescartesFrame R E) :
    HenkinFrame R E (.base .descartes) := by
  classical
  obtain ⟨hS, hF⟩ := hF
  have hS' := hS
  obtain ⟨hrefl, hsymm, htrans⟩ := hS'
  by_cases hW : Nonempty W
  swap
  · exact ⟨fun _ _ => True, fun _ _ => True, ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      hrefl, hsymm, htrans, fun w => (hW ⟨w⟩).elim, fun w => (hW ⟨w⟩).elim,
      fun w => (hW ⟨w⟩).elim⟩
  -- in every cluster, choose a world whose domain occurs infinitely often
  let r : W → W := fun w => Classical.epsilon fun u => R w u ∧ RepeatedAt R E u
  have hr : ∀ w, ¬ ConstantAt R E w → R w (r w) ∧ RepeatedAt R E (r w) :=
    fun w h => Classical.epsilon_spec ((hF w).resolve_left h)
  have hrr : ∀ w v, R w v → r w = r v := by
    intro w v h
    have hE : (fun u => R w u ∧ RepeatedAt R E u) = (fun u => R v u ∧ RepeatedAt R E u) :=
      funext fun u => propext ⟨fun k => ⟨htrans _ _ _ (hsymm _ _ h) k.1, k.2⟩,
        fun k => ⟨htrans _ _ _ h k.1, k.2⟩⟩
    exact congrArg Classical.epsilon hE
  -- the infinite class of a chosen world, with its digits
  let K : W → Set W := fun u => {v | R u v ∧ SameDomain E v u}
  have hdig : ∀ u, ∃ (c : W → Finset ℕ) (t : ℕ → Equiv.Perm W), (K u).Infinite →
      (∀ n v, v ∉ K u → t n v = v) ∧
      (∀ n v, v ∈ K u → t n v ∈ K u ∧ ∀ m, m ∈ c (t n v) ↔ (m ∈ c v ↔ m ≠ n)) := by
    intro u
    by_cases h : (K u).Infinite
    · obtain ⟨c, t, hct⟩ := exists_digits h
      exact ⟨c, t, fun _ => hct⟩
    · exact ⟨fun _ => ∅, fun _ => 1, fun k => (h k).elim⟩
  choose c t hct using hdig
  -- the special worlds: those in the infinite class of their cluster
  let S : W → Prop := fun w => ¬ ConstantAt R E w ∧ w ∈ K (r w)
  let Q : ℕ → W → W → Prop := fun n v w => R v w ∧ (S v ↔ S w) ∧
    (S v → ∀ m, m < n → (m ∈ c (r v) v ↔ m ∈ c (r w) w))
  have hQ : Levels Q := by
    refine ⟨fun n v w h => ⟨hsymm _ _ h.1, h.2.1.symm, fun k m hm =>
      (h.2.2 (h.2.1.mpr k) m hm).symm⟩, fun n u v w h h' => ⟨htrans _ _ _ h.1 h'.1,
      h.2.1.trans h'.2.1, fun k m hm => (h.2.2 k m hm).trans (h'.2.2 (h.2.1.mp k) m hm)⟩,
      fun m n v w hmn h => ⟨h.1, h.2.1, fun k j hj => h.2.2 k j (lt_of_lt_of_le hj hmn)⟩⟩
  have hnc : ∀ {w v}, R w v → (ConstantAt R E w ↔ ConstantAt R E v) := fun h =>
    ⟨fun k => k.move hS h, fun k => k.move hS (hsymm _ _ h)⟩
  -- changing one digit is a permutation of the corresponding level
  have hdigit : ∀ w, S w → ∀ n, InLevel R E Q n (t (r w) n) := by
    intro w hw n
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨hout, hin⟩ := hct (r w) (hr w hw1).2.2
    have hKS : ∀ v, v ∈ K (r w) → S v ∧ r v = r w := by
      intro v hv
      have hvw : R w v := htrans _ _ _ (hr w hw1).1 hv.1
      have he := hrr w v hvw
      exact ⟨⟨fun k => hw1 ((hnc hvw).mpr k), he ▸ hv⟩, he.symm⟩
    have hcl : ∀ v, R v (t (r w) n v) := by
      intro v
      by_cases hv : v ∈ K (r w)
      · exact htrans _ _ _ (hsymm _ _ hv.1) (hin n v hv).1.1
      · rw [hout n v hv]; exact hrefl v
    have hSS : ∀ v, S v ↔ S (t (r w) n v) := by
      intro v
      by_cases hv : v ∈ K (r w)
      · exact ⟨fun _ => (hKS _ (hin n v hv).1).1, fun _ => (hKS v hv).1⟩
      · rw [hout n v hv]
    -- a digit of the image
    have hc : ∀ v, S v → ∀ m, m ∈ c (r (t (r w) n v)) (t (r w) n v) ↔
        (m ∈ c (r v) v ↔ (v ∈ K (r w) → m ≠ n)) := by
      intro v _ m
      by_cases hv : v ∈ K (r w)
      · rw [(hKS _ (hin n v hv).1).2, (hKS v hv).2, (hin n v hv).2 m]
        simp [hv]
      · rw [hout n v hv]; simp [hv]
    refine ⟨hcl, fun x v => ?_, fun m v u => ?_, fun v => ⟨hcl v, hSS v, fun hv m hm => ?_⟩⟩
    · by_cases hv : v ∈ K (r w)
      · exact ((hin n v hv).1.2 x).trans (hv.2 x).symm
      · rw [hout n v hv]
    · have hRR : R (t (r w) n v) (t (r w) n u) ↔ R v u :=
        ⟨fun k => htrans _ _ _ (hcl v) (htrans _ _ _ k (hsymm _ _ (hcl u))),
          fun k => htrans _ _ _ (hsymm _ _ (hcl v)) (htrans _ _ _ k (hcl u))⟩
      show (R _ _ ∧ (S _ ↔ S _) ∧ (S _ → _)) ↔ (R _ _ ∧ (S _ ↔ S _) ∧ (S _ → _))
      rw [hRR, ← hSS v, ← hSS u]
      refine and_congr_right fun hvu => and_congr_right fun hSvu => ?_
      refine forall_congr' fun hSv => forall_congr' fun j => imp_congr_right fun _ => ?_
      rw [hc v hSv j, hc u (hSvu.mp hSv) j]
      -- in one cluster, two special worlds are both in the class or both outside it
      have hKK : v ∈ K (r w) ↔ u ∈ K (r w) := by
        have he := hrr v u hvu
        have hv2 := hSv.2
        have hu2 := (hSvu.mp hSv).2
        constructor
        · intro k
          rw [← (hKS v k).2, he]
          exact hu2
        · intro k
          rw [← (hKS u k).2, ← he]
          exact hv2
      rw [hKK]
      tauto
    · rw [hc v hv m]
      have : m ≠ n := Nat.ne_of_lt hm
      tauto
  -- exchanging two worlds of a cluster with a constant domain has every level
  have hswap : ∀ w v, ConstantAt R E w → R w v → ∀ n, InLevel R E Q n (Equiv.swap w v) := by
    intro w v hw hwv n
    have hfix : ∀ z, ¬ R w z → Equiv.swap w v z = z := by
      intro z hz
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rintro rfl; exact hz (hrefl _)
      · rintro rfl; exact hz hwv
    have hcl : ∀ z, R z (Equiv.swap w v z) := by
      intro z
      by_cases h1 : z = w
      · subst h1; rw [Equiv.swap_apply_left]; exact hwv
      by_cases h2 : z = v
      · subst h2; rw [Equiv.swap_apply_right]; exact hsymm _ _ hwv
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hrefl z
    have hns : ∀ z, R w z → ¬ S z := fun z hz k => k.1 (hw.move hS hz)
    have hSS : ∀ z, S z ↔ S (Equiv.swap w v z) := by
      intro z
      by_cases hz : R w z
      · exact iff_of_false (hns z hz) (hns _ (htrans _ _ _ hz (hcl z)))
      · rw [hfix z hz]
    have hSf : ∀ z, S z → Equiv.swap w v z = z := fun z hz =>
      hfix z fun k => hns z k hz
    refine ⟨hcl, fun x z => ?_, fun m z u => ?_, fun z => ⟨hcl z, hSS z, fun hz m _ => ?_⟩⟩
    · by_cases hz : R w z
      · exact (hw.2 _ (htrans _ _ _ hz (hcl z)) x).trans (hw.2 z hz x).symm
      · rw [hfix z hz]
    · have hRR : R (Equiv.swap w v z) (Equiv.swap w v u) ↔ R z u :=
        ⟨fun k => htrans _ _ _ (hcl z) (htrans _ _ _ k (hsymm _ _ (hcl u))),
          fun k => htrans _ _ _ (hsymm _ _ (hcl z)) (htrans _ _ _ k (hcl u))⟩
      show (R _ _ ∧ (S _ ↔ S _) ∧ (S _ → _)) ↔ (R _ _ ∧ (S _ ↔ S _) ∧ (S _ → _))
      rw [hRR, ← hSS z, ← hSS u]
      refine and_congr_right fun _ => and_congr_right fun hzu => ?_
      refine forall_congr' fun hz => ?_
      rw [hSf z hz, hSf u (hzu.mp hz)]
    · rw [hSf z hz]
  -- the interpretation
  let T : W → Prop := fun w => ConstantAt R E w ∨ S w
  obtain ⟨w₀⟩ := hW
  haveI : Nonempty ι := by
    rcases hF w₀ with h | ⟨u, _, h⟩
    · exact ⟨h.1.choose⟩
    · exact ⟨h.1.choose⟩
  let d : W → ι := fun w => Classical.epsilon fun x => E x w
  have hdE : ∀ w, T w → E (d w) w := by
    intro w hw
    refine Classical.epsilon_spec (p := fun x => E x w) ?_
    rcases hw with hw | hw
    · exact hw.1
    · exact (hr w hw.1).2.1.imp fun x hx => (hw.2.2 x).mpr hx
  have hdd : ∀ v w, SameDomain E v w → d v = d w := fun v w h =>
    congrArg Classical.epsilon (funext fun x => propext (h x))
  let Perf : (ι → W → Prop) → W → Prop := fun φ w => T w → φ (d w) w
  have hP : ∀ σ, InLevel R E Q 0 σ → act σ (.arr .property .prop) Perf = Perf := by
    intro σ hσ
    have hi := hσ.inv hS hQ
    funext φ w
    show (T (σ⁻¹ w) → φ (d (σ⁻¹ w)) (σ⁻¹⁻¹ (σ⁻¹ w))) = (T w → φ (d w) w)
    have h1 : d (σ⁻¹ w) = d w := hdd _ _ fun x => hi.domain x w
    have h2 : T (σ⁻¹ w) = T w :=
      propext (or_congr (hnc (hi.cluster w)).symm (hi.level w).2.1.symm)
    have h3 : σ⁻¹⁻¹ (σ⁻¹ w) = w := σ⁻¹.symm_apply_apply w
    rw [h1, h2, h3]
  have hG : ∀ w, T w → HGodlike Perf (levelDomains R E Q) (d w) w :=
    fun w hw φ _ hφ => hφ hw
  refine ⟨Perf, levelDomains R E Q, levelDomains_comprehensive hS hQ hP,
    hrefl, hsymm, htrans, fun w hw => hG w hw, fun w hw => ?_, fun w => ?_⟩
  · -- necessary existence
    intro φ hφ hess v hv
    obtain ⟨n, hn⟩ := hφ
    rcases hw with hw | hw
    · -- constant domain: exchange the two worlds
      have hm := property_move hS hQ hn (hswap w v hw hv n) hess.1
      rw [Equiv.swap_apply_left] at hm
      exact ⟨d w, (hw.2 v hv _).mpr (hdE w (Or.inl hw)), hm⟩
    · -- infinite class: change digit `n`, so that `φ` is not an essence
      exfalso
      have hσ := hdigit w hw n
      have hψ : levelDomains R E Q .property (fun _ u => Q (n + 1) w u) := by
        refine ⟨n + 1, fun τ hτ => ?_⟩
        have hi := hτ.inv hS hQ
        funext _ u
        exact propext ⟨fun h => hQ.trans _ _ _ _ h (hQ.symm _ _ _ (hi.level u)),
          fun h => hQ.trans _ _ _ _ h (hi.level u)⟩
      have hself : Q (n + 1) w w := ⟨hrefl w, Iff.rfl, fun _ _ _ => Iff.rfl⟩
      have hm := property_move hS hQ hn hσ hess.1
      have h := hess.2 _ hψ hself (t (r w) n w) (hσ.cluster w) (d w)
        ((hσ.domain _ w).mpr (hdE w (Or.inr hw))) hm
      have h1 := h.2.2 hw n (Nat.lt_succ_self n)
      rw [← hrr w _ (hσ.cluster w), ((hct (r w) (hr w hw.1).2.2).2 n w hw.2).2 n] at h1
      tauto
  · by_cases hw : ConstantAt R E w
    · exact ⟨w, hrefl w, d w, hdE w (Or.inl hw), hG w (Or.inl hw)⟩
    · obtain ⟨h1, _⟩ := hr w hw
      have hT : T (r w) :=
        Or.inr ⟨fun k => hw ((hnc h1).mpr k), hrr w _ h1 ▸ ⟨hrefl _, fun _ => Iff.rfl⟩⟩
      exact ⟨r w, h1, d (r w), hdE _ hT, hG _ hT⟩

end Sufficient

/-! ## 5. The frames of Descartes's system with `D3` -/

/-- **The frames of Descartes's system with `D3` in Henkin semantics**, if only finitely
    many different domains occur in each cluster. -/
theorem henkinDescartes_iff_descartesFrame {R : W → W → Prop} {E : ι → W → Prop}
    (hdom : ∀ w, {d : ι → Prop | ∃ u, R w u ∧ d = fun x => E x u}.Finite) :
    HenkinFrame R E (.base .descartes) ↔ DescartesFrame R E :=
  ⟨descartesFrame_of_henkinDescartes hdom, henkinDescartes_of_descartesFrame⟩

/-- The case of finitely many individuals. -/
theorem henkinDescartes_iff_descartesFrame_of_finite [Finite ι] (R : W → W → Prop)
    (E : ι → W → Prop) : HenkinFrame R E (.base .descartes) ↔ DescartesFrame R E :=
  henkinDescartes_iff_descartesFrame fun _ => Set.toFinite _

/-- **If all clusters are finite**, Descartes's system with `D3` is supported by exactly
    the frames of tier 3, as are Scott's and Maydole's systems. -/
theorem henkinDescartes_iff_tier_three {R : W → W → Prop} {E : ι → W → Prop}
    (hfin : ∀ w, {v | R w v}.Finite) :
    HenkinFrame R E (.base .descartes) ↔ FrameClass R E .three := by
  refine ⟨fun h => ?_, henkinDescartes_of_tier_three⟩
  have hdom : ∀ w, {d : ι → Prop | ∃ u, R w u ∧ d = fun x => E x u}.Finite := by
    intro w
    refine ((hfin w).image fun u x => E x u).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  obtain ⟨hS, hF⟩ := descartesFrame_of_henkinDescartes hdom h
  have hc : ∀ w, ConstantAt R E w := fun w =>
    (hF w).resolve_right fun ⟨u, _, hu⟩ => hu.2 ((hfin u).subset fun _ hv => hv.1)
  exact ⟨hS, fun w v x hv hx => ((hc w).2 v hv x).mpr hx, fun w => (hc w).1⟩

end HenkinSemantics
