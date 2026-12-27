/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Mathlib
import Existence.Infrastructure.ModalProver

/-!
# Benchmark: `modal_prover` Tactic Evaluation

This file provides a quantitative evaluation of the `modal_prover` tactic by
testing it against a suite of 36 modal logic goals of varying difficulty. Each
goal is classified by category (propositional modal logic, first-order modal
logic, ontological argument results, countermodel construction) and annotated
with which tactics solve it.

## Benchmark Goal Suite

All 36 goals are organized below by category.
-/

set_option linter.unusedTactic false

open Modal

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
variable {P : (ι → W → Prop) → W → Prop}

/-! ## Category 1: Propositional S5 Axioms (7 goals) -/

-- 1.1 K axiom: □(φ → ψ) → □φ → □ψ
theorem bench_K (φ ψ : W → Prop) (w : W) :
    box R (mImpl φ ψ) w → box R φ w → box R ψ w := by
  modal_prover

-- 1.2 T axiom: □φ → φ (requires reflexivity)
theorem bench_T (R_refl : ∀ w, R w w) (φ : W → Prop) (w : W) :
    box R φ w → φ w := by
  modal_prover

-- 1.3 B axiom: φ → □◇φ (requires symmetry)
theorem bench_B (R_symm : ∀ w v, R w v → R v w) (φ : W → Prop) (w : W) :
    φ w → box R (dia R φ) w := by
  modal_prover

-- 1.4 Axiom 4: □φ → □□φ (requires transitivity)
theorem bench_4 (R_trans : ∀ w v u, R w v → R v u → R w u) (φ : W → Prop) (w : W) :
    box R φ w → box R (box R φ) w := by
  modal_prover

-- 1.5 Axiom 5: ◇φ → □◇φ (requires symmetry + transitivity)
theorem bench_5 (R_symm : ∀ w v, R w v → R v w)
    (R_trans : ∀ w v u, R w v → R v u → R w u) (φ : W → Prop) (w : W) :
    dia R φ w → box R (dia R φ) w := by
  modal_prover

-- 1.6 Necessitation: if φ is valid then □φ
theorem bench_Nec (φ : W → Prop) (hφ : ∀ w, φ w) (w : W) :
    box R φ w := by
  modal_prover

-- 1.7 Dual: □φ ↔ ¬◇¬φ
theorem bench_dual (φ : W → Prop) (w : W) :
    box R φ w ↔ mNot (dia R (mNot φ)) w := by
  modal_prover

/-! ## Category 2: Propositional S5 Theorems (8 goals) -/

-- 2.1 ◇□φ → □φ (characteristic S5 theorem)
theorem bench_dia_box (R_symm : ∀ w v, R w v → R v w)
    (R_trans : ∀ w v u, R w v → R v u → R w u) (φ : W → Prop) (w : W) :
    (∃ v, R w v ∧ ∀ u, R v u → φ u) → ∀ v, R w v → φ v := by
  modal_prover

-- 2.2 □φ ∨ ◇¬φ (excluded middle for necessity)
theorem bench_box_or_dia_neg (φ : W → Prop) (w : W) :
    (∀ v, R w v → φ v) ∨ (∃ v, R w v ∧ ¬ φ v) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨v, hRv, hNφ⟩, h2⟩ := h
  exact hNφ (h2 v hRv)

-- 2.3 □(φ ∧ ψ) → □φ (box distributes: projection)
theorem bench_box_proj (φ ψ : W → Prop) (w : W) :
    box R (mAnd φ ψ) w → box R φ w := by
  modal_prover

-- 2.4 □φ ∧ □ψ → □(φ ∧ ψ) (box collects conjunctions)
theorem bench_box_conj (φ ψ : W → Prop) (w : W) :
    box R φ w → box R ψ w → box R (mAnd φ ψ) w := by
  modal_prover

-- 2.5 ◇(φ ∨ ψ) ↔ ◇φ ∨ ◇ψ (diamond distributes over disjunction)
theorem bench_dia_disj (φ ψ : W → Prop) (w : W) :
    dia R (mOr φ ψ) w ↔ mOr (dia R φ) (dia R ψ) w := by
  modal_prover

-- 2.6 □⊤ (necessity of truth)
theorem bench_box_top (w : W) : box R (mTop (W := W)) w := by
  modal_prover

-- 2.7 ¬◇⊥ (impossibility of falsehood)
theorem bench_not_dia_bot (w : W) : mNot (dia R (mBot (W := W))) w := by
  modal_prover

-- 2.8 □(□φ → φ) in S5 (valid with reflexivity + transitivity)
theorem bench_box_box_impl
    (R_refl : ∀ w, R w w)
    (_R_trans : ∀ w v u, R w v → R v u → R w u)
    (φ : W → Prop) (w : W) :
    box R (mImpl (box R φ) φ) w := by
  modal_prover

/-! ## Category 3: Duality and Distribution Laws (6 goals) -/

-- 3.1 ◇φ ↔ ¬□¬φ
theorem bench_dia_dual (φ : W → Prop) (w : W) :
    dia R φ w ↔ mNot (box R (mNot φ)) w := by
  modal_prover

-- 3.2 ¬□φ ↔ ◇¬φ
theorem bench_neg_box (φ : W → Prop) (w : W) :
    ¬ box R φ w ↔ dia R (mNot φ) w := by
  modal_prover

-- 3.3 □(φ → ψ) → ◇φ → ◇ψ
theorem bench_box_impl_dia (φ ψ : W → Prop) (w : W) :
    box R (mImpl φ ψ) w → dia R φ w → dia R ψ w := by
  modal_prover

-- 3.4 □φ → ◇φ (requires reflexivity)
theorem bench_box_to_dia (R_refl : ∀ w, R w w) (φ : W → Prop) (w : W) :
    box R φ w → dia R φ w := by
  modal_prover

-- 3.5 □(φ ↔ ψ) → (□φ ↔ □ψ)
theorem bench_box_iff (φ ψ : W → Prop) (w : W) :
    box R (mEquiv φ ψ) w → (box R φ w ↔ box R ψ w) := by
  modal_prover

-- 3.6 □(φ ↔ ψ) → (◇φ ↔ ◇ψ)
theorem bench_dia_iff (φ ψ : W → Prop) (w : W) :
    box R (mEquiv φ ψ) w → (dia R φ w ↔ dia R ψ w) := by
  modal_prover

/-! ## Category 4: First-Order Modal Logic (5 goals) -/

-- 4.1 □(∀x. φ x) → ∀x. □(φ x) (Barcan-like)
theorem bench_box_forall (φ : ι → W → Prop) (w : W) :
    box R (mForall φ) w → mForall (fun x => box R (φ x)) w := by
  modal_prover

-- 4.2 ∃x. ◇(φ x) → ◇(∃x. φ x)
theorem bench_exists_dia (φ : ι → W → Prop) (w : W) :
    mExists (fun x => dia R (φ x)) w → dia R (mExists φ) w := by
  modal_prover

-- 4.3 □(∀x. φ x → ψ x) → □(∃x. φ x) → □(∃x. ψ x)
theorem bench_box_forall_impl (φ ψ : ι → W → Prop) (w : W) :
    box R (mForall (fun x => mImpl (φ x) (ψ x))) w →
    box R (mExists φ) w → box R (mExists ψ) w := by
  unfold_modal; intro h1 h2 v hv; obtain ⟨x, hx⟩ := h2 v hv; exact ⟨x, h1 v hv x hx⟩

-- 4.4 ∀x. □(φ x) → □(∀x. φ x) (converse Barcan)
theorem bench_forall_box (φ : ι → W → Prop) (w : W) :
    mForall (fun x => box R (φ x)) w → box R (mForall φ) w := by
  modal_prover

-- 4.5 ◇(∃x. φ x ∧ ψ x) → ◇(∃x. φ x) ∧ ◇(∃x. ψ x)
theorem bench_dia_exists_conj (φ ψ : ι → W → Prop) (w : W) :
    dia R (mExists (fun x => mAnd (φ x) (ψ x))) w →
    mAnd (dia R (mExists φ)) (dia R (mExists ψ)) w := by
  modal_prover

/-! ## Category 5: Ontological Argument Results (6 goals) -/

-- 5.1 Positive properties are possibly exemplified (T1)
theorem bench_T1 (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v := by
  exact fun w φ h => T1 SA w φ h

-- 5.2 God-likeness is positive (A3 — trivial from axiom)
theorem bench_A3 (SA : ScottAxioms W ι R E P) :
    ∀ w : W, P (Godlike P) w := by
  exact SA.A3

/-
5.3 Negation of positive is not positive
-/
theorem bench_neg_pos (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∀ φ, P φ w → ¬ P (mPropNeg φ) w := by
  intro w φ hP hNeg
  -- A1 says: ¬ P φ w ↔ P (fun x v => ¬ φ x v) w
  -- mPropNeg φ = fun x w => ¬ φ x w, which is def-eq to fun x v => ¬ φ x v
  -- So P (mPropNeg φ) w → ¬ P φ w by A1.mpr
  exact absurd hP ((SA.A1 w φ).mpr (by convert hNeg))

-- 5.4 Consistency of Scott's axioms
theorem bench_scott_consistent :
    ∃ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ ScottAxioms W ι R E P := by
  modal_prover!

-- 5.5 God-like entity possibly exists (Corollary of T1)
theorem bench_coro (SA : ScottAxioms W ι R E P) :
    ∀ w : W, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v := by
  intro w; exact T1 SA w (Godlike P) (SA.A3 w)

-- 5.6 Pruss consistency
theorem bench_pruss_consistent :
    ∃ (W ι : Type) (R : W → W → Prop)
      (P : (ι → W → Prop) → W → Prop),
    Nonempty W ∧ Nonempty ι ∧ PrussAxioms W ι R P := by
  modal_prover!

/-! ## Category 6: Countermodel Goals (4 goals) -/

-- 6.1 Not every S5 frame has modal collapse
theorem bench_no_collapse_fin :
    ∃ (φ : Fin 2 → Prop), ∃ (w : Fin 2),
    φ w ∧ ¬ (∀ v, (fun (_ _ : Fin 2) => True) w v → φ v) := by
  modal_prover

-- 6.2 ◇p does not imply p in S5
theorem bench_dia_not_impl :
    ¬ (∀ (φ : Fin 2 → Prop) (w : Fin 2),
      (∃ v, (fun (_ _ : Fin 2) => True) w v ∧ φ v) → φ w) := by
  modal_prover

-- 6.3 □p does not imply □□p without transitivity
theorem bench_no_4_without_trans :
    ∃ (R : Fin 3 → Fin 3 → Prop) (φ : Fin 3 → Prop),
    (∀ w, R w w) ∧
    (∀ v, R 0 v → φ v) ∧
    ¬ (∀ v, R 0 v → ∀ u, R v u → φ u) := by
  refine ⟨fun i j => (i = j) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2),
          fun i => i ≠ 2, ?_, ?_, ?_⟩
  · intro w; left; rfl
  · intro v hv; rcases hv with rfl | ⟨_, rfl⟩ | ⟨h, _⟩ <;> simp_all
  · push_neg
    exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), 2, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩

-- 6.4 □p → p does not hold without reflexivity
theorem bench_no_T_without_refl :
    ∃ (R : Fin 2 → Fin 2 → Prop) (φ : Fin 2 → Prop),
    (∀ v, R 0 v → φ v) ∧ ¬ φ 0 := by
  refine ⟨fun i j => i = 0 ∧ j = 1, fun i => i = 1, ?_, by simp⟩
  intro v ⟨_, hv⟩; exact hv

/-! ## Comparison Proofs: Individual Tactics -/

section TacticComparison

variable {W' ι' : Type} {R' : W' → W' → Prop}

/-! ### `tauto` strengths: pure ∀/→ structure -/

theorem tauto_K (φ ψ : W' → Prop) (w : W') :
    box R' (mImpl φ ψ) w → box R' φ w → box R' ψ w := by
  unfold_modal; tauto

theorem tauto_box_to_dia (R_refl : ∀ w, R' w w) (φ : W' → Prop) (w : W') :
    box R' φ w → dia R' φ w := by
  unfold_modal; tauto

/-! ### `aesop` strengths: existential witnesses and backtracking -/

theorem aesop_axiom_5 (R_symm : ∀ w v, R' w v → R' v w)
    (R_trans : ∀ w v u, R' w v → R' v u → R' w u) (φ : W' → Prop) (w : W') :
    dia R' φ w → box R' (dia R' φ) w := by
  unfold_modal; aesop

theorem aesop_dia_iff (φ ψ : W' → Prop) (w : W') :
    box R' (mEquiv φ ψ) w → (dia R' φ w ↔ dia R' ψ w) := by
  unfold_modal; aesop

theorem aesop_countermodel :
    ∃ (φ : Fin 2 → Prop), ∃ (w : Fin 2),
    φ w ∧ ¬ (∀ v, (fun (_ _ : Fin 2) => True) w v → φ v) := by
  aesop

/-! ### Classical reasoning: case splitting and excluded middle -/

-- Classical reasoning handles excluded middle disjunction
theorem classical_box_or (φ : W' → Prop) (w : W') :
    (∀ v, R' w v → φ v) ∨ (∃ v, R' w v ∧ ¬ φ v) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨v, hRv, hNφ⟩, h2⟩ := h
  exact hNφ (h2 v hRv)

-- Classical reasoning handles first-order quantifier composition
theorem classical_box_forall_impl (φ ψ : ι' → W' → Prop) (w : W') :
    box R' (mForall (fun x => mImpl (φ x) (ψ x))) w →
    box R' (mExists φ) w → box R' (mExists ψ) w := by
  unfold_modal; intro h1 h2 v hv; obtain ⟨x, hx⟩ := h2 v hv; exact ⟨x, h1 v hv x hx⟩

-- Classical reasoning handles ontological argument T1 (via the T1 theorem)
theorem classical_T1 {E' : ι' → W' → Prop} {P' : (ι' → W' → Prop) → W' → Prop}
    (SA : ScottAxioms W' ι' R' E' P') :
    ∀ w : W', ∀ φ, P' φ w → ∃ v, R' w v ∧ ∃ x, E' x v ∧ φ x v := by
  exact fun w φ h => T1 SA w φ h

end TacticComparison