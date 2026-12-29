import Existence.Analysis.ConstructiveAnalysis

/-!
# How Much Classical Logic Scott's Argument Needs

`ConstructiveAnalysis.lean` shows that T1 in Scott's system has a constructive proof if
its conclusion is doubly negated. This file proves the same for T2, T3 and modal collapse.
It also shows that T1, T2, T3 and modal collapse themselves are each equivalent to
excluded middle: excluded middle gives them in every model of Scott's axioms, and if one
of them holds in every model, then excluded middle holds.

For the second direction, let `p` be a proposition such that `¬¬p`. There are models of
Scott's axioms in which T1, T2, T3 or modal collapse gives `p`. Taking `q ∨ ¬q` for `p`
gives excluded middle, because `¬¬(q ∨ ¬q)` has a constructive proof.

No proof in this file uses `Classical.choice`.
-/

open Modal

namespace ClassicalStrength

/-! ## Section 1: What Can Be Proved Constructively -/

section DoubleNegations

variable {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
  {P : (ι → W → Prop) → W → Prop}

/-- A God-like individual at an accessible world cannot lack a property that a God-like
    individual has. -/
theorem T2_double_negation (SA : ScottAxioms W ι R E P) {w v : W} {x y : ι}
    {ψ : ι → W → Prop} (hx : Godlike P x w) (hψ : ψ x w) (hwv : R w v)
    (hy : Godlike P y v) : ¬¬ ψ y v := fun hn =>
  have hneg : ¬ P (fun z u => ¬ ψ z u) w := fun hP => hx _ hP hψ
  hneg ((SA.A1 w ψ).mp fun hP => hn (hy _ (SA.A4 w ψ hP v hwv)))

/-- The property of having every property that `x` has at `u` is an essence of `x` at
    `u`. -/
theorem essence_all_properties (x : ι) (u : W) :
    Essence R E (fun y t => ∀ ψ : ι → W → Prop, ψ x u → ψ y t) x u :=
  ⟨fun _ h => h, fun ψ hψ _ _ _ _ hy => hy ψ hψ⟩

/-- It is impossible that there is no God-like being, at any world. -/
theorem T3_double_negation (SA : ScottAxioms W ι R E P) (v : W) :
    ¬¬ ∃ x, E x v ∧ Godlike P x v := fun hn =>
  constructive_T1_double_negation SA v _ (SA.A3 v) fun ⟨u, hvu, x, _, hx⟩ =>
    let ⟨y, hE, hy⟩ := hx _ (SA.A5 u) (fun z t => ∀ ψ : ι → W → Prop, ψ x u → ψ z t)
      (essence_all_properties x u) v (SA.R_symm v u hvu)
    hn ⟨y, hE, hy _ hx⟩

/-- A true proposition cannot be false at an accessible world. -/
theorem collapse_double_negation (SA : ScottAxioms W ι R E P) (p : W → Prop) {w v : W}
    (hwv : R w v) (hp : p w) : ¬¬ p v := fun hn =>
  T3_double_negation SA w fun ⟨x, _, hx⟩ =>
    let ⟨_, _, hy⟩ := hx _ (SA.A5 w) (fun z t => ∀ ψ : ι → W → Prop, ψ x w → ψ z t)
      (essence_all_properties x w) v hwv
    hn (hy (fun _ s => p s) hp)

end DoubleNegations

/-! ## Section 2: The Models -/

/-- One world and one individual, which exists iff `p`; a property is positive iff `p`
    implies that the individual has it. -/
theorem model_exists {p : Prop} (h : ¬¬ p) :
    ScottAxioms Unit Unit (fun _ _ => True) (fun _ _ => p) (fun φ _ => p → φ () ()) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => ⟨fun hn _ hx => hn fun _ => hx, fun hN hP => h fun hp => hN hp (hP hp)⟩
  A2 := fun _ _ _ hφ hent hp => hent () trivial () hp (hφ hp)
  A3 := fun _ hp _ hφ => hφ hp
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ hp _ hess _ _ => ⟨(), hp, hess.1⟩

/-- The propositions that are equal to `True` or to `p`. -/
def TrueOr (p : Prop) : Type := {q : Prop // q = True ∨ q = p}

/-- The element `True`. -/
def TrueOr.top (p : Prop) : TrueOr p := ⟨True, Or.inl rfl⟩
/-- The element `p`. -/
def TrueOr.self (p : Prop) : TrueOr p := ⟨p, Or.inr rfl⟩

/-- If `p` holds, there is only one such proposition. -/
theorem TrueOr.eq_of {p : Prop} (h : p) (a b : TrueOr p) : a = b := by
  have key : ∀ c : TrueOr p, c.1 = True := fun c => c.2.elim id fun hc => hc.trans (eq_true h)
  exact Subtype.ext ((key a).trans (key b).symm)

/-- If the two elements are equal, `p` holds. -/
theorem TrueOr.of_eq {p : Prop} (h : TrueOr.self p = TrueOr.top p) : p :=
  of_eq_true (congrArg Subtype.val h)

/-- One world; the individuals are `True` and `p`; a property is positive iff every
    individual has it. -/
theorem model_individuals {p : Prop} (h : ¬¬ p) :
    ScottAxioms Unit (TrueOr p) (fun _ _ => True) (fun _ _ => True)
      (fun φ _ => ∀ x, φ x ()) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => ⟨fun hn x hx => h fun hp => hn fun y => TrueOr.eq_of hp x y ▸ hx,
    fun hN hP => hN (.top p) (hP (.top p))⟩
  A2 := fun _ _ _ hφ hent x => hent () trivial x trivial (hφ x)
  A3 := fun _ x _ hφ => hφ x
  A4 := fun _ _ hφ _ _ => hφ
  A5 := fun _ x _ hess _ _ => ⟨x, trivial, hess.1⟩

/-- The worlds are `True` and `p`; one individual exists at every world; a property is
    positive iff `p` implies that the individual has it. -/
theorem model_worlds {p : Prop} (h : ¬¬ p) :
    ScottAxioms (TrueOr p) Unit (fun _ _ => True) (fun _ _ => True)
      (fun φ w => p → φ () w) where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  A1 := fun _ _ => ⟨fun hn _ hx => hn fun _ => hx, fun hN hP => h fun hp => hN hp (hP hp)⟩
  A2 := fun w _ _ hφ hent hp => hent w trivial () trivial (hφ hp)
  A3 := fun _ hp _ hφ => hφ hp
  A4 := fun w _ hφ v _ hp => TrueOr.eq_of hp w v ▸ hφ hp
  A5 := fun w hp _ hess v _ => ⟨(), trivial, TrueOr.eq_of hp w v ▸ hess.1⟩

/-! ## Section 3: Each Statement Is Equivalent to Excluded Middle -/

/-- T1 in every model of Scott's axioms. -/
def T1Holds : Prop := ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
  (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
    ∀ w φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v
/-- T2 in every model of Scott's axioms. -/
def T2Holds : Prop := ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
  (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
    ∀ w x, Godlike P x w → Essence R E (Godlike P) x w
/-- T3 in every model of Scott's axioms. -/
def T3Holds : Prop := ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
  (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
    ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v
/-- The possible existence of a God-like being in every model of Scott's axioms. -/
def PossibleExistenceHolds : Prop := ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
  (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
    ∀ w, ∃ v, R w v ∧ ∃ x, E x v ∧ Godlike P x v
/-- Modal collapse in every model of Scott's axioms. -/
def CollapseHolds : Prop := ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
  (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P →
    ∀ (p : W → Prop) w v, R w v → p w → p v

/-- Excluded middle allows us to drop a double negation. -/
theorem drop_nn (h : ExcludedMiddle) {p : Prop} (hp : ¬¬ p) : p :=
  (h p).elim id fun hn => absurd hn hp

/-- The double negation of an instance of excluded middle has a constructive proof. -/
theorem nn_em (q : Prop) : ¬¬ (q ∨ ¬ q) := fun h => h (Or.inr fun hq => h (Or.inl hq))

theorem T1_iff_em : T1Holds ↔ ExcludedMiddle :=
  ⟨fun H q => (H _ _ _ _ _ (model_exists (nn_em q)) () (fun _ _ => True)
      (fun _ => trivial)).elim fun _ h => h.2.elim fun _ h => h.1,
   fun h _ _ _ _ _ SA w φ hP => drop_nn h (constructive_T1_double_negation SA w φ hP)⟩

theorem T2_iff_em : T2Holds ↔ ExcludedMiddle :=
  ⟨fun H q => TrueOr.of_eq ((H _ _ _ _ _ (model_individuals (nn_em q)) () (.top _)
      (fun _ hφ => hφ _)).2 (fun y _ => y = .top _) rfl () trivial (.self _) trivial
      (fun _ hφ => hφ _)),
   fun h _ _ _ _ _ SA _ _ hx => ⟨hx, fun _ hψ _ hwv _ _ hy =>
      drop_nn h (T2_double_negation SA hx hψ hwv hy)⟩⟩

theorem T3_iff_em : T3Holds ↔ ExcludedMiddle :=
  ⟨fun H q => (H _ _ _ _ _ (model_exists (nn_em q)) () () trivial).elim fun _ h => h.1,
   fun h _ _ _ _ _ SA _ v _ => drop_nn h (T3_double_negation SA v)⟩

theorem possible_existence_iff_em : PossibleExistenceHolds ↔ ExcludedMiddle :=
  ⟨fun H q => (H _ _ _ _ _ (model_exists (nn_em q)) ()).elim fun _ h => h.2.elim fun _ h => h.1,
   fun h _ _ _ _ _ SA w => T1_iff_em.mpr h _ _ _ _ _ SA w _ (SA.A3 w)⟩

theorem collapse_iff_em : CollapseHolds ↔ ExcludedMiddle :=
  ⟨fun H q => TrueOr.of_eq (H _ _ _ _ _ (model_worlds (nn_em q)) (fun w => w = .top _)
      (.top _) (.self _) trivial rfl),
   fun h _ _ _ _ _ SA p _ _ hwv hp => drop_nn h (collapse_double_negation SA p hwv hp)⟩

/-! ## Section 4: The Disjunctive Form of A1

We now take excluded middle itself for `p`. If excluded middle is not false and weak
excluded middle holds, the first and the third model satisfy the disjunctive form. -/

/-- If `P φ w` says that excluded middle implies that a given individual has `φ`, the
    disjunctive form of A1 follows from weak excluded middle and `¬¬ExcludedMiddle`. -/
theorem A1Disjunctive_of_implied (hW : WeakExcludedMiddle) (h : ¬¬ ExcludedMiddle)
    {W ι : Type} (a : ι) :
    A1Disjunctive (fun (φ : ι → W → Prop) w => ExcludedMiddle → φ a w) := fun w φ =>
  ⟨(hW (φ a w)).elim (fun hn => Or.inr fun _ => hn) (fun hnn => Or.inl fun em => drop_nn em hnn),
   fun hb => h fun em => hb.2 em (hb.1 em)⟩

theorem T1_disjunctive (H : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ w φ, P φ w → ∃ v, R w v ∧ ∃ x, E x v ∧ φ x v)
    (hW : WeakExcludedMiddle) (h : ¬¬ ExcludedMiddle) : ExcludedMiddle :=
  let ⟨_, _, _, em, _⟩ := H _ _ _ _ _ (model_exists h) (A1Disjunctive_of_implied hW h ()) ()
    (fun _ _ => True) (fun _ => trivial)
  em

theorem T3_disjunctive (H : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ w v, R w v → ∃ x, E x v ∧ Godlike P x v)
    (hW : WeakExcludedMiddle) (h : ¬¬ ExcludedMiddle) : ExcludedMiddle :=
  let ⟨_, em, _⟩ := H _ _ _ _ _ (model_exists h) (A1Disjunctive_of_implied hW h ()) () () trivial
  em

theorem collapse_disjunctive (H : ∀ (W ι : Type) (R : W → W → Prop) (E : ι → W → Prop)
      (P : (ι → W → Prop) → W → Prop), ScottAxioms W ι R E P → A1Disjunctive P →
      ∀ (p : W → Prop) w v, R w v → p w → p v)
    (hW : WeakExcludedMiddle) (h : ¬¬ ExcludedMiddle) : ExcludedMiddle :=
  TrueOr.of_eq (H _ _ _ _ _ (model_worlds h) (A1Disjunctive_of_implied hW h ())
    (fun w => w = .top _) (.top _) (.self _) trivial rfl)

end ClassicalStrength

#print axioms ClassicalStrength.T2_double_negation
#print axioms ClassicalStrength.T3_double_negation
#print axioms ClassicalStrength.collapse_double_negation
#print axioms ClassicalStrength.T1_iff_em
#print axioms ClassicalStrength.T2_iff_em
#print axioms ClassicalStrength.T3_iff_em
#print axioms ClassicalStrength.possible_existence_iff_em
#print axioms ClassicalStrength.collapse_iff_em
#print axioms ClassicalStrength.T1_disjunctive
#print axioms ClassicalStrength.T3_disjunctive
#print axioms ClassicalStrength.collapse_disjunctive
-- Expected: at most propext, no Classical.choice
