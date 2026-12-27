/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

import Existence.Analysis.FrameClassificationExt

/-!
# Translations of primitives, and a symmetry obstruction

The frame classification asks whether *some* interpretation of a system's
primitive satisfies its axioms on a frame. The interpretation may be chosen
freely, and several of the constructions choose an individual with
`Classical.epsilon`. This file asks a finer question: can the primitive of the
target system be *defined* from the primitive of the source system?

A definition commutes with every symmetry of the source model. So if a model of
the source has a symmetry, and no interpretation of the target's primitive that
is fixed by the symmetry satisfies the target's axioms, then no definable
translation exists. This is the obstruction used below.

The file proves three things. Sections 1 to 3 treat the systems that are not
pointed and, among the pointed ones, Plantinga's and Anderson's. Sections 4 to 6
do the same for the other pointed systems: Scott's, Leibniz's extended system,
Maydole's, Spinoza's and Fitting's (`*_pointed`, `*_of_pointed`,
`no_invariant_*`).

1. **Translations from the frame alone.** The systems of tiers 0 and 1, and
   Maydole's reconstruction of Descartes, can be interpreted on every frame of
   their class by a primitive defined from `R` and `E` only, without choice
   (`leibnizCore_of_frame`, `leibniz1676_of_frame`, `hartshorne_of_frame`,
   `anselm_of_frame`, `malcolm_of_frame`, `descartesMaydole_of_frame`). So every
   system of at least their tier interprets them.
2. **Translations through a distinguished individual.** `Pointed R E D` says that
   `D` picks out exactly one individual at each world and that this individual is
   a necessary being. Plantinga's and Anderson's systems each define such a `D`
   (`plantinga_pointed`, `anderson_pointed`), and each is satisfied by a
   primitive defined from any such `D` (`plantinga_of_pointed`,
   `anderson_of_pointed`). So the two systems interpret each other by explicit
   translations.
3. **The obstruction.** On the frame with one world and two existing
   individuals, the swap of the two individuals is a symmetry. Descartes's
   system (with `D3`) and Maydole's reconstruction of Descartes have models on
   it that the swap leaves fixed (`sym_descartes`, `sym_descartesMaydole`). No
   swap-invariant `D` is pointed (`no_invariant_pointed`), so no swap-invariant
   interpretation satisfies Plantinga's system or Anderson's
   (`no_invariant_plantinga`, `no_invariant_anderson`). Hence neither system
   under Descartes's name interprets Plantinga's or Anderson's by a definable
   translation, although Descartes's system with `D3` is in tier 4 and
   Plantinga's and Anderson's are in tier 2.
-/

open Modal FrameClassification Separations

namespace InvariantTranslations

/-! ## 1. Translations from the frame alone -/

/-- A perfection, read from the frame: a property that every existing individual
    has at every accessible world. -/
def framePerf {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) :
    (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ v, R w v → ∀ x, E x v → φ x v

/-- On every frame of tier 0, `framePerf` satisfies Leibniz's core system. -/
theorem leibnizCore_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hpos : ∀ w, ∃ v, R w v ∧ ∃ x, E x v) :
    LeibnizAxioms W ι R E (framePerf R E) where
  R_refl := hrefl
  R_symm := hsymm
  R_trans := htrans
  L1 := fun w φ h h' => by
    obtain ⟨v, hv, x, hx⟩ := hpos w
    exact h' v hv x hx (h v hv x hx)
  L2 := fun w φ ψ h hent v hv y hy => hent v hv y hy (h v hv y hy)
  L3 := fun w v _ x hx φ hφ => hφ v (hrefl v) x hx

/-- On every frame of tier 0, `framePerf` satisfies the premises of Leibniz's
    1676 note. -/
theorem leibniz1676_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hpos : ∀ w, ∃ v, R w v ∧ ∃ x, E x v) :
    Leibniz1676Axioms W ι R E (framePerf R E) :=
  leibnizCore_implies_leibniz1676 (leibnizCore_of_frame hrefl hsymm htrans hpos)

/-- On every frame of tier 1, existence itself satisfies Hartshorne's system. -/
theorem hartshorne_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hex : ∀ w, ∃ x, E x w) :
    HartshorneAxioms W ι R E E where
  R_refl := hrefl
  R_symm := hsymm
  R_trans := htrans
  H1 := fun _ _ v _ => by
    obtain ⟨x, hx⟩ := hex v
    exact ⟨x, hx, hx⟩
  H2 := fun w => by
    obtain ⟨x, hx⟩ := hex w
    exact ⟨w, hrefl w, x, hx, hx⟩

/-- On every frame of tier 1, existence itself satisfies Anselm's system. -/
theorem anselm_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hex : ∀ w, ∃ x, E x w) :
    AnselmAxioms W ι R E E :=
  anselm_iff_hartshorne.mpr (hartshorne_of_frame hrefl hsymm htrans hex)

/-- On every frame of tier 1, existence itself satisfies Malcolm's system. -/
theorem malcolm_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hex : ∀ w, ∃ x, E x w) :
    MalcolmAxioms W ι R E E :=
  anselm_iff_malcolm.mp (anselm_of_frame hrefl hsymm htrans hex)

/-- Supreme perfection, read from the frame: existing at every accessible world. -/
def frameSP {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop) : ι → W → Prop :=
  fun x w => ∀ v, R w v → E x v

/-- Containment in a concept, read from the frame: necessary entailment. -/
def frameC {W ι : Type} (R : W → W → Prop) :
    (ι → W → Prop) → (ι → W → Prop) → W → Prop :=
  fun Y X w => ∀ v, R w v → ∀ z, X z v → Y z v

/-- On every frame of tier 2, `frameSP` and `frameC` satisfy Maydole's
    reconstruction of Descartes's argument. Every necessary being is supremely
    perfect on this reading, so the reconstruction does not single one out. -/
theorem descartesMaydole_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hnb : ∀ w, ∃ x, ∀ v, R w v → E x v) :
    DescartesMaydoleAxioms W ι R E (frameSP R E) (frameC R) where
  R_refl := hrefl
  R_symm := hsymm
  R_trans := htrans
  D1 := fun _ _ _ h => h
  D2 := fun _ v _ z hz _ u hu => hz u hu
  D3 := fun w => by
    obtain ⟨x, hx⟩ := hnb w
    exact ⟨w, hrefl w, x, hx, hx w (hrefl w)⟩
  D4 := fun _ v _ x hx u hu t ht => hx t (htrans v u t hu ht)

/-! ## 2. Translations through a distinguished individual -/

/-- `D` picks out exactly one individual at each world, and that individual is a
    necessary being: it exists and is picked out at every accessible world. -/
structure Pointed {W ι : Type} (R : W → W → Prop) (E : ι → W → Prop)
    (D : ι → W → Prop) : Prop where
  R_refl : ∀ w : W, R w w
  R_symm : ∀ w v : W, R w v → R v w
  R_trans : ∀ w v u : W, R w v → R v u → R w u
  ex : ∀ w : W, ∃ x, D x w
  uniq : ∀ (w : W) (x y : ι), D x w → D y w → x = y
  nec : ∀ (w : W) (x : ι), D x w → ∀ v, R w v → E x v ∧ D x v

/-- Plantinga's system (with uniqueness) defines a distinguished individual: the
    maximally great one. -/
theorem plantinga_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {ME : ι → W → Prop} (PA : PlantingaUniqueAxioms W ι R E ME) :
    Pointed R E (MaxGreat R E ME) where
  R_refl := PA.R_refl
  R_symm := PA.R_symm
  R_trans := PA.R_trans
  ex := fun w => by
    obtain ⟨v, hv, x, -, hMG⟩ := PA.possibility w
    exact ⟨x, fun u hu => hMG u (PA.R_trans v w u (PA.R_symm w v hv) hu)⟩
  uniq := fun w x y hx hy =>
    PA.ME_unique w x y (hx w (PA.R_refl w)).1 (hy w (PA.R_refl w)).1
      (hx w (PA.R_refl w)).2 (hy w (PA.R_refl w)).2
  nec := fun w x hx v hv =>
    ⟨(hx v hv).1, fun u hu => hx u (PA.R_trans w v u hv hu)⟩

/-- Every distinguished individual satisfies Plantinga's system (with uniqueness),
    read as maximal excellence. -/
theorem plantinga_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) : PlantingaUniqueAxioms W ι R E D :=
  { toPlantingaAxioms :=
      { R_refl := h.R_refl
        R_symm := h.R_symm
        R_trans := h.R_trans
        possibility := fun w => by
          obtain ⟨x, hx⟩ := h.ex w
          exact ⟨w, h.R_refl w, x, (h.nec w x hx w (h.R_refl w)).1,
            fun v hv => h.nec w x hx v hv⟩ }
    ME_unique := fun w x y _ _ hx hy => h.uniq w x y hx hy }

/-- Anderson's system defines a distinguished individual: the `G*`-individual. -/
theorem anderson_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (AA : Anderson1990Axioms W ι R E P) :
    Pointed R E (AndersonGStar R P) where
  R_refl := AA.R_refl
  R_symm := AA.R_symm
  R_trans := AA.R_trans
  ex := fun w => by
    obtain ⟨x, -, hx⟩ := anderson1990_T3 AA w
    exact ⟨x, hx⟩
  uniq := fun _ _ _ hx hy => anderson1990_unique AA hx hy
  nec := fun w x hx v hv => by
    obtain ⟨y, hy⟩ := anderson1990_necessary_being AA w
    have hxy : x = y := anderson1990_unique AA hx (hy w (AA.R_refl w)).2
    subst hxy
    exact hy v hv

/-- Positivity, read from a distinguished individual: the properties it has
    necessarily. -/
def pointedPos {W ι : Type} (R : W → W → Prop) (D : ι → W → Prop) :
    (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ x, D x w → ∀ v, R w v → φ x v

/-- Every distinguished individual satisfies Anderson's system, with positivity
    read as `pointedPos`. -/
theorem anderson_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) :
    Anderson1990Axioms W ι R E (pointedPos R D) where
  R_refl := h.R_refl
  R_symm := h.R_symm
  R_trans := h.R_trans
  A1 := fun w φ hP hN => by
    obtain ⟨x, hx⟩ := h.ex w
    exact hN x hx w (h.R_refl w) (hP x hx w (h.R_refl w))
  A2 := fun w φ ψ hP hent x hx v hv => hent v hv x (hP x hx v hv)
  A3 := fun w x hx v hv φ => by
    have hxv : D x v := (h.nec w x hx v hv).2
    constructor
    · intro hP u hu
      exact hP x hxv u hu
    · intro hbox y hy u hu
      have hyx : y = x := h.uniq v y x hy hxv
      subst hyx
      exact hbox u hu
  A4 := fun w φ hP v hv y hy u hu =>
    hP y (h.nec v y hy w (h.R_symm w v hv)).2 u (h.R_trans w v u hv hu)
  A5 := fun w x hx v hv φ hess u hu => by
    have hxv : D x v := (h.nec w x hx v hv).2
    have hφ : ∀ t, R v t → φ x t := (hess φ).mpr (fun _ _ _ hy => hy)
    exact ⟨x, (h.nec v x hxv u hu).1, hφ u hu⟩

/-- Plantinga's system interprets Anderson's by an explicit translation: the
    positive properties are those that the maximally great individual has
    necessarily. -/
theorem plantinga_interprets_anderson {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {ME : ι → W → Prop} (PA : PlantingaUniqueAxioms W ι R E ME) :
    Anderson1990Axioms W ι R E (pointedPos R (MaxGreat R E ME)) :=
  anderson_of_pointed (plantinga_pointed PA)

/-- Anderson's system interprets Plantinga's by an explicit translation: maximal
    excellence is being `G*`. -/
theorem anderson_interprets_plantinga {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {P : (ι → W → Prop) → W → Prop}
    (AA : Anderson1990Axioms W ι R E P) :
    PlantingaUniqueAxioms W ι R E (AndersonGStar R P) :=
  plantinga_of_pointed (anderson_pointed AA)

/-! ## 3. The symmetry obstruction -/

/-- The symmetric frame: one world, two individuals, both existing. -/
def symR : Unit → Unit → Prop := fun _ _ => True

/-- Existence on the symmetric frame. -/
def symE : Bool → Unit → Prop := fun _ _ => True

/-- Perfections in the symmetric model of Descartes's system: the properties that
    both individuals have. -/
def symPerf : (Bool → Unit → Prop) → Unit → Prop :=
  fun φ _ => φ true () ∧ φ false ()

/-- The swap of the two individuals leaves `symPerf` fixed. -/
theorem symPerf_invariant (φ : Bool → Unit → Prop) (w : Unit) :
    symPerf (fun x v => φ (!x) v) w ↔ symPerf φ w := by
  unfold symPerf
  simp only [Bool.not_true, Bool.not_false]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Descartes's system with `D3` has a model on the symmetric frame in which both
    individuals are supremely perfect. -/
theorem sym_descartes : DescartesAxioms Unit Bool symR symE symPerf where
  R_refl := fun _ => trivial
  R_symm := fun _ _ _ => trivial
  R_trans := fun _ _ _ _ _ => trivial
  D1 := fun _ => ⟨fun _ h => h.1, fun _ h => h.2⟩
  D2 := fun _ =>
    ⟨fun _ hess _ _ => ⟨true, trivial, hess.1⟩,
     fun _ hess _ _ => ⟨false, trivial, hess.1⟩⟩
  D3 := fun _ => ⟨(), trivial, true, trivial, fun _ h => h.1⟩

/-- Maydole's reconstruction of Descartes has a model on the symmetric frame in
    which both individuals are supremely perfect. Its primitives are defined from
    the frame, so the swap leaves them fixed. -/
theorem sym_descartesMaydole :
    DescartesMaydoleAxioms Unit Bool symR symE (frameSP symR symE) (frameC symR) :=
  descartesMaydole_of_frame (fun _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ => ⟨true, fun _ _ => trivial⟩)

/-- No predicate that the swap leaves fixed picks out exactly one individual. -/
theorem no_invariant_pointed (D : Bool → Unit → Prop)
    (hinv : ∀ x w, D (!x) w ↔ D x w) : ¬ Pointed symR symE D := by
  intro h
  obtain ⟨x, hx⟩ := h.ex ()
  have hnx : D (!x) () := (hinv x ()).mpr hx
  have hEq : (!x) = x := h.uniq () (!x) x hnx hx
  cases x <;> simp at hEq

/-- **No swap-invariant interpretation satisfies Plantinga's system** (with
    uniqueness) on the symmetric frame. -/
theorem no_invariant_plantinga :
    ¬ ∃ ME : Bool → Unit → Prop, (∀ x w, ME (!x) w ↔ ME x w) ∧
      PlantingaUniqueAxioms Unit Bool symR symE ME := by
  rintro ⟨ME, hinv, PA⟩
  refine no_invariant_pointed (MaxGreat symR symE ME) ?_ (plantinga_pointed PA)
  intro x w
  constructor
  · intro h v hv
    exact ⟨trivial, (hinv x v).mp (h v hv).2⟩
  · intro h v hv
    exact ⟨trivial, (hinv x v).mpr (h v hv).2⟩

/-- **No swap-invariant interpretation satisfies Anderson's system** on the
    symmetric frame. -/
theorem no_invariant_anderson :
    ¬ ∃ P : (Bool → Unit → Prop) → Unit → Prop,
      (∀ φ w, P (fun x v => φ (!x) v) w ↔ P φ w) ∧
      Anderson1990Axioms Unit Bool symR symE P := by
  rintro ⟨P, hinv, AA⟩
  refine no_invariant_pointed (AndersonGStar symR P) ?_ (anderson_pointed AA)
  have key : ∀ x w, AndersonGStar symR P x w → AndersonGStar symR P (!x) w := by
    intro x w h φ
    have h1 := h (fun y v => φ (!y) v)
    exact (hinv φ w).symm.trans h1
  intro x w
  constructor
  · intro h
    have h2 := key (!x) w h
    simpa using h2
  · exact key x w

/-! ## 4. The other pointed systems define a distinguished individual -/

/-- Scott's system defines a distinguished individual: the God-like one. -/
theorem scott_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    Pointed R E (Godlike P) := by
  have huniq : ∀ (w : W) (x y : ι), Godlike P x w → Godlike P y w → x = y :=
    fun w x y hx hy => ((Monotheism SA x y w hx hy (fun z _ => z = x)).mp rfl).symm
  exact
    { R_refl := SA.R_refl
      R_symm := SA.R_symm
      R_trans := SA.R_trans
      ex := fun w => by
        obtain ⟨x, -, hx⟩ := T3 SA w w (SA.R_refl w)
        exact ⟨x, hx⟩
      uniq := huniq
      nec := fun w x hx v hv => by
        have hvw : v = w := scott_collapse SA (fun u => u = w) w rfl v hv
        subst hvw
        obtain ⟨y, hyE, hy⟩ := T3 SA v v (SA.R_refl v)
        have hxy : x = y := huniq v x y hx hy
        subst hxy
        exact ⟨hyE, hx⟩ }

/-- Leibniz's extended system defines the same distinguished individual. -/
theorem leibnizExt_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (LA : LeibnizAxiomsExt W ι R E P) :
    Pointed R E (Godlike P) :=
  scott_pointed (LeibnizExt_iff_Scott.mp LA)

/-- Maydole's argument defines a distinguished individual: the existing supreme
    being. -/
theorem maydole_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (MA : MaydoleMPA W ι R E G Perf) :
    Pointed R E (fun x w => E x w ∧ MaydoleSupreme R E G x w) where
  R_refl := MA.R_refl
  R_symm := MA.R_symm
  R_trans := MA.R_trans
  ex := fun w => mpa_T3 MA w
  uniq := fun _ _ _ hx hy => mpa_unique MA hx.1 hy.1 hx.2 hy.2
  nec := fun _ _ hx _ hv =>
    ⟨mpa_domain MA hv hx.1, mpa_domain MA hv hx.1, mpa_supreme_forward MA hv hx.2⟩

/-- Spinoza's system defines a distinguished individual: the substance. -/
theorem spinoza_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {A : (ι → W → Prop) → W → Prop} (SA : SpinozaAxioms W ι R E A) :
    Pointed R E (SpinozaSubstance E A) where
  R_refl := SA.R_refl
  R_symm := SA.R_symm
  R_trans := SA.R_trans
  ex := fun w => by
    obtain ⟨v, hv, x, hx⟩ := SA.S_possible_substance w
    exact ⟨x, SA.S_prop7 v x hx w (SA.R_symm w v hv)⟩
  uniq := fun w x y hx hy => SA.S_prop5 w x y hx hy
  nec := fun w x hx v hv => ⟨(SA.S_prop7 w x hx v hv).1, SA.S_prop7 w x hx v hv⟩

/-- Fitting's variant defines a distinguished individual: the God-like one. -/
theorem fitting_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → Prop) → W → Prop} (FA : FittingExtAxioms W ι R E P) :
    Pointed R E (FittingExtGodlike P) where
  R_refl := FA.R_refl
  R_symm := FA.R_symm
  R_trans := FA.R_trans
  ex := fun w => by
    obtain ⟨x, -, hx⟩ := fittingExt_T3 FA w
    exact ⟨x, hx⟩
  uniq := fun _ _ _ hx hy => fittingExt_unique FA hy hx
  nec := fun w x hx v hv => by
    obtain ⟨y, hy⟩ := fittingExt_necessary_being FA w
    have hxy : x = y := fittingExt_unique FA (hy w (FA.R_refl w)).2 hx
    subst hxy
    exact hy v hv

/-! ## 5. The other pointed systems are satisfied from a distinguished individual -/

/-- Attributes, read from a distinguished individual: the properties that hold
    of exactly that individual. -/
def pointedAttr {W ι : Type} (D : ι → W → Prop) : (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ y, φ y w ↔ D y w

/-- With `pointedAttr`, the substances are the distinguished individuals. -/
theorem pointedAttr_substance {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) (x : ι) (w : W) :
    SpinozaSubstance E (pointedAttr D) x w ↔ D x w := by
  constructor
  · intro hs
    exact And.right hs D (fun _ => Iff.rfl)
  · intro hD
    exact And.intro (h.nec w x hD w (h.R_refl w)).1 (fun φ hφ => (hφ x).mpr hD)

/-- Every distinguished individual satisfies Spinoza's system. -/
theorem spinoza_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) :
    SpinozaAxioms W ι R E (pointedAttr D) where
  R_refl := h.R_refl
  R_symm := h.R_symm
  R_trans := h.R_trans
  S_attr_nonempty := fun _ => ⟨D, fun _ => Iff.rfl⟩
  S_prop5 := fun w x y hx hy =>
    h.uniq w x y ((pointedAttr_substance h x w).mp hx) ((pointedAttr_substance h y w).mp hy)
  S_prop7 := fun w x hx v hv =>
    (pointedAttr_substance h x v).mpr
      (h.nec w x ((pointedAttr_substance h x w).mp hx) v hv).2
  S_possible_substance := fun w => by
    obtain ⟨x, hx⟩ := h.ex w
    exact ⟨w, h.R_refl w, x, (pointedAttr_substance h x w).mpr hx⟩

/-- Positive sets, read from a distinguished individual: the sets that contain
    it. -/
def pointedSets {W ι : Type} (D : ι → W → Prop) : (ι → Prop) → W → Prop :=
  fun Y w => ∀ x, D x w → Y x

/-- Every distinguished individual satisfies Fitting's variant. -/
theorem fitting_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) :
    FittingExtAxioms W ι R E (pointedSets D) where
  R_refl := h.R_refl
  R_symm := h.R_symm
  R_trans := h.R_trans
  A1 := fun w Y => by
    obtain ⟨d, hd⟩ := h.ex w
    constructor
    · intro hn x hx hY
      apply hn
      intro z hz
      have hzx : z = x := h.uniq w z x hz hx
      subst hzx
      exact hY
    · intro hN hP
      exact hN d hd (hP d hd)
  A2 := fun w X Y hP hent x hx =>
    hent w (h.R_refl w) x (h.nec w x hx w (h.R_refl w)).1 (hP x hx)
  A3 := fun w Z hZ X hX x hx => (hX x).mpr (fun Y hY => hZ Y hY x hx)
  A4 := fun w Y hP v hv x hx => hP x (h.nec v x hx w (h.R_symm w v hv)).2
  A5 := fun w x hx Y hess v hv => ⟨x, (h.nec w x hx v hv).1, hess.1⟩

/-- "Greater than", read from a distinguished individual: it is greater than
    everything else. -/
def pointedGr {W ι : Type} (D : ι → W → Prop) : ι → ι → W → Prop :=
  fun a b u => D a u ∧ ¬ D b u

/-- On a frame with a constant domain, every distinguished individual satisfies
    Maydole's argument. -/
theorem maydole_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D)
    (hconst : ∀ w v x, R w v → E x w → E x v) :
    MaydoleMPA W ι R E (pointedGr D) (pointedPos R D) where
  R_refl := h.R_refl
  R_symm := h.R_symm
  R_trans := h.R_trans
  barcan := fun w _ ⟨v, hv, x, hx, hφ⟩ =>
    ⟨x, hconst v w x (h.R_symm w v hv) hx, v, hv, hφ⟩
  M1 := fun w φ hP hN => by
    obtain ⟨x, hx⟩ := h.ex w
    exact hN x hx w (h.R_refl w) (hP x hx w (h.R_refl w))
  M2 := fun w φ ψ hP hent x hx v hv =>
    hent v hv x (h.nec w x hx v hv).1 (hP x hx v hv)
  M3 := fun w x hx v hv => by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, y, _, _, hnD⟩
      exact hnD (h.nec w x hx u (h.R_trans w v u hv hu)).2
    · rintro ⟨u, hu, y, _, hne, hnG⟩
      have hxu : D x u := (h.nec w x hx u (h.R_trans w v u hv hu)).2
      exact hnG ⟨hxu, fun hy => hne (h.uniq u y x hy hxu)⟩
  Gr_irrefl := fun _ _ hG => hG.2 hG.1
  Gr_trans := fun _ _ _ _ h1 h2 => absurd h2.1 h1.2

/-- Positivity for Scott's system, read from a distinguished individual: the
    properties it has. -/
def pointedScott {W ι : Type} (D : ι → W → Prop) : (ι → W → Prop) → W → Prop :=
  fun φ w => ∀ x, D x w → φ x w

/-- On a frame whose accessibility is the identity, every distinguished
    individual satisfies Scott's system. -/
theorem scott_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) (hdisc : ∀ w v, R w v → v = w) :
    ScottAxioms W ι R E (pointedScott D) where
  R_refl := h.R_refl
  R_symm := h.R_symm
  R_trans := h.R_trans
  A1 := fun w φ => by
    obtain ⟨d, hd⟩ := h.ex w
    constructor
    · intro hn x hx hφ
      apply hn
      intro z hz
      have hzx : z = x := h.uniq w z x hz hx
      subst hzx
      exact hφ
    · intro hN hP
      exact hN d hd (hP d hd)
  A2 := fun w φ ψ hP hent x hx =>
    hent w (h.R_refl w) x (h.nec w x hx w (h.R_refl w)).1 (hP x hx)
  A3 := fun w x hx φ hφ => hφ x hx
  A4 := fun w φ hP v hv => by
    have hvw : v = w := hdisc w v hv
    subst hvw
    exact hP
  A5 := fun w x hx φ hess v hv => by
    have hvw : v = w := hdisc w v hv
    subst hvw
    exact ⟨x, (h.nec v x hx v (h.R_refl v)).1, hess.1⟩

/-- On a frame whose accessibility is the identity, every distinguished
    individual satisfies Leibniz's extended system. -/
theorem leibnizExt_of_pointed {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {D : ι → W → Prop} (h : Pointed R E D) (hdisc : ∀ w v, R w v → v = w) :
    LeibnizAxiomsExt W ι R E (pointedScott D) :=
  LeibnizExt_iff_Scott.mpr (scott_of_pointed h hdisc)

/-- Scott's system interprets Maydole's argument by an explicit translation: the
    God-like individual is greater than everything else, and the perfections are
    the properties it has necessarily. -/
theorem scott_interprets_maydole {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    {P : (ι → W → Prop) → W → Prop} (SA : ScottAxioms W ι R E P) :
    MaydoleMPA W ι R E (pointedGr (Godlike P)) (pointedPos R (Godlike P)) :=
  maydole_of_pointed (scott_pointed SA) (fun w v x hv hx => by
    have hvw : v = w := scott_collapse SA (fun u => u = w) w rfl v hv
    subst hvw
    exact hx)

/-- Maydole's argument interprets Plantinga's system by an explicit translation:
    maximal excellence is being the existing supreme being. -/
theorem maydole_interprets_plantinga {W ι : Type} {R : W → W → Prop}
    {E : ι → W → Prop} {G : ι → ι → W → Prop} {Perf : (ι → W → Prop) → W → Prop}
    (MA : MaydoleMPA W ι R E G Perf) :
    PlantingaUniqueAxioms W ι R E (fun x w => E x w ∧ MaydoleSupreme R E G x w) :=
  plantinga_of_pointed (maydole_pointed MA)

/-! ## 6. The obstruction for the other pointed systems -/

/-- If the swap leaves a positivity predicate fixed, it leaves fixed the property
    of having all positive properties. -/
theorem godlike_invariant (P : (Bool → Unit → Prop) → Unit → Prop)
    (hinv : ∀ φ w, P (fun x v => φ (!x) v) w ↔ P φ w) (x : Bool) (w : Unit) :
    Godlike P (!x) w ↔ Godlike P x w := by
  have key : ∀ y, Godlike P y w → Godlike P (!y) w := by
    intro y h φ hφ
    exact h (fun z v => φ (!z) v) ((hinv φ w).mpr hφ)
  constructor
  · intro h
    have h2 := key (!x) h
    simpa using h2
  · exact key x

/-- **No swap-invariant interpretation satisfies Scott's system** on the symmetric
    frame. -/
theorem no_invariant_scott :
    ¬ ∃ P : (Bool → Unit → Prop) → Unit → Prop,
      (∀ φ w, P (fun x v => φ (!x) v) w ↔ P φ w) ∧
      ScottAxioms Unit Bool symR symE P := by
  rintro ⟨P, hinv, SA⟩
  exact no_invariant_pointed (Godlike P) (godlike_invariant P hinv) (scott_pointed SA)

/-- **No swap-invariant interpretation satisfies Leibniz's extended system** on
    the symmetric frame. -/
theorem no_invariant_leibnizExt :
    ¬ ∃ P : (Bool → Unit → Prop) → Unit → Prop,
      (∀ φ w, P (fun x v => φ (!x) v) w ↔ P φ w) ∧
      LeibnizAxiomsExt Unit Bool symR symE P := by
  rintro ⟨P, hinv, LA⟩
  exact no_invariant_scott ⟨P, hinv, LeibnizExt_iff_Scott.mp LA⟩

/-- **No swap-invariant interpretation satisfies Spinoza's system** on the
    symmetric frame. -/
theorem no_invariant_spinoza :
    ¬ ∃ A : (Bool → Unit → Prop) → Unit → Prop,
      (∀ φ w, A (fun x v => φ (!x) v) w ↔ A φ w) ∧
      SpinozaAxioms Unit Bool symR symE A := by
  rintro ⟨A, hinv, SA⟩
  refine no_invariant_pointed (SpinozaSubstance symE A) ?_ (spinoza_pointed SA)
  have key : ∀ y w, SpinozaSubstance symE A y w → SpinozaSubstance symE A (!y) w := by
    intro y w h
    exact And.intro trivial
      (fun φ hφ => And.right h (fun z v => φ (!z) v) ((hinv φ w).mpr hφ))
  intro x w
  constructor
  · intro h
    have h2 := key (!x) w h
    simpa using h2
  · exact key x w

/-- **No swap-invariant interpretation satisfies Fitting's variant** on the
    symmetric frame. -/
theorem no_invariant_fitting :
    ¬ ∃ P : (Bool → Prop) → Unit → Prop,
      (∀ Y w, P (fun x => Y (!x)) w ↔ P Y w) ∧
      FittingExtAxioms Unit Bool symR symE P := by
  rintro ⟨P, hinv, FA⟩
  refine no_invariant_pointed (FittingExtGodlike P) ?_ (fitting_pointed FA)
  have key : ∀ y w, FittingExtGodlike P y w → FittingExtGodlike P (!y) w := by
    intro y w h Y hY
    exact h (fun z => Y (!z)) ((hinv Y w).mpr hY)
  intro x w
  constructor
  · intro h
    have h2 := key (!x) w h
    simpa using h2
  · exact key x w

/-- **No swap-invariant interpretation satisfies Maydole's argument** on the
    symmetric frame. Only the invariance of "greater than" is needed. -/
theorem no_invariant_maydole :
    ¬ ∃ (G : Bool → Bool → Unit → Prop) (Perf : (Bool → Unit → Prop) → Unit → Prop),
      (∀ x y w, G (!x) (!y) w ↔ G x y w) ∧
      MaydoleMPA Unit Bool symR symE G Perf := by
  rintro ⟨G, Perf, hinv, MA⟩
  refine no_invariant_pointed
    (fun x w => symE x w ∧ MaydoleSupreme symR symE G x w) ?_ (maydole_pointed MA)
  have key : ∀ y w, MaydoleSupreme symR symE G y w →
      MaydoleSupreme symR symE G (!y) w := by
    intro y w h
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, z, _, hG⟩
      have h1 := hinv (!z) y v
      simp only [Bool.not_not] at h1
      exact h.1 ⟨v, hv, !z, trivial, h1.mp hG⟩
    · rintro ⟨v, hv, z, _, hne, hnG⟩
      have h1 := hinv y (!z) v
      simp only [Bool.not_not] at h1
      refine h.2 ⟨v, hv, !z, trivial, ?_, fun hG => hnG (h1.mpr hG)⟩
      intro e
      apply hne
      rw [← e, Bool.not_not]
  intro x w
  constructor
  · rintro ⟨_, h⟩
    have h2 := key (!x) w h
    exact ⟨trivial, by simpa using h2⟩
  · rintro ⟨_, h⟩
    exact ⟨trivial, key x w h⟩

/-! ## 7. Plantinga's system without the uniqueness constraint -/

/-- Without the uniqueness constraint, Plantinga's system is satisfied on every
    frame of tier 2 by a primitive defined from the frame alone: maximal
    excellence is read as existing at every accessible world. So the system is
    pointed only because of the added constraint. -/
theorem plantinga_of_frame {W ι : Type} {R : W → W → Prop} {E : ι → W → Prop}
    (hrefl : ∀ w, R w w) (hsymm : ∀ w v, R w v → R v w)
    (htrans : ∀ w v u, R w v → R v u → R w u)
    (hnb : ∀ w, ∃ x, ∀ v, R w v → E x v) :
    PlantingaAxioms W ι R E (frameSP R E) where
  R_refl := hrefl
  R_symm := hsymm
  R_trans := htrans
  possibility := fun w => by
    obtain ⟨x, hx⟩ := hnb w
    exact ⟨w, hrefl w, x, hx w (hrefl w),
      fun v hv => ⟨hx v hv, fun u hu => hx u (htrans w v u hv hu)⟩⟩

/-- On the symmetric frame, Plantinga's system without uniqueness has a model
    whose primitive is defined from the frame, so the swap leaves it fixed. The
    obstruction of section 3 therefore needs the uniqueness constraint. -/
theorem sym_plantinga :
    PlantingaAxioms Unit Bool symR symE (frameSP symR symE) :=
  plantinga_of_frame (fun _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ => ⟨true, fun _ _ => trivial⟩)

end InvariantTranslations
