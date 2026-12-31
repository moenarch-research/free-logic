/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FreeLogic.Semantics
public import Mathlib.ModelTheory.LanguageMap

/-!
# Free logic and classical logic

* `holds_univ_iff_realize`: if everything in the outer domain exists, both variants of free logic
  agree with Mathlib's classical semantics.
* `realize_relativize`: in general, truth in free logic is classical truth in the outer domain of
  the formula whose quantifiers are restricted to a new predicate for existence.
* `holds_negative_iff_positive`: negative free logic can be expressed in positive free logic by
  adding existence to the atomic formulas.
-/

@[expose] public section

namespace FreeLogic

open FirstOrder Language Formula

universe u v w

variable {L : Language.{u, v}} {M : Type w} {n : ℕ} {S : Variant} {E : Set M} {v : Fin n → M}

/-! ### Everything exists -/

/-- The classical formula with the same connectives, where `E!t` becomes `t = t`. -/
def Formula.toClassical : {n : ℕ} → Formula L n → L.BoundedFormula Empty n
  | _, falsum => ⊥
  | _, equal s t => .equal (s.relabel Sum.inr) (t.relabel Sum.inr)
  | _, rel R ts => .rel R fun i => (ts i).relabel Sum.inr
  | _, denotes t => .equal (t.relabel Sum.inr) (t.relabel Sum.inr)
  | _, imp φ ψ => φ.toClassical.imp ψ.toClassical
  | _, all φ => φ.toClassical.all

/-- The free formula with the same connectives as a classical one without free variables besides
those of the context. -/
def ofClassical : {n : ℕ} → L.BoundedFormula Empty n → Formula L n
  | _, .falsum => falsum
  | _, .equal s t => equal (s.relabel (Sum.elim Empty.elim id)) (t.relabel (Sum.elim Empty.elim id))
  | _, .rel R ts => rel R fun i => (ts i).relabel (Sum.elim Empty.elim id)
  | _, .imp φ ψ => (ofClassical φ).imp (ofClassical ψ)
  | _, .all φ => (ofClassical φ).all

/-- **Reduction to classical logic.** If everything exists, then truth in either variant of free
logic is classical truth in Mathlib's sense. -/
theorem holds_univ_iff_realize [L.Structure M] (φ : Formula L n) (v : Fin n → M) :
    φ.Holds S Set.univ v ↔ φ.toClassical.Realize (default : Empty → M) v := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    simp [Holds, toClassical, BoundedFormula.Realize, Variant.Admits]
  | rel R ts =>
    simp [Holds, toClassical, BoundedFormula.Realize, Variant.Admits]
  | denotes t => simp [toClassical, BoundedFormula.Realize]
  | imp φ ψ ihφ ihψ =>
    simp only [holds_imp, toClassical, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih => simp only [holds_all, toClassical, BoundedFormula.realize_all, ih, Set.mem_univ,
      forall_const]

/-- If everything exists, a classical formula keeps its truth value when it is read as a formula of
free logic. -/
theorem holds_univ_ofClassical_iff [L.Structure M] (φ : L.BoundedFormula Empty n)
    (v : Fin n → M) :
    (ofClassical φ).Holds S Set.univ v ↔ φ.Realize (default : Empty → M) v := by
  have he {k : ℕ} (v : Fin k → M) :
      v ∘ Sum.elim Empty.elim id = (Sum.elim default v : Empty ⊕ Fin k → M) := by
    funext i; rcases i with i | i
    · exact i.elim
    · rfl
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t => simp [Holds, ofClassical, BoundedFormula.Realize, Variant.Admits, he]
  | rel R ts => simp [Holds, ofClassical, BoundedFormula.Realize, Variant.Admits, he]
  | imp φ ψ ihφ ihψ =>
    simp only [holds_imp, ofClassical, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih => simp only [holds_all, ofClassical, BoundedFormula.realize_all, ih, Set.mem_univ,
      forall_const]

/-! ### Restricted quantifiers -/

/-- The relation symbol of the signature with one predicate, for existence. -/
inductive ExistenceSymbol : ℕ → Type
  /-- the predicate "exists" -/
  | exists' : ExistenceSymbol 1

/-- The signature with one unary predicate, for existence. -/
def existence : Language := ⟨fun _ => Empty, ExistenceSymbol⟩

/-- The predicate for existence is interpreted by the inner domain. -/
@[implicit_reducible]
def existenceStructure (E : Set M) : existence.Structure M where
  funMap f := f.elim
  RelMap | .exists', xs => xs 0 ∈ E

/-- A term of `L` in the extended signature. -/
def liftTerm (t : L.Term (Fin n)) : (L.sum existence).Term (Empty ⊕ Fin n) :=
  LHom.sumInl.onTerm (t.relabel Sum.inr)

/-- The atomic formula that the value of a term exists, in the extended signature. -/
def existsFormula (t : L.Term (Fin n)) : (L.sum existence).BoundedFormula Empty n :=
  .rel (n := n) (R := (Sum.inr ExistenceSymbol.exists' : (L.sum existence).Relations 1))
    fun _ => liftTerm t

/-- Translation into classical logic: the quantifiers are restricted to what exists. In the negative
variant the terms of atomic formulas are required to exist. -/
noncomputable def Formula.relativize (S : Variant) :
    {n : ℕ} → Formula L n → (L.sum existence).BoundedFormula Empty n
  | _, falsum => ⊥
  | _, equal s t => match S with
    | .positive => .equal (liftTerm s) (liftTerm t)
    | .negative => .equal (liftTerm s) (liftTerm t) ⊓ (existsFormula s ⊓ existsFormula t)
  | _, rel R ts => match S with
    | .positive => .rel (R := (Sum.inl R : (L.sum existence).Relations _)) fun i => liftTerm (ts i)
    | .negative => .rel (R := (Sum.inl R : (L.sum existence).Relations _))
        (fun i => liftTerm (ts i)) ⊓ BoundedFormula.iInf fun i => existsFormula (ts i)
  | _, denotes t => existsFormula t
  | _, imp φ ψ => (φ.relativize S).imp (ψ.relativize S)
  | _, all φ => ((existsFormula (.var (Fin.last _))).imp (φ.relativize S)).all

section Relativize

variable [L.Structure M]

/-- A term keeps its value in the extended signature. -/
theorem realize_liftTerm (t : L.Term (Fin n)) (E : Set M) (v : Fin n → M) :
    letI := existenceStructure E
    (liftTerm t).realize (Sum.elim (default : Empty → M) v) = t.realize v := by
  let := existenceStructure E
  rw [liftTerm, LHom.realize_onTerm, Term.realize_relabel]
  rfl

/-- The added atomic formula is true iff the value of the term is in the inner domain. -/
theorem realize_existsFormula (t : L.Term (Fin n)) (E : Set M) (v : Fin n → M) :
    letI := existenceStructure E
    (existsFormula t).Realize (default : Empty → M) v ↔ t.realize v ∈ E := by
  let := existenceStructure E
  rw [← realize_liftTerm t E v]
  exact Iff.rfl

/-- **Free logic as classical logic with restricted quantifiers.** A formula is true in the model
with inner domain `E` iff its translation is classically true in the outer domain, where the new
predicate is interpreted by `E`. -/
theorem realize_relativize (φ : Formula L n) (E : Set M) (v : Fin n → M) :
    letI := existenceStructure E
    (φ.relativize S).Realize (default : Empty → M) v ↔ φ.Holds S E v := by
  let := existenceStructure E
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    cases S <;> simp [relativize, Holds, BoundedFormula.Realize, realize_liftTerm,
      realize_existsFormula]
  | rel R ts =>
    cases S <;> simp [relativize, Holds, BoundedFormula.Realize, realize_liftTerm,
      realize_existsFormula]
  | denotes t => exact realize_existsFormula t E v
  | imp φ ψ ihφ ihψ => simp only [holds_imp, relativize, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
    simp only [holds_all, relativize, BoundedFormula.realize_all, BoundedFormula.realize_imp, ih,
      realize_existsFormula, Term.realize_var, Fin.snoc_last]

end Relativize

/-! ### Negative in positive free logic -/

/-- The conjunction of finitely many formulas. -/
def conjList (l : List (Formula L n)) : Formula L n :=
  l.foldr Formula.and falsum.not

/-- A conjunction is true iff all its members are; the empty conjunction is true. -/
theorem holds_conjList [L.Structure M] {l : List (Formula L n)} :
    (conjList l).Holds S E v ↔ ∀ φ ∈ l, φ.Holds S E v := by
  induction l with
  | nil => simp [conjList]
  | cons φ l ih => simpa [conjList] using fun _ => ih

/-- The translation of negative into positive free logic: an atomic formula is supplemented by the
existence of its terms. -/
def Formula.toPositive : {n : ℕ} → Formula L n → Formula L n
  | _, falsum => falsum
  | _, equal s t => (equal s t).and (denotes s)
  | _, rel R ts => (rel R ts).and (conjList (List.ofFn fun i => denotes (ts i)))
  | _, denotes t => denotes t
  | _, imp φ ψ => φ.toPositive.imp ψ.toPositive
  | _, all φ => φ.toPositive.all

/-- Truth in negative free logic is truth of the translation in positive free logic, in the same
model. -/
theorem holds_negative_iff_positive [L.Structure M] (φ : Formula L n) (v : Fin n → M) :
    φ.Holds .negative E v ↔ φ.toPositive.Holds .positive E v := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t => simp [toPositive]
  | rel R ts => simp [toPositive, holds_conjList, List.mem_ofFn]
  | denotes t => exact Iff.rfl
  | imp φ ψ ihφ ihψ => simp only [holds_imp, toPositive, ihφ, ihψ]
  | all φ ih => simp only [holds_all, toPositive, ih]

end FreeLogic
