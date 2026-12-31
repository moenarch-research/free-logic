/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FreeLogic

/-! Sanity checks: the definitions have instances and non-instances, the hypotheses of the main
theorems can be met, and the two systems prove different formulas. -/

namespace FreeLogicTest.Sanity

open FreeLogic FreeLogic.Formula
open FirstOrder (Language)
open FirstOrder.Language (Structure)

/-- One unary function and one predicate. -/
def Sig : Language := ⟨fun k => PLift (k = 1), fun k => PLift (k = 1)⟩

/-- The natural numbers with the constant function `0` and the predicate that holds of nothing
but `5`. -/
instance : Sig.Structure ℕ where
  funMap _ _ := 0
  RelMap R xs := xs ⟨0, R.down ▸ Nat.one_pos⟩ = 5

/-- The function symbol applied to a term. -/
def app {n : ℕ} (t : Sig.Term (Fin n)) : Sig.Term (Fin n) := .func ⟨rfl⟩ fun _ => t

/-- The predicate applied to a term. -/
def five {n : ℕ} (t : Sig.Term (Fin n)) : Formula Sig n := rel ⟨rfl⟩ fun _ => t

/-! ### Substitution -/

/-- Substitution does not capture: in `∃y (y = x)` the term `f(z)` for `x` gives `∃y (y = f(z))`,
where `z` is still the free variable. -/
example : (equal (.var 1) (.var 0) : Formula Sig 2).ex.subst (fun _ => app (.var (0 : Fin 1))) =
    (equal (.var 1) (app (.var 0))).ex := rfl

/-- `inst` replaces the last variable and leaves the others. -/
example : (equal (.var 0) (.var 1) : Formula Sig 2).inst (app (.var 0)) =
    equal (.var 0) (app (.var 0)) := rfl

/-! ### Strict functions -/

/-- With everything existing, functions are strict. If only `0` exists, they are not: `f(1) = 0`
exists, but `1` does not. -/
example : Strict Sig (Set.univ : Set ℕ) ∧ ¬ Strict Sig ({0} : Set ℕ) :=
  ⟨fun _ _ _ _ _ => trivial, fun h =>
    absurd (h (⟨rfl⟩ : Sig.Functions 1) (fun _ => 1) rfl 0) (by simp)⟩

/-- Strictness is needed for soundness of the negative system: `E!f(x) → E!x` is derivable there and
fails in the model where only `0` exists. -/
example : Derivable .negative ∅ ((denotes (app (.var (0 : Fin 1)))).imp (denotes (.var 0))) ∧
    ¬ ((denotes (app (.var (0 : Fin 1)))).imp (denotes (.var 0))).Holds .negative ({0} : Set ℕ)
      fun _ => 1 :=
  ⟨.impI (.denotesOfFunc (S := .negative) (f := (⟨rfl⟩ : Sig.Functions 1))
      (ts := fun _ => .var 0) rfl 0 .head),
    fun h => absurd (h rfl) (by simp)⟩

/-- The hypotheses of the soundness theorem can be met with premises, in both variants: the only
number that exists is `5`, and the variable has the value `5`. -/
example (S : Variant) (φ : Formula Sig 1)
    (h : Derivable S {five (.var 0), denotes (.var 0)} φ) :
    letI : Sig.Structure ℕ := ⟨fun _ _ => 7, fun R xs => xs ⟨0, R.down ▸ Nat.one_pos⟩ = 5⟩
    φ.Holds S ({5} : Set ℕ) fun _ => 5 := by
  let : Sig.Structure ℕ := ⟨fun _ _ => 7, fun R xs => xs ⟨0, R.down ▸ Nat.one_pos⟩ = 5⟩
  refine h.sound (fun _ _ f xs h => absurd (show (7 : ℕ) = 5 from h) (by decide)) ?_
  rintro ψ (rfl | rfl)
  · exact ⟨rfl, fun _ _ => rfl⟩
  · rfl

/-- Strictness is not part of negative truth: if only `0` exists, `f(x) = f(x)` is true for `x = 1`,
although `1` does not exist. In a strict model this cannot happen. -/
example : (equal (app (.var 0)) (app (.var 0)) : Formula Sig 1).Holds .negative ({0} : Set ℕ)
    fun _ => 1 :=
  holds_equal_negative.mpr ⟨rfl, rfl⟩

example {E : Set ℕ} (hE : Strict Sig E) {v : Fin 1 → ℕ}
    (h : (equal (app (.var 0)) (app (.var 0)) : Formula Sig 1).Holds .negative E v) : v 0 ∈ E :=
  hE.mem_of_realize_mem (holds_equal_negative.mp h).2 0 (by simp [app])

/-! ### Positive against negative -/

/-- One relation with two arguments. -/
def Order : Language := ⟨fun _ => Empty, fun k => PLift (k = 2)⟩

/-- In the negative variant all terms of an atomic formula have to exist, not only one: `x ≤ y` is
false if one of `x` and `y` does not exist, whichever it is. -/
example : letI : Order.Structure ℕ := ⟨fun f => f.elim, fun _ _ => True⟩
    let φ : Formula Order 2 := rel (⟨rfl⟩ : Order.Relations 2) ![.var 0, .var 1]
    φ.Holds .positive ({0} : Set ℕ) ![0, 1] ∧ φ.Holds .negative ({0} : Set ℕ) ![0, 0] ∧
      ¬ φ.Holds .negative ({0} : Set ℕ) ![0, 1] ∧ ¬ φ.Holds .negative ({0} : Set ℕ) ![1, 0] := by
  let : Order.Structure ℕ := ⟨fun f => f.elim, fun _ _ => True⟩
  refine ⟨holds_rel_positive.mpr trivial, holds_rel_negative.mpr ⟨trivial, ?_⟩, fun h => ?_,
    fun h => ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  · exact absurd (show (1 : ℕ) = 0 from (holds_rel_negative.mp h).2 1) (by decide)
  · exact absurd (show (1 : ℕ) = 0 from (holds_rel_negative.mp h).2 0) (by decide)


/-- The two systems prove different formulas, and neither contains the other. -/
example : (∃ φ : Formula Sig 1, Derivable .positive ∅ φ ∧ ¬ Derivable .negative ∅ φ) ∧
    ∃ φ : Formula Sig 1, Derivable .negative ∅ φ ∧ ¬ Derivable .positive ∅ φ :=
  ⟨⟨_, derivable_equal_self_positive (.var 0), not_derivable_equal_self_negative _⟩,
    ⟨_, .impI (.denotesOfRel rfl 0 .head),
      not_derivable_denotes_of_rel_positive (⟨rfl⟩ : Sig.Relations 1) (fun _ => .var 0) 0⟩⟩

/-- The guard in universal instantiation is satisfiable and not always satisfied. -/
example : ((denotes (.var (0 : Fin 1)) : Formula Sig 1).Holds .positive ({0} : Set ℕ) fun _ => 0) ∧
    ¬ (denotes (.var (0 : Fin 1)) : Formula Sig 1).Holds .positive ({0} : Set ℕ) fun _ => 1 := by
  simp

/-- With an empty inner domain a contradiction holds of everything that exists. -/
example (S : Variant) (v : Fin 0 → ℕ) :
    (falsum : Formula Sig 1).all.Holds S (∅ : Set ℕ) v :=
  holds_all_of_empty _

/-! ### Reduction to classical logic -/

/-- `∀x ∃y (y = f(x))` in Mathlib's semantics and in free logic. -/
example : let φ := (equal (.var 1) (app (.var 0)) : Formula Sig 2).ex.all
    φ.Holds .negative (Set.univ : Set ℕ) default ∧
      φ.toClassical.Realize (default : Empty → ℕ) default := by
  intro φ
  have h : φ.Holds .negative (Set.univ : Set ℕ) default := fun x _ =>
    holds_ex.mpr ⟨0, trivial, by simp [app]; rfl⟩
  exact ⟨h, (holds_univ_iff_realize φ default).mp h⟩

/-- The reduction needs that everything exists: `∃y (y = f(x))` fails if `0` does not exist. -/
example : ¬ (equal (.var 1) (app (.var 0)) : Formula Sig 2).ex.Holds .positive ({1} : Set ℕ)
    fun _ => 1 := by
  rw [holds_ex]
  rintro ⟨x, hx, h⟩
  obtain rfl : x = 1 := hx
  exact absurd (holds_equal_positive.mp h) (show (1 : ℕ) ≠ 0 by decide)

/-- The translation of negative into positive free logic changes truth values in the positive
reading: `5` has the property, but if it does not exist, only the positive reading says so. -/
example : let φ := five (.var (0 : Fin 1))
    φ.Holds .positive (∅ : Set ℕ) (fun _ => 5) ∧
      ¬ φ.toPositive.Holds .positive (∅ : Set ℕ) fun _ => 5 := by
  intro φ
  refine ⟨holds_rel_positive.mpr rfl, fun h => ?_⟩
  exact (holds_rel_negative.mp ((holds_negative_iff_positive φ _).mpr h)).2 0

/-! ### Classical formulas read in free logic -/

section Classical

open FirstOrder.Language (BoundedFormula LHom)

/-- The values of no variables, in the form in which the library has them. -/
abbrev noVars : Empty → ℕ := @default _ Unique.instInhabited

/-- The function symbol of `Sig`. -/
abbrev symbol : Sig.Functions 1 := ⟨rfl⟩

/-- The classical formula `∀x ∃y (y = f(x))`, with Mathlib's constructors. -/
def total : Sig.BoundedFormula Empty 0 :=
  (BoundedFormula.equal (n := 2) (.var (.inr 1)) (.func symbol fun _ => .var (.inr 0))).ex.all

/-- Reading it in free logic gives the same formula with the connectives of free logic. -/
example : ofClassical total = (equal (.var 1) (app (.var 0)) : Formula Sig 2).ex.all := rfl

/-- Its truth value changes with the reading. Every structure satisfies it classically, and so does
free logic if everything exists. If `0` does not exist, the value of `f` is missing. -/
example (v : Fin 0 → ℕ) : total.Realize noVars v ∧
    (ofClassical total).Holds .positive (Set.univ : Set ℕ) v ∧
    ¬ (ofClassical total).Holds .positive ({1} : Set ℕ) v := by
  have h : total.Realize noVars v := by
    simp only [total, BoundedFormula.realize_all, BoundedFormula.realize_ex]
    exact fun _ => ⟨0, rfl⟩
  refine ⟨h, (holds_univ_ofClassical_iff _ _).mpr h, fun h => ?_⟩
  have h : (equal (.var 1) (app (.var 0)) : Formula Sig 2).ex.Holds .positive ({1} : Set ℕ)
      (Fin.snoc v 1) := h 1 rfl
  obtain ⟨x, hx, h⟩ := holds_ex.mp h
  obtain rfl : x = 1 := hx
  exact absurd (holds_equal_positive.mp h) (show (1 : ℕ) ≠ 0 by decide)

/-! ### Restricted quantifiers -/

/-- The signature for existence has no function and exactly one relation, with one argument. -/
example : (∀ k, IsEmpty (existence.Functions k)) ∧
    ∀ k, Nonempty (existence.Relations k) ↔ k = 1 :=
  ⟨fun _ => ⟨fun f => nomatch f⟩, fun _ => ⟨fun ⟨.exists'⟩ => rfl, fun h => h ▸ ⟨.exists'⟩⟩⟩

/-- The relation holds of the members of the inner domain and of nothing else. -/
example : letI := existenceStructure ({2, 3} : Set ℕ)
    Structure.RelMap (L := existence) ExistenceSymbol.exists' ![2] ∧
      ¬ Structure.RelMap (L := existence) ExistenceSymbol.exists' ![(5 : ℕ)] :=
  ⟨.inl rfl, fun h => absurd (show (5 : ℕ) = 2 ∨ 5 = 3 from h) (by decide)⟩

/-- The signature with the additional predicate. -/
abbrev SigE : Language := Sig.sum existence

/-- The term `f(x)` in the extended signature, with the function symbol of the first summand. -/
example : liftTerm (app (.var (0 : Fin 1))) =
    (.func (.inl symbol : SigE.Functions 1) fun _ => .var (.inr 0) :
      SigE.Term (Empty ⊕ Fin 1)) := rfl

/-- `E!t` in the extended signature is the additional predicate, applied to `t`. -/
def ex! {n : ℕ} (t : SigE.Term (Empty ⊕ Fin n)) : SigE.BoundedFormula Empty n :=
  .rel (.inr ExistenceSymbol.exists' : SigE.Relations 1) fun _ => t

/-- `F t` in the extended signature. -/
def five! {n : ℕ} (t : SigE.Term (Empty ⊕ Fin n)) : SigE.BoundedFormula Empty n :=
  .rel (.inl (⟨rfl⟩ : Sig.Relations 1) : SigE.Relations 1) fun _ => t

example : existsFormula (L := Sig) (.var (0 : Fin 1)) = ex! (.var (.inr 0)) := rfl

/-- `∀x F x` becomes `∀x (E!x → F x)`. -/
example : (five (.var (0 : Fin 1))).all.relativize .positive =
    ((ex! (n := 1) (.var (.inr 0))).imp (five! (.var (.inr 0)))).all := rfl

/-- `∃x (x = x)` becomes `¬∀x (E!x → ¬ x = x)`. In the negative variant the identity demands in
addition that its terms exist. -/
example : (equal (.var 0) (.var 0) : Formula Sig 1).ex.relativize .positive =
      (((ex! (n := 1) (.var (.inr 0))).imp
        (.not (.equal (.var (.inr 0)) (.var (.inr 0))))).all).not ∧
    (equal (.var 0) (.var 0) : Formula Sig 1).relativize .negative =
      .equal (.var (.inr 0)) (.var (.inr 0)) ⊓ (ex! (.var (.inr 0)) ⊓ ex! (.var (.inr 0))) :=
  ⟨rfl, rfl⟩

/-- The truth of a translation, computed with Mathlib's semantics alone: `∃x F x` says that `5` is
in the inner domain, and `F x` that `x` is `5`, in the negative variant also that it exists. -/
example (E : Set ℕ) (S : Variant) (x : ℕ) : letI := existenceStructure E
    (((five (.var (0 : Fin 1))).ex.relativize S).Realize noVars Fin.elim0 ↔ 5 ∈ E) ∧
    (((five (.var (0 : Fin 1))).relativize S).Realize noVars (fun _ => x) ↔
      x = 5 ∧ (S = .negative → x ∈ E)) := by
  let := existenceStructure E
  have hF (y : ℕ) (v : Fin 1 → ℕ) (hv : v 0 = y) :
      ((five (.var (0 : Fin 1))).relativize S).Realize noVars v ↔
        y = 5 ∧ (S = .negative → y ∈ E) := by
    subst hv
    cases S
    · exact ⟨fun h => ⟨h, fun h => nomatch h⟩, fun h => h.1⟩
    · refine (BoundedFormula.realize_inf ..).trans (and_congr Iff.rfl ?_)
      rw [BoundedFormula.realize_iInf]
      exact ⟨fun h _ => h 0, fun h _ => h rfl⟩
  refine ⟨?_, hF x _ rfl⟩
  have h : ((five (.var (0 : Fin 1))).ex.relativize S).Realize noVars Fin.elim0 ↔
      ¬ ∀ y ∈ E, ¬ ((five (.var (0 : Fin 1))).relativize S).Realize noVars
        (Fin.snoc (α := fun _ => ℕ) Fin.elim0 y) := Iff.rfl
  simp only [h, hF _ _ rfl]
  simp only [Fin.snoc, Fin.isValue]
  constructor
  · intro h
    by_contra h5
    exact h fun y hy h' => h5 (h'.1 ▸ hy)
  · exact fun h5 h => h 5 h5 ⟨rfl, fun _ => h5⟩

end Classical

/-! ### Partial structures from models -/

section Partial

open PartialStructure

/-- The integers, where the function symbol subtracts one and the predicate says "even". -/
@[implicit_reducible]
def integers : Sig.Structure ℤ where
  funMap f xs := xs ⟨0, f.down ▸ Nat.one_pos⟩ - 1
  RelMap R xs := Even (xs ⟨0, R.down ▸ Nat.one_pos⟩)

/-- Only the integers from `0` on exist. -/
abbrev Nonneg : Set ℤ := {x | 0 ≤ x}

/-- In the partial structure on them `3 - 1` is `2`, and `0 - 1` has no value. -/
example : letI := integers
    let P : PartialStructure Sig Nonneg := ofInner Nonneg
    P.func (⟨rfl⟩ : Sig.Functions 1) (fun _ => ⟨3, by simp⟩) = some ⟨2, by simp⟩ ∧
    P.func (⟨rfl⟩ : Sig.Functions 1) (fun _ => ⟨0, by simp⟩) = none ∧
    P.Rel (⟨rfl⟩ : Sig.Relations 1) (fun _ => ⟨4, by simp⟩) ∧
    ¬ P.Rel (⟨rfl⟩ : Sig.Relations 1) (fun _ => ⟨3, by simp⟩) := by
  let := integers
  refine ⟨dite_eq_left (show (0 : ℤ) ≤ 3 - 1 by lia), dite_eq_right (show ¬ (0 : ℤ) ≤ 0 - 1 by lia),
    (by decide : Even (4 : ℤ)), (by decide : ¬ Even (3 : ℤ))⟩

open Classical in
/-- Back and forth: the partial structure on the inner domain of the model that belongs to `P` is
`P` itself, up to the name of the elements. -/
example {L : Language} {D : Type} (P : PartialStructure L D) {k : ℕ} (f : L.Functions k)
    (R : L.Relations k) (ds : Fin k → D) :
    letI := P.toStructure
    let Q : PartialStructure L (Set.range (some : D → Option D)) := ofInner _
    Q.func f (fun i => ⟨some (ds i), ds i, rfl⟩) =
      (P.func f ds).map (fun d => ⟨some d, d, rfl⟩) ∧
    (Q.Rel R (fun i => ⟨some (ds i), ds i, rfl⟩) ↔ P.Rel R ds) := by
  let := P.toStructure
  refine ⟨?_, (P.describes_toStructure.rel_iff R ds).symm⟩
  have h : Structure.funMap f (fun i => some (ds i)) = P.func f ds := P.funMap_some f ds
  change (if h : Structure.funMap f (fun i => some (ds i)) ∈ Set.range (some : D → Option D) then
    some (⟨_, h⟩ : Set.range (some : D → Option D)) else none) = _
  split_ifs with hd
  · obtain ⟨d, hd⟩ := hd
    simp [← hd.trans h, ← hd]
  · rw [h] at hd
    cases hf : P.func f ds with
    | none => rfl
    | some d => exact absurd ⟨d, hf.symm⟩ hd

/-- The partial structure in which no function has a value does not describe the integers from `0`
on, since `3 - 1` exists there. -/
example : letI := integers
    ¬ (default : PartialStructure Sig Nonneg).Describes Subtype.val Nonneg := by
  let := integers
  intro h
  have := (h.func_iff (⟨rfl⟩ : Sig.Functions 1) (fun _ => ⟨3, by simp⟩) ⟨2, by simp⟩).mpr
    (show (3 : ℤ) - 1 = 2 by rfl)
  exact absurd this (by simp [default])

/-- `holds_ofInner_iff` needs strict functions. Let `f` exchange `0` and `1`, and let only `0`
exist. Then `f(f(0))` exists in the model. In the partial structure `f(0)` has no value, and so neither
has `f(f(0))`. -/
example : letI : Sig.Structure ℕ := ⟨fun f xs => 1 - xs ⟨0, f.down ▸ Nat.one_pos⟩, fun _ _ => True⟩
    let φ : Formula Sig 1 := denotes (app (app (.var 0)))
    φ.Holds .negative ({0} : Set ℕ) (fun _ => 0) ∧
      ¬ (ofInner (L := Sig) ({0} : Set ℕ)).Holds φ fun _ => ⟨0, rfl⟩ := by
  let : Sig.Structure ℕ := ⟨fun f xs => 1 - xs ⟨0, f.down ▸ Nat.one_pos⟩, fun _ _ => True⟩
  refine ⟨rfl, ?_⟩
  rintro ⟨d, ds, hds, -⟩
  obtain ⟨es, hes, h⟩ := hds 0
  have he : (es 0 : ℕ) = 0 := (es 0).2
  have : ¬ 1 - (es 0 : ℕ) ∈ ({0} : Set ℕ) := by simp [he]
  exact absurd (h.symm.trans (dite_eq_right this)) (by simp)

end Partial

end FreeLogicTest.Sanity
