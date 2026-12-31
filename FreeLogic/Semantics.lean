/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FreeLogic.Syntax
public import Mathlib.ModelTheory.Semantics

/-!
# Semantics with an inner and an outer domain

A model consists of an outer domain `M`, which is a structure of the signature in Mathlib's sense,
and a set `E` of elements of `M`, the inner domain. Every term has a value in `M`. The value exists
if it lies in `E`. The quantifiers range over `E`. The inner domain may be empty.

Two readings of the atomic formulas are covered:

* `Variant.positive`: an atomic formula is evaluated in the outer domain. So `t = t` is true for
  every term, and a relation may hold of things that do not exist.
* `Variant.negative`: an identity or a relational formula with a term whose value does not exist is
  false.

In negative free logic `f(t)` does not exist if `t` does not. This is the condition `Strict E` on the
model. It is not part of the definition of truth and is asked for only where it is needed. In a model
without it `f(t) = s` can be true in the negative variant although `t` does not exist, so the models
of negative free logic in the usual sense are the strict ones.

Free variables are treated like names: an assignment may give them any value in the outer domain.
Neutral free logic, where such atomic formulas have no truth value, and supervaluations are not
covered.

## References

* K. Lambert, *Free Logic: Selected Essays* (2003)
* N. Gratzl, E. Pavlović and J. Nolt, *Free Logic*, Stanford Encyclopedia of Philosophy (2025)
* E. Bencivenga, *Free logics*, in: Handbook of Philosophical Logic, vol. III (1986)
-/

@[expose] public section

namespace FreeLogic

open FirstOrder Language Formula

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n m : ℕ}

/-- The two kinds of free logic that differ on atomic formulas with empty terms. -/
inductive Variant
  /-- atomic formulas with empty terms may be true, and `t = t` always is -/
  | positive
  /-- atomic formulas with empty terms are false -/
  | negative
  deriving DecidableEq

instance : Inhabited Variant := ⟨.positive⟩

/-- The condition of the variant `S` on the arguments of an atomic formula: nothing in positive free
logic, existence in negative free logic. -/
def Variant.Admits (S : Variant) (E : Set M) (x : M) : Prop :=
  S = .negative → x ∈ E

omit [L.Structure M] in
@[simp]
theorem Variant.admits_positive {E : Set M} {x : M} : Variant.positive.Admits E x :=
  fun h => nomatch h

omit [L.Structure M] in
@[simp]
theorem Variant.admits_negative {E : Set M} {x : M} : Variant.negative.Admits E x ↔ x ∈ E :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- Truth of a formula in the model with outer domain `M` and inner domain `E`, for values `v` of
the free variables in the outer domain. -/
def Formula.Holds (S : Variant) (E : Set M) : {n : ℕ} → Formula L n → (Fin n → M) → Prop
  | _, falsum, _ => False
  | _, equal s t, v =>
    s.realize v = t.realize v ∧ S.Admits E (s.realize v) ∧ S.Admits E (t.realize v)
  | _, rel R ts, v =>
    Structure.RelMap R (fun i => (ts i).realize v) ∧ ∀ i, S.Admits E ((ts i).realize v)
  | _, denotes t, v => t.realize v ∈ E
  | _, imp φ ψ, v => φ.Holds S E v → ψ.Holds S E v
  | _, all φ, v => ∀ x ∈ E, φ.Holds S E (Fin.snoc v x)

/-- Function symbols of the signature give something that exists only for arguments that exist. -/
def Strict (L : Language.{u, v}) [L.Structure M] (E : Set M) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : L.Functions k) (xs : Fin k → M), Structure.funMap f xs ∈ E → ∀ i, xs i ∈ E

variable {S : Variant} {E : Set M} {v : Fin n → M}

section Connectives

variable {φ ψ : Formula L n}

@[simp] theorem not_holds_falsum : ¬ (falsum : Formula L n).Holds S E v := id

@[simp] theorem holds_imp : (φ.imp ψ).Holds S E v ↔ (φ.Holds S E v → ψ.Holds S E v) := Iff.rfl

@[simp] theorem holds_denotes {t : L.Term (Fin n)} :
    (denotes t).Holds S E v ↔ t.realize v ∈ E := Iff.rfl

@[simp] theorem holds_all {φ : Formula L (n + 1)} :
    φ.all.Holds S E v ↔ ∀ x ∈ E, φ.Holds S E (Fin.snoc v x) := Iff.rfl

@[simp] theorem holds_not : φ.not.Holds S E v ↔ ¬ φ.Holds S E v := Iff.rfl

@[simp] theorem holds_and : (φ.and ψ).Holds S E v ↔ φ.Holds S E v ∧ ψ.Holds S E v := by
  simp only [Formula.and, holds_not, holds_imp]; tauto

@[simp] theorem holds_or : (φ.or ψ).Holds S E v ↔ φ.Holds S E v ∨ ψ.Holds S E v := by
  simp only [Formula.or, holds_not, holds_imp]; tauto

@[simp] theorem holds_iff : (φ.iff ψ).Holds S E v ↔ (φ.Holds S E v ↔ ψ.Holds S E v) := by
  simp only [Formula.iff, holds_and, holds_imp]; tauto

/-- An existential formula is true iff something in the inner domain satisfies it. -/
@[simp] theorem holds_ex {φ : Formula L (n + 1)} :
    φ.ex.Holds S E v ↔ ∃ x ∈ E, φ.Holds S E (Fin.snoc v x) := by
  simp [Formula.ex]

end Connectives

/-- In the positive variant an identity is true iff the two values are the same. -/
@[simp]
theorem holds_equal_positive {s t : L.Term (Fin n)} :
    (equal s t).Holds .positive E v ↔ s.realize v = t.realize v := by
  simp [Holds]

/-- In the negative variant an identity is true iff the two values are the same and exist. -/
@[simp]
theorem holds_equal_negative {s t : L.Term (Fin n)} :
    (equal s t).Holds .negative E v ↔ s.realize v = t.realize v ∧ s.realize v ∈ E := by
  simp only [Holds, Variant.admits_negative]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1 ▸ h.2⟩⟩

/-- In the positive variant a relational formula is true iff the relation holds of the values. -/
@[simp]
theorem holds_rel_positive {k : ℕ} {R : L.Relations k} {ts : Fin k → L.Term (Fin n)} :
    (rel R ts).Holds .positive E v ↔ Structure.RelMap R fun i => (ts i).realize v := by
  simp [Holds]

/-- In the negative variant a relational formula is true iff the relation holds of the values and
they all exist. -/
@[simp]
theorem holds_rel_negative {k : ℕ} {R : L.Relations k} {ts : Fin k → L.Term (Fin n)} :
    (rel R ts).Holds .negative E v ↔
      Structure.RelMap R (fun i => (ts i).realize v) ∧ ∀ i, (ts i).realize v ∈ E := by
  simp [Holds]

/-! ### Substitution -/

theorem realize_liftSubst (σ : Fin n → L.Term (Fin m)) (v : Fin m → M) (x : M) :
    (fun i => (liftSubst σ i).realize (Fin.snoc v x)) =
      (Fin.snoc (fun i => (σ i).realize v) x : Fin (n + 1) → M) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [liftSubst]
  · simp [liftSubst, Function.comp_def]

/-- **Substitution lemma**: substituting terms has the same effect as changing the assignment to the
values of the terms. The terms may be empty. -/
theorem holds_subst (φ : Formula L n) (σ : Fin n → L.Term (Fin m)) (v : Fin m → M) :
    (φ.subst σ).Holds S E v ↔ φ.Holds S E fun i => (σ i).realize v := by
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal s t => simp [subst, Holds]
  | rel R ts => simp [subst, Holds]
  | denotes t => simp [subst]
  | imp φ ψ ihφ ihψ => simp only [subst, holds_imp, ihφ, ihψ]
  | all φ ih => simp only [subst, holds_all, ih, realize_liftSubst]

@[simp]
theorem holds_lift (φ : Formula L n) (v : Fin n → M) (x : M) :
    φ.lift.Holds S E (Fin.snoc v x) ↔ φ.Holds S E v := by
  simp [lift, holds_subst]

/-- The formula `φ(t)` is true iff `φ` is true when the last variable has the value of `t`. -/
@[simp]
theorem holds_inst (φ : Formula L (n + 1)) (t : L.Term (Fin n)) (v : Fin n → M) :
    (φ.inst t).Holds S E v ↔ φ.Holds S E (Fin.snoc v (t.realize v)) := by
  rw [inst, holds_subst]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### Quantifiers and existence -/

/-- **Universal instantiation, guarded**: from `∀x φ` and `E!t` infer `φ(t)`. -/
theorem holds_inst_of_all {φ : Formula L (n + 1)} {t : L.Term (Fin n)} (h : φ.all.Holds S E v)
    (ht : (denotes t).Holds S E v) : (φ.inst t).Holds S E v :=
  (holds_inst φ t v).mpr (h _ ht)

/-- **Existential generalisation, guarded**: from `φ(t)` and `E!t` infer `∃x φ`. -/
theorem holds_ex_of_inst {φ : Formula L (n + 1)} {t : L.Term (Fin n)}
    (h : (φ.inst t).Holds S E v) (ht : (denotes t).Holds S E v) : φ.ex.Holds S E v :=
  holds_ex.mpr ⟨_, ht, (holds_inst φ t v).mp h⟩

/-- Universal instantiation holds without a guard for the term `t` and all formulas iff `t`
exists. -/
theorem forall_holds_inst_iff {t : L.Term (Fin n)} :
    (∀ φ : Formula L (n + 1), φ.all.Holds S E v → (φ.inst t).Holds S E v) ↔ t.realize v ∈ E := by
  refine ⟨fun h => ?_, fun ht φ hφ => holds_inst_of_all hφ ht⟩
  simpa using h (denotes (.var (Fin.last n))) fun x hx => by simpa using hx

/-- Existential generalisation holds without a guard for the term `t` and all formulas iff `t`
exists. -/
theorem forall_holds_ex_iff {t : L.Term (Fin n)} :
    (∀ φ : Formula L (n + 1), (φ.inst t).Holds S E v → φ.ex.Holds S E v) ↔ t.realize v ∈ E := by
  refine ⟨fun h => by_contra fun ht => ?_, fun ht φ hφ => holds_ex_of_inst hφ ht⟩
  obtain ⟨x, hx, hx'⟩ := holds_ex.mp (h (denotes (.var (Fin.last n))).not (by simpa using ht))
  exact hx' (by simpa using hx)

/-- **Existence can be defined** by identity and quantification: `E!t` is equivalent to
`∃x (x = t)`, in both variants. -/
theorem holds_denotes_iff_ex_equal (t : L.Term (Fin n)) : (denotes t).Holds S E v ↔
    (equal (.var (Fin.last n)) (t.relabel Fin.castSucc)).ex.Holds S E v := by
  have ht (x : M) : (t.relabel Fin.castSucc).realize (Fin.snoc v x : Fin (n + 1) → M) =
      t.realize v := by simp [Function.comp_def]
  rw [holds_ex, holds_denotes]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [Holds, Term.realize_var, Fin.snoc_last, ht]
    exact ⟨trivial, fun _ => h, fun _ => h⟩
  · rintro ⟨x, hx, h⟩
    simp only [Holds, Term.realize_var, Fin.snoc_last, ht] at h
    exact h.1 ▸ hx

/-- Everything that is quantified over exists. -/
theorem holds_all_denotes : (denotes (L := L) (.var (Fin.last n))).all.Holds S E v :=
  fun x hx => by simpa using hx

/-- With an empty inner domain every universal formula is true. -/
theorem holds_all_of_empty (φ : Formula L (n + 1)) : φ.all.Holds S (∅ : Set M) v :=
  fun _ h => h.elim

/-- With an empty inner domain every existential formula is false. -/
theorem not_holds_ex_of_empty (φ : Formula L (n + 1)) : ¬ φ.ex.Holds S (∅ : Set M) v := by
  simp

/-- That something exists can be said by `∃x E!x`. It holds iff the inner domain is not empty. -/
theorem holds_ex_denotes_iff :
    (denotes (L := L) (.var (Fin.last n))).ex.Holds S E v ↔ E.Nonempty := by
  simp [Set.Nonempty]

/-! ### Identity and atomic formulas -/

/-- In positive free logic every term is identical with itself, whether it denotes or not. -/
theorem holds_equal_self_positive (t : L.Term (Fin n)) : (equal t t).Holds .positive E v := by
  simp

/-- In negative free logic a term is identical with itself iff it denotes. -/
theorem holds_equal_self_negative_iff {t : L.Term (Fin n)} :
    (equal t t).Holds .negative E v ↔ (denotes t).Holds .negative E v := by
  simp

/-- If the functions are strict and a term exists, then so do the values of its variables. In
negative free logic an atomic formula with an empty variable is therefore false. -/
theorem Strict.mem_of_realize_mem (hE : Strict L E) {α : Type*} {t : L.Term α} {v : α → M}
    (h : t.realize v ∈ E) [DecidableEq α] : ∀ i ∈ t.varFinset, v i ∈ E := by
  induction t with
  | var j => simpa using h
  | func f ts ih =>
    intro i hi
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := hi
    exact ih j (hE f _ h j) i hj

/-! ### Finite models -/

/-- Truth in a finite model with decidable relations is decidable. -/
instance Formula.decidableHolds [Fintype M] [DecidableEq M] [DecidablePred (· ∈ E)]
    [∀ (k : ℕ) (R : L.Relations k) (xs : Fin k → M), Decidable (Structure.RelMap R xs)] :
    {n : ℕ} → (φ : Formula L n) → (v : Fin n → M) → Decidable (φ.Holds S E v)
  | _, falsum, _ => .isFalse id
  | _, equal s t, v => inferInstanceAs (Decidable (s.realize v = t.realize v ∧
      (S = .negative → s.realize v ∈ E) ∧ (S = .negative → t.realize v ∈ E)))
  | _, rel R ts, v => inferInstanceAs (Decidable (Structure.RelMap R (fun i => (ts i).realize v) ∧
      ∀ i, S = .negative → (ts i).realize v ∈ E))
  | _, denotes t, v => inferInstanceAs (Decidable (t.realize v ∈ E))
  | _, imp φ ψ, v =>
    have := decidableHolds φ v
    have := decidableHolds ψ v
    inferInstanceAs (Decidable (φ.Holds S E v → ψ.Holds S E v))
  | _, all φ, v =>
    have := fun x => decidableHolds φ (Fin.snoc v x : Fin _ → M)
    inferInstanceAs (Decidable (∀ x, x ∈ E → φ.Holds S E (Fin.snoc v x)))

end FreeLogic
