/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.ModelTheory.Syntax

/-!
# Formulas of free logic

Signatures and terms are those of Mathlib's `FirstOrder.Language`. The formulas have one more kind
of atomic formula, `E!t`, which says that the term `t` denotes something that exists.

* `Formula L n`: formulas with free variables among `0, …, n - 1`. As in Mathlib, a quantifier binds
  the last variable.
* `Formula.subst`: simultaneous substitution of terms for the free variables, without capture.
* `Formula.lift`, `Formula.inst`: one more free variable; a term for the last variable.
-/

@[expose] public section

namespace FreeLogic

open FirstOrder Language

universe u v

/-- Formulas of free first-order logic over a signature `L`, with `n` free variables. -/
inductive Formula (L : Language.{u, v}) : ℕ → Type (max u v)
  /-- falsity -/
  | falsum {n : ℕ} : Formula L n
  /-- identity `s = t` -/
  | equal {n : ℕ} (s t : L.Term (Fin n)) : Formula L n
  /-- a relation symbol applied to terms -/
  | rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Fin n)) : Formula L n
  /-- the existence predicate `E!t` -/
  | denotes {n : ℕ} (t : L.Term (Fin n)) : Formula L n
  /-- implication -/
  | imp {n : ℕ} (φ ψ : Formula L n) : Formula L n
  /-- universal quantification over what exists; it binds the last variable -/
  | all {n : ℕ} (φ : Formula L (n + 1)) : Formula L n

namespace Formula

variable {L : Language.{u, v}} {n m : ℕ}

instance : Inhabited (Formula L n) := ⟨falsum⟩

/-- Negation, as `φ → ⊥`. -/
def not (φ : Formula L n) : Formula L n := φ.imp falsum

/-- Conjunction, as `¬(φ → ¬ψ)`. -/
def and (φ ψ : Formula L n) : Formula L n := (φ.imp ψ.not).not

/-- Disjunction, as `¬φ → ψ`. -/
def or (φ ψ : Formula L n) : Formula L n := φ.not.imp ψ

/-- Equivalence. -/
def iff (φ ψ : Formula L n) : Formula L n := (φ.imp ψ).and (ψ.imp φ)

/-- Existential quantification over what exists, as `¬∀¬`. -/
def ex (φ : Formula L (n + 1)) : Formula L n := φ.not.all.not

/-- A substitution under a quantifier: the new last variable stays as it is. -/
def liftSubst (σ : Fin n → L.Term (Fin m)) : Fin (n + 1) → L.Term (Fin (m + 1)) :=
  Fin.snoc (fun i => (σ i).relabel Fin.castSucc) (Term.var (Fin.last m))

/-- Simultaneous substitution of terms for the free variables. -/
def subst : {n m : ℕ} → (Fin n → L.Term (Fin m)) → Formula L n → Formula L m
  | _, _, _, falsum => falsum
  | _, _, σ, equal s t => equal (s.subst σ) (t.subst σ)
  | _, _, σ, rel R ts => rel R fun i => (ts i).subst σ
  | _, _, σ, denotes t => denotes (t.subst σ)
  | _, _, σ, imp φ ψ => imp (φ.subst σ) (ψ.subst σ)
  | _, _, σ, all φ => all (φ.subst (liftSubst σ))

/-- The same formula with one more free variable, which does not occur in it. -/
def lift (φ : Formula L n) : Formula L (n + 1) :=
  φ.subst fun i => Term.var i.castSucc

/-- The formula `φ(t)`: the term `t` in place of the last variable. -/
def inst (φ : Formula L (n + 1)) (t : L.Term (Fin n)) : Formula L n :=
  φ.subst (Fin.snoc Term.var t)

theorem _root_.FreeLogic.subst_var_comp (g : Fin n → Fin m) (t : L.Term (Fin n)) :
    t.subst (fun i => Term.var (g i)) = t.relabel g := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (Term.func f) (funext ih)

/-- A term in place of a variable that does not occur. -/
theorem _root_.FreeLogic.relabel_castSucc_subst (t r : L.Term (Fin n)) :
    (t.relabel Fin.castSucc).subst (Fin.snoc Term.var r) = t := by
  induction t with
  | var => simp [Term.relabel, Term.subst]
  | func f ts ih => exact congrArg (Term.func f) (funext ih)

theorem _root_.FreeLogic.subst_subst_term {k : ℕ} (σ : Fin n → L.Term (Fin m))
    (τ : Fin m → L.Term (Fin k)) (t : L.Term (Fin n)) :
    (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (Term.func f) (funext ih)

theorem liftSubst_var : liftSubst (L := L) (Term.var (α := Fin n)) = Term.var := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [liftSubst, Term.relabel]

theorem liftSubst_subst {k : ℕ} (σ : Fin n → L.Term (Fin m)) (τ : Fin m → L.Term (Fin k)) :
    (fun i => (liftSubst σ i).subst (liftSubst τ)) = liftSubst fun i => (σ i).subst τ := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [liftSubst, Term.subst]
  · simp only [liftSubst, Fin.snoc_castSucc]
    rw [← subst_var_comp Fin.castSucc (σ i), subst_subst_term,
      ← subst_var_comp Fin.castSucc ((σ i).subst τ), subst_subst_term]
    refine congrArg _ (funext fun j => ?_)
    simp [Term.subst, subst_var_comp]

/-- Substituting every variable for itself changes nothing. -/
@[simp]
theorem subst_var (φ : Formula L n) : φ.subst Term.var = φ := by
  have term {n : ℕ} (t : L.Term (Fin n)) : t.subst Term.var = t := by
    induction t with
    | var => rfl
    | func f ts ih => exact congrArg (Term.func f) (funext ih)
  induction φ with
  | falsum => rfl
  | equal | rel | denotes => simp [subst, term]
  | imp _ _ ihφ ihψ => rw [subst, ihφ, ihψ]
  | all _ ih => rw [subst, liftSubst_var, ih]

/-- Two substitutions in a row are one substitution. -/
theorem subst_subst {k : ℕ} (φ : Formula L n) (σ : Fin n → L.Term (Fin m))
    (τ : Fin m → L.Term (Fin k)) :
    (φ.subst σ).subst τ = φ.subst fun i => (σ i).subst τ := by
  induction φ generalizing m k with
  | falsum => rfl
  | equal | rel | denotes => simp [subst, subst_subst_term]
  | imp _ _ ihφ ihψ => simp only [subst, ihφ, ihψ]
  | all _ ih => simp only [subst, ih, liftSubst_subst]

/-- A term in place of a variable that does not occur in a formula. -/
@[simp]
theorem inst_lift (φ : Formula L n) (t : L.Term (Fin n)) : φ.lift.inst t = φ := by
  rw [lift, inst, subst_subst]
  simp [Term.subst]

/-- Instantiating `∀x φ`, read with one more free variable, with this variable gives `φ`. -/
theorem inst_subst_liftSubst (φ : Formula L (n + 1)) :
    (φ.subst (liftSubst fun i => Term.var i.castSucc)).inst (Term.var (Fin.last n)) = φ := by
  rw [inst, subst_subst]
  conv_rhs => rw [← subst_var φ]
  refine congrArg (φ.subst ·) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [liftSubst, Term.relabel, Term.subst]

end Formula

end FreeLogic
