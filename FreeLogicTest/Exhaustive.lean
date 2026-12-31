/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FreeLogic
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks in all 128 models with two outer objects, one name, one predicate and one
unary function: which laws are valid in positive, in negative and in both kinds of free logic. -/

namespace FreeLogicTest.Exhaustive

open FreeLogic FreeLogic.Formula
open FirstOrder (Language)
open FirstOrder.Language (Structure)

/-- One name `c` and one unary function `f`. -/
inductive Func : ℕ → Type
  | c : Func 0
  | f : Func 1

/-- One predicate `P`. -/
inductive Rel : ℕ → Type
  | P : Rel 1

/-- The signature. -/
def Sig : Language := ⟨Func, Rel⟩

/-- A structure on two objects. -/
@[implicit_reducible]
def model (a : Bool) (g p : Bool → Bool) : Sig.Structure Bool where
  funMap | Func.c, _ => a | Func.f, xs => g (xs 0)
  RelMap | Rel.P, xs => p (xs 0) = true

/-- The term `c`. -/
def c {n : ℕ} : Sig.Term (Fin n) := .func Func.c Fin.elim0

/-- The term `f t`. -/
def f {n : ℕ} (t : Sig.Term (Fin n)) : Sig.Term (Fin n) := .func Func.f fun _ => t

/-- The formula `P t`. -/
def P {n : ℕ} (t : Sig.Term (Fin n)) : Formula Sig n := rel Rel.P fun _ => t

/-- The bound variable in a formula with one quantifier. -/
def x : Sig.Term (Fin 1) := .var 0

/-- Truth of a sentence in the model with inner domain `e`. -/
def truth (S : Variant) (a : Bool) (g p e : Bool → Bool) (φ : Formula Sig 0) : Prop :=
  @Formula.Holds Sig Bool (model a g p) S {b | e b = true} 0 φ Fin.elim0

instance (a : Bool) (g p : Bool → Bool) : (k : ℕ) → (R : Sig.Relations k) → (xs : Fin k → Bool) →
    Decidable (@Structure.RelMap Sig Bool (model a g p) k R xs)
  | _, Rel.P, xs => inferInstanceAs (Decidable (p (xs 0) = true))

instance (S : Variant) (a : Bool) (g p e : Bool → Bool) (φ : Formula Sig 0) :
    Decidable (truth S a g p e φ) :=
  haveI : DecidablePred (· ∈ {b : Bool | e b = true}) := fun b =>
    inferInstanceAs (Decidable (e b = true))
  @Formula.decidableHolds Sig Bool (model a g p) S {b | e b = true} _ _ this _ 0 φ Fin.elim0

/-- The function is strict: `f b` exists only if `b` exists. -/
abbrev IsStrict (g e : Bool → Bool) : Prop := ∀ b, e (g b) = true → e b = true

/-- Truth in all models with two outer objects, for the negative variant only those with a strict
function. -/
def Valid (S : Variant) (φ : Formula Sig 0) : Prop :=
  ∀ a g p e, (S = .negative → IsStrict g e) → truth S a g p e φ

instance (S : Variant) (φ : Formula Sig 0) : Decidable (Valid S φ) := by
  unfold Valid; infer_instance

/-- `IsStrict` is the condition `Strict` of the library. -/
example (a : Bool) (g p e : Bool → Bool) :
    letI := model a g p
    IsStrict g e ↔ Strict Sig {b | e b = true} := by
  constructor
  · intro h k F xs hF i
    cases F with
    | c => exact i.elim0
    | f => rw [Subsingleton.elim i 0]; exact h _ hF
  · exact fun h b hb => h Func.f (fun _ => b) hb 0

/-- Valid in both variants. -/
example : ∀ φ ∈ [
    -- guarded instantiation and generalisation
    (P x).all.imp ((denotes c).imp (P c)), (P c).imp ((denotes c).imp (P x).ex),
    -- existence
    (denotes x).all, (denotes c).iff (equal x c).ex, (denotes c).imp (equal c c),
    -- distribution, and a vacuous quantifier
    ((P x).imp (P (f x))).all.imp ((P x).all.imp (P (f x)).all), (P c).imp (P c).all,
    -- identity
    (equal c (f c)).imp ((P c).imp (P (f c))), (equal x x).all, (P c).imp (equal c c)],
    Valid .positive φ ∧ Valid .negative φ := by
  decide +kernel

/-- Valid in the positive variant only. -/
example : ∀ φ ∈ [equal c c, equal (f c) (f c), (denotes c).not.imp (equal c c)],
    Valid .positive φ ∧ ¬ Valid .negative φ := by
  decide +kernel

/-- Valid in the negative variant only. -/
example : ∀ φ ∈ [(P c).imp (denotes c), (equal c c).imp (denotes c), (P c).imp (P x).ex,
    (denotes (f c)).imp (denotes c), (P (f c)).imp (denotes c)],
    Valid .negative φ ∧ ¬ Valid .positive φ := by
  decide +kernel

/-- Valid in neither variant, although each is valid in classical logic. -/
def classicalOnly : List (Formula Sig 0) :=
  [(P x).all.imp (P c), (P c).not.imp (P x).not.ex, (denotes x).ex, denotes c,
    (P x).all.imp (P x).ex, (equal x c).ex]

example : ∀ φ ∈ classicalOnly, ¬ Valid .positive φ ∧ ¬ Valid .negative φ := by
  decide +kernel

/-- When everything exists they are true, in both variants. -/
example : ∀ φ ∈ classicalOnly, ∀ a g p,
    truth .positive a g p (fun _ => true) φ ∧ truth .negative a g p (fun _ => true) φ := by
  decide +kernel

/-- The two variants agree on every listed formula when everything exists, whether it is valid or
not. -/
example : ∀ φ ∈ [P c, equal c (f c), (P x).ex, (equal x (f x)).all, (P (f x)).all.imp (P x).all],
    ∀ a g p, truth .positive a g p (fun _ => true) φ ↔ truth .negative a g p (fun _ => true) φ := by
  decide +kernel

end FreeLogicTest.Exhaustive
