/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FreeLogic
import Mathlib.Algebra.Field.Rat

/-! Worked examples: Pegasus, division by zero, and derivations. -/

namespace FreeLogicTest

open FreeLogic FreeLogic.Formula
open FirstOrder (Language)
open FirstOrder.Language (Structure)

/-! ### Pegasus and Bucephalus -/

/-- Two names. -/
inductive Name : ℕ → Type
  | pegasus : Name 0
  | bucephalus : Name 0

/-- Two predicates. -/
inductive Pred : ℕ → Type
  | horse : Pred 1
  | winged : Pred 1

/-- The signature with the names and the predicates. -/
def Horses : Language := ⟨Name, Pred⟩

/-- Bucephalus, who existed, and Pegasus, who did not. -/
inductive Thing
  | bucephalus | pegasus
  deriving DecidableEq

instance : Fintype Thing := ⟨{.bucephalus, .pegasus}, fun x => by cases x <;> decide⟩

/-- Both are called horses in the stories; only Pegasus has wings. -/
instance : Horses.Structure Thing where
  funMap | Name.pegasus, _ => .pegasus | Name.bucephalus, _ => .bucephalus
  RelMap | Pred.horse, _ => True | Pred.winged, xs => xs 0 = .pegasus

instance : (k : ℕ) → (R : Horses.Relations k) → (xs : Fin k → Thing) →
    Decidable (Structure.RelMap R xs)
  | _, Pred.horse, _ => .isTrue trivial
  | _, Pred.winged, xs => inferInstanceAs (Decidable (xs 0 = .pegasus))

/-- Only Bucephalus exists. -/
abbrev Real : Set Thing := {.bucephalus}

/-- The name "Pegasus" as a term. -/
def pegasus {n : ℕ} : Horses.Term (Fin n) := .func Name.pegasus Fin.elim0

/-- The name "Bucephalus" as a term. -/
def bucephalus {n : ℕ} : Horses.Term (Fin n) := .func Name.bucephalus Fin.elim0

/-- The formula "`t` is a horse". -/
def horse {n : ℕ} (t : Horses.Term (Fin n)) : Formula Horses n := rel Pred.horse fun _ => t

/-- The formula "`t` has wings". -/
def winged {n : ℕ} (t : Horses.Term (Fin n)) : Formula Horses n := rel Pred.winged fun _ => t

/-- Truth of a sentence in the model. -/
abbrev True' (S : Variant) (φ : Formula Horses 0) : Prop := φ.Holds S Real Fin.elim0

/-- Pegasus does not exist, and Bucephalus does. -/
example (S : Variant) : ¬ True' S (denotes pegasus) ∧ True' S (denotes bucephalus) := by
  cases S <;> decide

/-- In positive free logic Pegasus has wings; in negative free logic that is false. -/
example : True' .positive (winged pegasus) ∧ ¬ True' .negative (winged pegasus) := by decide

/-- In positive free logic Pegasus is Pegasus; in negative free logic that is false. -/
example : True' .positive (equal pegasus pegasus) ∧ ¬ True' .negative (equal pegasus pegasus) := by
  decide

/-- In both variants Bucephalus is Bucephalus. -/
example (S : Variant) : True' S (equal bucephalus bucephalus) := by cases S <;> decide

/-- Universal instantiation fails: nothing has wings, but Pegasus does. -/
example : True' .positive (winged (.var 0)).not.all ∧ ¬ True' .positive (winged pegasus).not := by
  decide

/-- Existential generalisation fails: Pegasus is a winged horse, but there is none. -/
example : True' .positive ((horse pegasus).and (winged pegasus)) ∧
    ¬ True' .positive ((horse (.var 0)).and (winged (.var 0))).ex := by
  decide

/-- With the guard they hold: Bucephalus exists and has no wings, so something has none. -/
example (S : Variant) : True' S (winged (.var 0)).not.ex :=
  holds_ex_of_inst (t := bucephalus) (by cases S <;> decide) (by cases S <;> decide)

/-! ### Division -/

/-- One binary function symbol. -/
inductive DivSymbol : ℕ → Type
  | div : DivSymbol 2

/-- The signature with division as the only symbol. -/
def Division : Language := ⟨DivSymbol, fun _ => Empty⟩

/-- Division on the rational numbers, undefined for the divisor `0`. -/
def rationals : PartialStructure Division ℚ where
  func | DivSymbol.div, xs => if xs 1 = 0 then none else some (xs 0 / xs 1)
  Rel R := R.elim

/-- The term `s / t`. -/
def quotient {n : ℕ} (s t : Division.Term (Fin n)) : Division.Term (Fin n) :=
  .func DivSymbol.div ![s, t]

theorem value_quotient {x y d : ℚ} :
    rationals.Value ![x, y] (quotient (.var 0) (.var 1)) d ↔ y ≠ 0 ∧ x / y = d := by
  constructor
  · rintro ⟨ds, hds, hd⟩
    have h0 : x = ds 0 := hds 0
    have h1 : y = ds 1 := hds 1
    change (if ds 1 = 0 then none else some (ds 0 / ds 1)) = some d at hd
    split_ifs at hd with h
    exact ⟨h1 ▸ h, by rw [h0, h1]; exact Option.some.inj hd⟩
  · rintro ⟨hy, rfl⟩
    refine ⟨![x, y], fun i => ?_, ?_⟩
    · exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
    · change (if y = 0 then none else some (x / y)) = _
      rw [ite_eq_right hy]

/-- `x / y` exists iff `y` is not zero. -/
theorem denotes_quotient_iff (x y : ℚ) :
    rationals.Holds (denotes (quotient (.var 0) (.var 1))) ![x, y] ↔ y ≠ 0 :=
  ⟨fun ⟨_, h⟩ => (value_quotient.mp h).1, fun h => ⟨_, value_quotient.mpr ⟨h, rfl⟩⟩⟩

/-- `1 / 0 = 1 / 0` is false. -/
example : ¬ rationals.Holds
    (equal (quotient (.var 0) (.var 1)) (quotient (.var 0) (.var 1))) ![1, 0] :=
  fun ⟨_, h, _⟩ => (value_quotient.mp h).1 rfl

/-- The same in negative free logic with one additional object for the missing values. -/
example : letI := rationals.toStructure
    ¬ (equal (quotient (.var 0) (.var 1)) (quotient (.var 0) (.var 1))).Holds .negative
      (Set.range (some : ℚ → Option ℚ)) fun i => some ((![1, 0] : Fin 2 → ℚ) i) := by
  rw [← rationals.holds_iff]
  exact fun ⟨_, h, _⟩ => (value_quotient.mp h).1 rfl

/-! ### Derivations -/

variable {L : Language} {n : ℕ} {S : Variant} (φ ψ : Formula L (n + 1))

/-- `∃x φ ⊢ ∃x (φ ∨ ψ)`. -/
example : Derivable S {φ.ex} (φ.or ψ).ex := by
  refine .exE (.hyp rfl) (.impI (.impE (φ := φ.or ψ) ?_ ?_))
  · exact (Derivable.of_all_mem (φ := (φ.or ψ).not)
      (Γ := insert (φ.or ψ).not.all {φ.ex}) (.inl rfl)).mono (by
        rintro _ (rfl | ⟨χ, hχ | hχ, rfl⟩)
        · exact .inr (.inr (.inl rfl))
        · exact .inl (by rw [hχ]; rfl)
        · exact .inr (.inr (.inr ⟨χ, hχ, rfl⟩)))
  · exact .impI (.exfalso (.impE .head (.hyp (.inr (.inr (.inl rfl))))))

/-- `∀x φ, E!t ⊢ φ(t)`, and in a model where everything exists this is the classical rule. -/
example (t : L.Term (Fin n)) : Derivable S ({φ.all, denotes t} : Set (Formula L n)) (φ.inst t) :=
  .allE t (.hyp (.inl rfl)) (.hyp (.inr rfl))

end FreeLogicTest
