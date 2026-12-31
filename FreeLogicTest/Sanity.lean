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

end FreeLogicTest.Sanity
