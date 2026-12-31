/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FreeLogic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.DeriveFintype

/-!
# The planet that was not there

In 1846 the astronomer Le Verrier calculated from irregularities in the orbit of Uranus where an
unknown planet should be. It was found there: Neptune. Later he explained an irregularity in the
orbit of Mercury in the same way, by a planet that is even closer to the sun. It was called Vulcan.
Astronomers looked for it for decades. There is no such planet.

“Vulcan does not exist” is a sensible sentence, and it is true. The usual logic of “all” and
“some”, called **first-order logic**, has trouble with it. There every name must stand for one of
the things that “all” and “some” speak about. So it is a law that there is something which is
Vulcan. **Free logic** is free of this assumption. A name may be empty.
-/

namespace FreeLogicTest.Tour

open FreeLogic FreeLogic.Formula
open FirstOrder (Language)
open FirstOrder.Language (Structure)

/-!
# Names may point outside

A model of free logic has two domains, one inside the other. Every name stands for something in the
**outer domain**. The **inner domain** contains what exists. The words “all” and “some” speak only
about the inner domain.

![Mercury and Neptune lie in the inner domain, Vulcan only in the outer one](docs/domains.svg)

One need not believe that there really are things that do not exist. The outer domain is a means to
keep track of names. Here is the model in Lean. The language has three names and one predicate.
-/

inductive Name : ℕ → Type
  | mercury : Name 0
  | neptune : Name 0
  | vulcan : Name 0

inductive Pred : ℕ → Type
  | nearer : Pred 1

/-- The number in `Name 0` and `Pred 1` is the number of arguments. -/
def Sky : Language := ⟨Name, Pred⟩

inductive Body | mercury | neptune | vulcan
  deriving DecidableEq, Fintype

/-- What the symbols mean. Only Vulcan is said to be nearer to the sun than Mercury. -/
instance : Sky.Structure Body where
  funMap | Name.mercury, _ => .mercury
         | Name.neptune, _ => .neptune
         | Name.vulcan, _ => .vulcan
  RelMap | Pred.nearer, xs => xs 0 = .vulcan

/-- The inner domain. -/
abbrev Existing : Set Body := {.mercury, .neptune}

instance : (k : ℕ) → (R : Sky.Relations k) → (xs : Fin k → Body) →
    Decidable (Structure.RelMap R xs)
  | _, Pred.nearer, xs => inferInstanceAs (Decidable (xs 0 = .vulcan))

def neptune : Sky.Term (Fin 0) := .func Name.neptune Fin.elim0

def vulcan : Sky.Term (Fin 0) := .func Name.vulcan Fin.elim0

/-- “`t` is nearer to the sun than Mercury.” -/
def nearer {n : ℕ} (t : Sky.Term (Fin n)) : Formula Sky n :=
  .rel Pred.nearer fun _ => t

/-- Truth of a sentence in the model. The two variants are explained below. -/
abbrev TrueHere (S : Variant) (φ : Formula Sky 0) : Prop :=
  φ.Holds S Existing Fin.elim0

/-!
The formula `denotes t` says that `t` exists. It is usually written `E!t`. In a finite model like
this one, Lean can decide whether a sentence is true.
-/

example : ∀ S ∈ [Variant.positive, .negative],
    TrueHere S (denotes neptune) ∧ TrueHere S (denotes vulcan).not := by decide

/-!
# What holds of everything need not hold of Vulcan

Nothing is nearer to the sun than Mercury. But according to the story Vulcan is. So a step that
looks harmless leads from truth to falsehood: from “everything is so” to “Vulcan is so”. In the
formula, `.var 0` is the variable that `all` binds.
-/

example : TrueHere .positive (nearer (.var 0)).not.all ∧
    ¬ TrueHere .positive (nearer vulcan).not := by decide

/-!
For Neptune the step is correct, because Neptune exists. This is no accident. Take any model and
any term `t`, that is, a name or an expression built from names, variables and functions. The step
from “all” to `t` is correct for all formulas exactly if the value of `t` exists.
-/

example {L : Language} {M : Type} [L.Structure M] {n : ℕ} {S : Variant} {E : Set M}
    {v : Fin n → M} {t : L.Term (Fin n)} :
    (∀ φ : Formula L (n + 1), φ.all.Holds S E v → (φ.inst t).Holds S E v) ↔
      t.realize v ∈ E := forall_holds_inst_iff

/-!
Here `v` gives the variables their values, `E` is the inner domain, and `φ.inst t` is the formula
`φ` with `t` in the place of the variable. The same condition decides when one may go from “`t` is
so” to “something is so” (`forall_holds_ex_iff`).

Existence is not a mysterious extra property. It can be expressed by “some” and “is identical
with”: Neptune exists, because something is Neptune (`holds_denotes_iff_ex_equal`).

# Is Vulcan Vulcan?

What about simple statements with an empty name? Is Vulcan identical with Vulcan? Is it nearer to
the sun than Mercury? There are different schools:

| | **positive** | **negative** |
| --- | --- | --- |
| Vulcan is Vulcan | true | false |
| Vulcan is nearer to the sun | true | false |
| Vulcan does not exist | true | true |
| Neptune is Neptune | true | true |

Positive free logic lets such statements be true, as in a story. Negative free logic says that a
simple statement about nothing is false.
-/

example :
    TrueHere .positive (equal vulcan vulcan) ∧ TrueHere .positive (nearer vulcan) ∧
    ¬ TrueHere .negative (equal vulcan vulcan) ∧
    ¬ TrueHere .negative (nearer vulcan) ∧
    TrueHere .negative (equal neptune neptune) := by decide

/-!
In negative free logic “`t` is `t`” says just that `t` exists. A third school, neutral free logic,
gives such statements no truth value. The library does not treat it.

# One divided by zero

Empty names are not only for astronomers and poets. In mathematics `1 / 0` has no value. Lean makes
all functions total, so there `1 / 0` is something, by convention `0`:
-/

example : (1 : ℚ) / 0 = 0 := div_zero 1

/-!
With negative free logic one can do without the convention. A `PartialStructure` has only one
domain, and its functions may have no value, written `none`.
-/

inductive Symbol : ℕ → Type
  | div : Symbol 2

def Division : Language := ⟨Symbol, fun _ => Empty⟩

/-- Division of rational numbers, without a value if the divisor is 0. -/
def rationals : PartialStructure Division ℚ where
  func | Symbol.div, xs => if xs 1 = 0 then none else some (xs 0 / xs 1)
  Rel R := R.elim

/-- The term `x / y`, where `x` is variable 0 and `y` is variable 1. -/
def quotient : Division.Term (Fin 2) := .func Symbol.div ![.var 0, .var 1]

/-- “`1 / 0` exists” is false, and so is “`1 / 0 = 1 / 0`”. -/
example : ¬ rationals.Holds (denotes quotient) ![1, 0] ∧
    ¬ rationals.Holds (equal quotient quotient) ![1, 0] := by
  have none (d : ℚ) : ¬ rationals.Value ![1, 0] quotient d := by
    rintro ⟨ds, args, h⟩
    have : (0 : ℚ) = ds 1 := args 1
    simp [rationals, ← this] at h
  exact ⟨fun ⟨d, h⟩ => none d h, fun ⟨d, h, _⟩ => none d h⟩

/-!
The two pictures fit together. Add one object to the domain that stands for all missing values. Then
truth in the partial structure is truth in negative free logic, with the old domain as the inner
one.
-/

example {L : Language} {D : Type} {n : ℕ} (P : PartialStructure L D)
    (φ : Formula L n) (v : Fin n → D) :
    letI := P.toStructure
    P.Holds φ v ↔
      φ.Holds .negative (Set.range (some : D → Option D)) fun i => some (v i) :=
  P.holds_iff φ v

/-!
# A logic for an empty world

The library also has rules of proof for the positive and for the negative variant. The step from
“all” to `t` needs a second premise: that `t` exists. The rules are proved to be sound, which means
that they lead only from true premises to true conclusions (`Derivable.sound`). For the negative
variant this assumes that a function has an existing value only for existing arguments. The
converse, that every valid conclusion has a proof, is not proved in the library.

Ordinary first-order logic proves that there is at least one thing. Is that a matter of logic? In
free logic it is not. No proof shows that something exists.
-/

example {L : Language} {n : ℕ} {S : Variant} :
    ¬ Derivable S (∅ : Set (Formula L n)) (denotes (.var (Fin.last n))).ex :=
  not_derivable_ex_denotes

/-!
And nothing of ordinary logic is lost. If everything in the outer domain exists, both variants
agree with the usual semantics, here the one of Mathlib, Lean’s library of mathematics.
-/

example {L : Language} {M : Type} [L.Structure M] {n : ℕ} {S : Variant}
    (φ : Formula L n) (v : Fin n → M) :
    φ.Holds S Set.univ v ↔ φ.toClassical.Realize (default : Empty → M) v :=
  holds_univ_iff_realize φ v

end FreeLogicTest.Tour
