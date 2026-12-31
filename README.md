# free-logic

[![CI](https://github.com/moenarch-research/free-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/free-logic/actions/workflows/ci.yml)

First-order logic with terms that may fail to denote, in Lean 4 on top of Mathlib’s model theory.

**[Tour with examples](https://moenarch-research.github.io/free-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/free-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FreeLogic.Syntax`](FreeLogic/Syntax.lean) | formulas over Mathlib’s signatures and terms, with the existence predicate `E!t`; substitution without capture |
| [`FreeLogic.Semantics`](FreeLogic/Semantics.lean) | inner and outer domain; positive and negative truth; when instantiation and generalisation hold; existence, identity, the empty inner domain; finite models are decidable |
| [`FreeLogic.Deduction`](FreeLogic/Deduction.lean) | natural deduction for both variants, soundness, derived laws, and what is not derivable |
| [`FreeLogic.Classical`](FreeLogic/Classical.lean) | agreement with Mathlib’s classical semantics when everything exists; free logic as classical logic with restricted quantifiers; negative in positive free logic |
| [`FreeLogic.Partial`](FreeLogic/Partial.lean) | structures with partial functions and a single domain, and why they give negative free logic |

For example:

```lean
theorem forall_holds_inst_iff {t : L.Term (Fin n)} :
    (∀ φ : Formula L (n + 1), φ.all.Holds S E v → (φ.inst t).Holds S E v) ↔ t.realize v ∈ E

theorem holds_univ_iff_realize [L.Structure M] (φ : Formula L n) (v : Fin n → M) :
    φ.Holds S Set.univ v ↔ φ.toClassical.Realize (default : Empty → M) v

theorem not_derivable_universalInstantiation (t : L.Term (Fin n)) :
    ∃ φ : Formula L (n + 1), ¬ Derivable S ∅ (φ.all.imp (φ.inst t))
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FreeLogic"
git = "https://github.com/moenarch-research/free-logic"
rev = "v0.1.0"
```

Then `import FreeLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Positive and negative free logic are covered. Neutral free logic, in which atomic formulas with empty terms have no truth value, and supervaluations are not. There are no definite descriptions.

In the negative variant an atomic formula is false if the value of one of its terms does not exist. That `f(t)` exists only if `t` does is a separate condition on the model, `Strict`. The soundness theorem for the negative system assumes it. Without it an atomic formula can be true although a term inside one of its terms is empty, which negative free logic excludes.

Free variables are treated like names: their values need not exist.

The deduction systems are proved sound. Completeness is not formalised.

## Related work

A search on GitHub for Lean projects on free logic, existence predicates, and inner and outer domains found no other formalisation. The file lists of [Foundation](https://github.com/FormalizedFormalLogic/Foundation), [CSLib](https://github.com/leanprover/cslib), [cslib-frontier](https://github.com/cslib-community/cslib-frontier), [linglib](https://github.com/linglib-community/linglib) and [formal-papers](https://github.com/google-deepmind/formal-papers) show no module on it either. Classical first-order logic is in Mathlib, and this library uses its signatures, terms and structures.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests also check a list of laws in all 128 models with two outer objects, one name, one predicate and one unary function.

## References

* K. Lambert, *Free Logic: Selected Essays* (2003)
* N. Gratzl, E. Pavlović and J. Nolt, *Free Logic*, Stanford Encyclopedia of Philosophy (2025)
* E. Bencivenga, *Free logics*, in: Handbook of Philosophical Logic, vol. III (1986)
* M. Beeson, *Foundations of Constructive Mathematics* (1985), on the logic of partial terms

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
