/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FreeLogic.Semantics

/-!
# Partial structures

Negative free logic can be given a semantics with a single domain, in which function symbols are
interpreted by partial functions. There is no outer domain: an empty term has no value. As in
Beeson's logic of partial terms, variables always have a value. Unlike there, a constant may have
none.

* `PartialStructure L D`: partial functions and relations on a domain `D`.
* `PartialStructure.Holds`: truth of a formula, where an atomic formula is false if one of its terms
  has no value.
* `PartialStructure.holds_iff`: this is negative free logic in the model with the outer domain
  `Option D`, in which one additional object stands for all missing values.
* `PartialStructure.ofInner`, `PartialStructure.holds_ofInner_iff`: conversely, a model with strict
  functions has the same true formulas in negative free logic as the partial structure on its inner
  domain. So negative free logic says nothing about what the outer objects are.

## References

* M. Beeson, *Foundations of Constructive Mathematics* (1985), on the logic of partial
  terms
* N. Gratzl, E. Pavlović and J. Nolt, *Free Logic*, Stanford Encyclopedia of Philosophy (2025)
-/

@[expose] public section

namespace FreeLogic

open FirstOrder Language Formula

universe u v w

variable {L : Language.{u, v}} {D : Type w} {n : ℕ}

/-- A domain `D` with a partial function for every function symbol and a relation for every relation
symbol. -/
structure PartialStructure (L : Language.{u, v}) (D : Type w) where
  /-- the partial functions; `none` means that there is no value -/
  func : ∀ {k : ℕ}, L.Functions k → (Fin k → D) → Option D
  /-- the relations -/
  Rel : ∀ {k : ℕ}, L.Relations k → (Fin k → D) → Prop

namespace PartialStructure

instance : Inhabited (PartialStructure L D) := ⟨⟨fun _ _ => none, fun _ _ => False⟩⟩

variable (P : PartialStructure L D)

/-- `P.Value v t d`: the term `t` has the value `d` when the free variables have the values `v`. A
compound term has a value only if all its arguments have one. -/
def Value (v : Fin n → D) : L.Term (Fin n) → D → Prop
  | .var i, d => v i = d
  | .func f ts, d => ∃ ds : Fin _ → D, (∀ i, Value v (ts i) (ds i)) ∧ P.func f ds = some d

/-- Truth of a formula in a partial structure. The quantifiers range over the whole domain. -/
def Holds : {n : ℕ} → Formula L n → (Fin n → D) → Prop
  | _, falsum, _ => False
  | _, equal s t, v => ∃ d, P.Value v s d ∧ P.Value v t d
  | _, rel R ts, v => ∃ ds : Fin _ → D, (∀ i, P.Value v (ts i) (ds i)) ∧ P.Rel R ds
  | _, denotes t, v => ∃ d, P.Value v t d
  | _, imp φ ψ, v => Holds φ v → Holds ψ v
  | _, all φ, v => ∀ d : D, Holds φ (Fin.snoc v d)

/-- A term has at most one value. -/
theorem Value.unique {v : Fin n → D} {t : L.Term (Fin n)} {d d' : D} (h : P.Value v t d)
    (h' : P.Value v t d') : d = d' := by
  induction t generalizing d d' with
  | var i => exact Eq.trans (Eq.symm h) h'
  | func f ts ih =>
    obtain ⟨ds, hds, hd⟩ := h
    obtain ⟨ds', hds', hd'⟩ := h'
    obtain rfl : ds = ds' := funext fun i => ih i (hds i) (hds' i)
    exact Option.some.inj (hd.symm.trans hd')

section Comparison

variable {M : Type*} [L.Structure M] {E : Set M}

/-- `P` describes what happens in the model with inner domain `E`: the embedding `e` maps the domain
of `P` onto `E`, and functions and relations agree on it. -/
structure Describes (e : D → M) (E : Set M) : Prop where
  /-- different elements stay different -/
  injective : Function.Injective e
  /-- the image is the inner domain -/
  range_eq : Set.range e = E
  /-- a function has the value `d` in `P` iff it has the value `e d` in the model -/
  func_iff : ∀ {k : ℕ} (f : L.Functions k) (ds : Fin k → D) (d : D),
    P.func f ds = some d ↔ Structure.funMap f (fun i => e (ds i)) = e d
  /-- the relations agree -/
  rel_iff : ∀ {k : ℕ} (R : L.Relations k) (ds : Fin k → D),
    P.Rel R ds ↔ Structure.RelMap R fun i => e (ds i)

variable {P} {e : D → M}

/-- If `P` describes a model with strict functions, a term has the value `d` in `P` iff it has the
value `e d` in the model. -/
theorem Describes.value_iff (h : P.Describes e E) (hE : Strict L E) {v : Fin n → D}
    {t : L.Term (Fin n)} {d : D} : P.Value v t d ↔ t.realize (fun i => e (v i)) = e d := by
  induction t generalizing d with
  | var i => exact h.injective.eq_iff.symm
  | func f ts ih =>
    constructor
    · rintro ⟨ds, hds, hd⟩
      rw [Term.realize_func, ← (h.func_iff f ds d).mp hd]
      exact congrArg _ (funext fun i => (ih i).mp (hds i))
    · intro hd
      rw [Term.realize_func] at hd
      have hex : ∀ i, ∃ d', e d' = (ts i).realize fun i => e (v i) := fun i => by
        have := hE f _ (hd ▸ h.range_eq ▸ Set.mem_range_self d) i
        rwa [← h.range_eq] at this
      choose ds hds using hex
      refine ⟨ds, fun i => (ih i).mpr (hds i).symm, (h.func_iff f ds d).mpr ?_⟩
      simpa only [hds] using hd

/-- If `P` describes a model with strict functions, then the same formulas are true in `P` and, in
the negative variant, in the model. -/
theorem Describes.holds_iff (h : P.Describes e E) (hE : Strict L E) (φ : Formula L n)
    (v : Fin n → D) : P.Holds φ v ↔ φ.Holds .negative E fun i => e (v i) := by
  have hmem {x : M} : x ∈ E ↔ ∃ d, x = e d := by
    rw [← h.range_eq]; exact exists_congr fun _ => eq_comm
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    rw [holds_equal_negative, PartialStructure.Holds]
    simp only [h.value_iff hE]
    constructor
    · rintro ⟨d, hs, ht⟩
      exact ⟨hs.trans ht.symm, hmem.mpr ⟨d, hs⟩⟩
    · rintro ⟨hst, hs⟩
      obtain ⟨d, hd⟩ := hmem.mp hs
      exact ⟨d, hd, hst ▸ hd⟩
  | rel R ts =>
    rw [holds_rel_negative, PartialStructure.Holds]
    simp only [h.value_iff hE, h.rel_iff]
    constructor
    · rintro ⟨ds, hds, hR⟩
      exact ⟨by simpa only [hds] using hR, fun i => hmem.mpr ⟨_, hds i⟩⟩
    · rintro ⟨hR, hts⟩
      choose ds hds using fun i => hmem.mp (hts i)
      exact ⟨ds, hds, by simpa only [hds] using hR⟩
  | denotes t =>
    rw [holds_denotes, PartialStructure.Holds, hmem]
    simp only [h.value_iff hE]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | all φ ih =>
    have hsnoc (d : D) : (fun i => e ((Fin.snoc v d : Fin _ → D) i)) =
        (Fin.snoc (fun i => e (v i)) (e d) : Fin _ → M) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [holds_all, PartialStructure.Holds]
    simp only [ih, hsnoc]
    exact ⟨fun h x hx => let ⟨d, hd⟩ := hmem.mp hx; hd ▸ h d,
      fun h d => h _ (hmem.mpr ⟨d, rfl⟩)⟩

end Comparison

/-! ### From a partial structure to a model -/

open Classical in
/-- The model with the outer domain `Option D`: where a function has no value, or where an argument
is missing, the value is the additional object `none`. The relations hold only of elements
of `D`. -/
@[implicit_reducible]
noncomputable def toStructure : L.Structure (Option D) where
  funMap f xs := if h : ∃ ds, xs = fun i => some (ds i) then P.func f h.choose else none
  RelMap R xs := ∃ ds, (xs = fun i => some (ds i)) ∧ P.Rel R ds

open Classical in
theorem funMap_some {k : ℕ} (f : L.Functions k) (ds : Fin k → D) :
    P.toStructure.funMap f (fun i => some (ds i)) = P.func f ds := by
  have h : ∃ ds' : Fin k → D, (fun i => some (ds i)) = fun i => some (ds' i) := ⟨ds, rfl⟩
  have e : h.choose = ds := funext fun i => (Option.some.inj (congrFun h.choose_spec i)).symm
  change dite _ _ _ = _
  rw [dite_eq_left h, e]

open Classical in
/-- In the model with the outer domain `Option D` the functions are strict. -/
theorem strict_toStructure :
    letI := P.toStructure
    Strict L (Set.range (some : D → Option D)) := by
  intro k f xs h i
  by_cases hx : ∃ ds : Fin k → D, xs = fun i => some (ds i)
  · obtain ⟨ds, rfl⟩ := hx
    exact ⟨ds i, rfl⟩
  · obtain ⟨d, hd⟩ := h
    change some d = dite _ _ _ at hd
    rw [dite_eq_right hx] at hd
    cases hd

/-- A partial structure describes the model with one additional object. -/
theorem describes_toStructure :
    letI := P.toStructure
    P.Describes some (Set.range (some : D → Option D)) := by
  let := P.toStructure
  refine ⟨Option.some_injective D, rfl, fun f ds d => ?_, fun R ds => ?_⟩
  · rw [P.funMap_some]
  · refine ⟨fun h => ⟨ds, rfl, h⟩, fun ⟨ds', h, h'⟩ => ?_⟩
    obtain rfl : ds = ds' := funext fun i => Option.some.inj (congrFun h i)
    exact h'

/-- **Partial functions and one additional object.** Truth in a partial structure is truth in
negative free logic in the model with the outer domain `Option D`, whose inner domain is `D`. -/
theorem holds_iff (φ : Formula L n) (v : Fin n → D) :
    letI := P.toStructure
    P.Holds φ v ↔ φ.Holds .negative (Set.range (some : D → Option D)) fun i => some (v i) :=
  let := P.toStructure
  P.describes_toStructure.holds_iff P.strict_toStructure φ v

/-! ### From a model to a partial structure -/

open Classical in
/-- The partial structure on the inner domain of a model. -/
noncomputable def ofInner {M : Type*} [L.Structure M] (E : Set M) : PartialStructure L E where
  func f ds :=
    if h : Structure.funMap f (fun i => (ds i : M)) ∈ E then some ⟨_, h⟩ else none
  Rel R ds := Structure.RelMap R fun i => (ds i : M)

/-- **Negative free logic is about what exists.** In a model with strict functions, truth in the
negative variant is truth in the partial structure on the inner domain. -/
theorem holds_ofInner_iff {M : Type*} [L.Structure M] {E : Set M} (hE : Strict L E)
    (φ : Formula L n) (v : Fin n → E) :
    (ofInner (L := L) E).Holds φ v ↔ φ.Holds .negative E fun i => (v i : M) := by
  refine Describes.holds_iff ⟨Subtype.val_injective, Subtype.range_val, fun f ds d => ?_,
    fun _ _ => Iff.rfl⟩ hE φ v
  unfold ofInner
  dsimp only
  split_ifs with h
  · rw [Option.some.injEq, Subtype.ext_iff]
  · exact iff_of_false (fun h => nomatch h) fun h' => h (h' ▸ d.2)

end PartialStructure

end FreeLogic
