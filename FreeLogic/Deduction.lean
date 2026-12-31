/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FreeLogic.Semantics

/-!
# Natural deduction for positive and negative free logic

`Derivable S Γ φ` is derivability of `φ` from the premises `Γ` in the natural deduction system for
the variant `S`. The propositional rules are classical. The quantifier rules are guarded by
existence: to show `∀x φ` one may assume `E!x`, and to use `∀x φ` for `t` one has to show
`E!t`. The variants differ in the rules for atomic formulas:

* positive: `t = t` without premises;
* negative: `t = t` from `E!t`; existence of the terms of a true atomic formula; and existence of
  the arguments of a function whose value exists.

Main results:

* `Derivable.sound`: soundness for all models, with strict functions in the negative case.
* `derivable_denotes_iff_ex_equal`: `E!t ↔ ∃x (x = t)` is derivable.
* `not_derivable_universalInstantiation`, `not_derivable_existentialGeneralisation`: the unguarded
  classical rules are not derivable, for any term and any signature.
* `not_derivable_ex_denotes`: it is not derivable that something exists.
* `not_derivable_equal_self_negative`: `t = t` is not derivable in the negative system.

The usual axioms for quantifiers and existence are derived: `Derivable.all_imp`,
`Derivable.imp_all_lift`, `Derivable.all_denotes` and `derivable_guarded_universalInstantiation`.
Completeness is not proved here.

## References

* N. Gratzl, E. Pavlović and J. Nolt, *Free Logic*, Stanford Encyclopedia of Philosophy (2025)
* K. Lambert, *Free Logic: Selected Essays* (2003)
-/

@[expose] public section

namespace FreeLogic

open FirstOrder Language Formula

universe u v w

variable {L : Language.{u, v}} {n : ℕ}

/-- Natural deduction for the variant `S` of free logic. The premises are a set of formulas. -/
inductive Derivable (S : Variant) : {n : ℕ} → Set (Formula L n) → Formula L n → Prop
  /-- a premise -/
  | hyp {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} : φ ∈ Γ → Derivable S Γ φ
  /-- introduction of the implication -/
  | impI {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derivable S (insert φ Γ) ψ → Derivable S Γ (φ.imp ψ)
  /-- modus ponens -/
  | impE {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derivable S Γ (φ.imp ψ) → Derivable S Γ φ → Derivable S Γ ψ
  /-- classical reductio ad absurdum -/
  | raa {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} :
      Derivable S (insert φ.not Γ) falsum → Derivable S Γ φ
  /-- introduction of `∀`, with the additional premise that the new variable exists -/
  | allI {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L (n + 1)} :
      Derivable S (insert (denotes (.var (Fin.last n))) (lift '' Γ)) φ → Derivable S Γ φ.all
  /-- elimination of `∀` for a term that exists -/
  | allE {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L (n + 1)} (t : L.Term (Fin n)) :
      Derivable S Γ φ.all → Derivable S Γ (denotes t) → Derivable S Γ (φ.inst t)
  /-- identicals can be substituted for each other -/
  | subst {n : ℕ} {Γ : Set (Formula L n)} (φ : Formula L (n + 1)) {s t : L.Term (Fin n)} :
      Derivable S Γ (equal s t) → Derivable S Γ (φ.inst s) → Derivable S Γ (φ.inst t)
  /-- positive: self-identity of every term -/
  | reflPos {n : ℕ} {Γ : Set (Formula L n)} (t : L.Term (Fin n)) (hS : S = .positive) :
      Derivable S Γ (equal t t)
  /-- self-identity of a term that exists. In the positive variant this follows from
  `reflPos`. -/
  | refl {n : ℕ} {Γ : Set (Formula L n)} {t : L.Term (Fin n)} :
      Derivable S Γ (denotes t) → Derivable S Γ (equal t t)
  /-- negative: the terms of a true identity exist. For the right-hand term this follows with
  `subst`. -/
  | denotesOfEqual {n : ℕ} {Γ : Set (Formula L n)} {s t : L.Term (Fin n)} (hS : S = .negative) :
      Derivable S Γ (equal s t) → Derivable S Γ (denotes s)
  /-- negative: the terms of a true relational formula exist -/
  | denotesOfRel {n k : ℕ} {Γ : Set (Formula L n)} {R : L.Relations k}
      {ts : Fin k → L.Term (Fin n)} (hS : S = .negative) (i : Fin k) :
      Derivable S Γ (rel R ts) → Derivable S Γ (denotes (ts i))
  /-- negative: functions are strict -/
  | denotesOfFunc {n k : ℕ} {Γ : Set (Formula L n)} {f : L.Functions k}
      {ts : Fin k → L.Term (Fin n)} (hS : S = .negative) (i : Fin k) :
      Derivable S Γ (denotes (.func f ts)) → Derivable S Γ (denotes (ts i))

variable {S : Variant} {Γ Δ : Set (Formula L n)} {φ ψ : Formula L n}

/-- **Soundness.** In every model, where for negative free logic the functions have to be strict,
and under every assignment that makes the premises true, a derivable formula is true. The inner
domain may be empty, and terms and free variables may be empty. -/
theorem Derivable.sound (h : Derivable S Γ φ) {M : Type w} [L.Structure M] {E : Set M}
    (hE : S = .negative → Strict L E) {v : Fin n → M} (hΓ : ∀ ψ ∈ Γ, ψ.Holds S E v) :
    φ.Holds S E v := by
  induction h with
  | hyp h => exact hΓ _ h
  | impI _ ih => exact fun hφ => ih (Set.forall_mem_insert.mpr ⟨hφ, hΓ⟩)
  | impE _ _ ih₁ ih₂ => exact ih₁ hΓ (ih₂ hΓ)
  | raa _ ih => exact by_contra fun hφ => ih (Set.forall_mem_insert.mpr ⟨hφ, hΓ⟩)
  | allI _ ih =>
    intro x hx
    refine ih (Set.forall_mem_insert.mpr ⟨by simpa using hx, ?_⟩)
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (holds_lift ψ _ x).mpr (hΓ ψ hψ)
  | allE t _ _ ih₁ ih₂ => exact holds_inst_of_all (ih₁ hΓ) (ih₂ hΓ)
  | subst φ _ _ ih₁ ih₂ =>
    rw [holds_inst, ← (ih₁ hΓ).1, ← holds_inst]
    exact ih₂ hΓ
  | reflPos t hS => subst hS; exact holds_equal_self_positive t
  | refl _ ih => exact ⟨rfl, fun _ => ih hΓ, fun _ => ih hΓ⟩
  | denotesOfEqual hS _ ih => exact (ih hΓ).2.1 hS
  | denotesOfRel hS i _ ih => exact (ih hΓ).2 i hS
  | denotesOfFunc hS i _ ih => exact hE hS _ _ (ih hΓ) i

namespace Derivable

/-- More premises do no harm. -/
theorem mono (h : Derivable S Γ φ) (hΓ : Γ ⊆ Δ) : Derivable S Δ φ := by
  induction h with
  | hyp h => exact .hyp (hΓ h)
  | impI _ ih => exact .impI (ih (Set.insert_subset_insert hΓ))
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ hΓ) (ih₂ hΓ)
  | raa _ ih => exact .raa (ih (Set.insert_subset_insert hΓ))
  | allI _ ih => exact .allI (ih (Set.insert_subset_insert (Set.image_mono hΓ)))
  | allE t _ _ ih₁ ih₂ => exact .allE t (ih₁ hΓ) (ih₂ hΓ)
  | subst φ _ _ ih₁ ih₂ => exact .subst φ (ih₁ hΓ) (ih₂ hΓ)
  | reflPos t hS => exact .reflPos t hS
  | refl _ ih => exact .refl (ih hΓ)
  | denotesOfEqual hS _ ih => exact .denotesOfEqual hS (ih hΓ)
  | denotesOfRel hS i _ ih => exact .denotesOfRel hS i (ih hΓ)
  | denotesOfFunc hS i _ ih => exact .denotesOfFunc hS i (ih hΓ)

theorem weaken (h : Derivable S Γ φ) : Derivable S (insert ψ Γ) φ :=
  h.mono (Set.subset_insert ψ Γ)

/-- The premise that was added last. -/
theorem head : Derivable S (insert φ Γ) φ :=
  .hyp (Set.mem_insert φ Γ)

/-- From a contradiction anything follows. -/
theorem exfalso (h : Derivable S Γ falsum) : Derivable S Γ φ :=
  .raa h.weaken

theorem andI (h : Derivable S Γ φ) (h' : Derivable S Γ ψ) : Derivable S Γ (φ.and ψ) :=
  .impI (.impE (.impE head h.weaken) h'.weaken)

theorem andL (h : Derivable S Γ (φ.and ψ)) : Derivable S Γ φ :=
  .raa (.impE h.weaken (.impI (.exfalso (.impE (weaken head) head))))

theorem andR (h : Derivable S Γ (φ.and ψ)) : Derivable S Γ ψ :=
  .raa (.impE h.weaken (.impI (weaken head)))

theorem iffI (h : Derivable S (insert φ Γ) ψ) (h' : Derivable S (insert ψ Γ) φ) :
    Derivable S Γ (φ.iff ψ) :=
  andI (.impI h) (.impI h')

/-- **Guarded existential generalisation**: from `φ(t)` and `E!t` infer `∃x φ`. -/
theorem exI {φ : Formula L (n + 1)} (t : L.Term (Fin n)) (h : Derivable S Γ (φ.inst t))
    (ht : Derivable S Γ (denotes t)) : Derivable S Γ φ.ex :=
  .impI (.impE (.allE t head ht.weaken) h.weaken)

/-- Elimination of `∃`: the new variable may be assumed to exist. -/
theorem exE {φ : Formula L (n + 1)} (h : Derivable S Γ φ.ex)
    (h' : Derivable S (insert φ (insert (denotes (.var (Fin.last n))) (lift '' Γ))) ψ.lift) :
    Derivable S Γ ψ := by
  refine .raa (.impE h.weaken (.allI (.impI (.impE (φ := ψ.lift) ?_ (h'.mono ?_)))))
  · exact .hyp (.inr (.inr ⟨ψ.not, Set.mem_insert _ _, rfl⟩))
  · exact Set.insert_subset_insert (Set.insert_subset_insert
      (Set.image_mono (Set.subset_insert _ _)))

/-- Identity is symmetric. -/
theorem equal_symm {s t : L.Term (Fin n)} (h : Derivable S Γ (equal s t))
    (hs : Derivable S Γ (equal s s)) : Derivable S Γ (equal t s) := by
  have key (r : L.Term (Fin n)) :
      (equal (.var (Fin.last n)) (s.relabel Fin.castSucc)).inst r = equal r s := by
    simp only [inst, Formula.subst, Term.subst, Fin.snoc_last, relabel_castSucc_subst]
  rw [← key t]
  exact .subst _ h (by rwa [key s])

/-- A universal premise can be used for a new variable that is assumed to exist. -/
theorem of_all_mem {φ : Formula L (n + 1)} (h : φ.all ∈ Γ) :
    Derivable S (insert (denotes (.var (Fin.last n))) (lift '' Γ)) φ := by
  have := Derivable.allE (S := S) (.var (Fin.last n))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_image_of_mem lift h))) .head
  rwa [inst_subst_liftSubst] at this

/-- `∀x (φ → ψ) → (∀x φ → ∀x ψ)`. -/
theorem all_imp (φ ψ : Formula L (n + 1)) :
    Derivable S Γ ((φ.imp ψ).all.imp (φ.all.imp ψ.all)) :=
  .impI (.impI (.allI (.impE (of_all_mem (.inr (.inl rfl))) (of_all_mem (.inl rfl)))))

/-- `φ → ∀x φ`, where `x` does not occur in `φ`. -/
theorem imp_all_lift (φ : Formula L n) : Derivable S Γ (φ.imp φ.lift.all) :=
  .impI (.allI (.hyp (.inr ⟨φ, Set.mem_insert φ Γ, rfl⟩)))

/-- Everything that is quantified over exists. -/
theorem all_denotes : Derivable S Γ (denotes (.var (Fin.last n))).all :=
  .allI head

end Derivable

/-- **Existence can be defined**: `E!t ↔ ∃x (x = t)` is derivable in both variants. -/
theorem derivable_denotes_iff_ex_equal (t : L.Term (Fin n)) : Derivable S Γ
    ((denotes t).iff (equal (.var (Fin.last n)) (t.relabel Fin.castSucc)).ex) := by
  refine .iffI (.exI t ?_ .head) (.exE .head ?_)
  · have e : (equal (.var (Fin.last n)) (t.relabel Fin.castSucc)).inst t = equal t t := by
      simp only [inst, Formula.subst, Term.subst, Fin.snoc_last, relabel_castSucc_subst]
    exact e ▸ .refl .head
  · have e : (denotes t).lift = denotes (t.relabel Fin.castSucc) := by
      simp only [lift, Formula.subst, subst_var_comp]
    have key (r : L.Term (Fin (n + 1))) :
        (denotes (.var (Fin.last (n + 1)))).inst r = denotes r := by
      simp only [inst, Formula.subst, Term.subst, Fin.snoc_last]
    rw [e]
    refine (key _).subst (motive := Derivable S _) (.subst _ .head ?_)
    rw [key]
    exact .weaken .head

/-- **Guarded universal instantiation** is derivable as a formula. -/
theorem derivable_guarded_universalInstantiation (φ : Formula L (n + 1)) (t : L.Term (Fin n)) :
    Derivable S Γ (φ.all.imp ((denotes t).imp (φ.inst t))) :=
  .impI (.impI (.allE t (.weaken .head) .head))

/-- Self-identity of every term is derivable in the positive system. -/
theorem derivable_equal_self_positive (t : L.Term (Fin n)) :
    Derivable .positive Γ (equal t t) :=
  .reflPos t rfl

/-- In the negative system self-identity says the same as existence. -/
theorem derivable_equal_self_iff_denotes_negative (t : L.Term (Fin n)) :
    Derivable .negative Γ ((equal t t).iff (denotes t)) :=
  .iffI (.denotesOfEqual rfl .head) (.refl .head)

/-! ### What is not derivable

The countermodel has one element, which does not exist. -/

/-- The structure with one element in which all relations hold or all relations fail. -/
@[implicit_reducible]
def pointStructure (L : Language.{u, v}) (b : Prop) : L.Structure Unit where
  funMap _ _ := ()
  RelMap _ _ := b

/-- What is derivable is true in the model where nothing exists. -/
theorem Derivable.holds_point (h : Derivable S ∅ φ) (b : Prop) :
    letI := pointStructure L b
    φ.Holds S (∅ : Set Unit) fun _ => () :=
  letI := pointStructure L b
  h.sound (fun _ _ _ _ h => (Set.notMem_empty _ h).elim) (by simp)

/-- **Consistency.** -/
theorem not_derivable_falsum : ¬ Derivable S (∅ : Set (Formula L n)) falsum :=
  fun h => h.holds_point True

/-- **Universal instantiation fails** for every term `t`: some formula `∀x φ → φ(t)` is not derivable.
The proof uses `∀x E!x → E!t`. -/
theorem not_derivable_universalInstantiation (t : L.Term (Fin n)) :
    ∃ φ : Formula L (n + 1), ¬ Derivable S ∅ (φ.all.imp (φ.inst t)) :=
  letI := pointStructure L True
  ⟨denotes (.var (Fin.last n)), fun h =>
    ((holds_inst _ t _).mp (h.holds_point True fun _ hx => hx.elim) : _ ∈ (∅ : Set Unit)).elim⟩

/-- **Existential generalisation fails** for every term `t`: some formula `φ(t) → ∃x φ` is not
derivable. The proof uses `¬E!t → ∃x ¬E!x`. -/
theorem not_derivable_existentialGeneralisation (t : L.Term (Fin n)) :
    ∃ φ : Formula L (n + 1), ¬ Derivable S ∅ ((φ.inst t).imp φ.ex) :=
  letI := pointStructure L True
  ⟨(denotes (.var (Fin.last n))).not, fun h =>
    not_holds_ex_of_empty _ (h.holds_point True ((holds_inst _ t _).mpr id))⟩

/-- **Nothing need exist**: `∃x E!x` is not derivable. -/
theorem not_derivable_ex_denotes :
    ¬ Derivable S (∅ : Set (Formula L n)) (denotes (.var (Fin.last n))).ex := fun h =>
  letI := pointStructure L True
  not_holds_ex_of_empty _ (h.holds_point True)

/-- Existence is not derivable for any term. -/
theorem not_derivable_denotes (t : L.Term (Fin n)) : ¬ Derivable S ∅ (denotes t) := fun h =>
  (h.holds_point True : _ ∈ (∅ : Set Unit)).elim

/-- Self-identity is not derivable for any term in the negative system. -/
theorem not_derivable_equal_self_negative (t : L.Term (Fin n)) :
    ¬ Derivable .negative ∅ (equal t t) := fun h =>
  ((h.holds_point True).2.1 rfl).elim

/-- In the positive system a relational formula does not imply that its terms exist. -/
theorem not_derivable_denotes_of_rel_positive {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (Fin n)) (i : Fin k) :
    ¬ Derivable .positive ∅ ((rel R ts).imp (denotes (ts i))) := fun h =>
  letI := pointStructure L True
  (h.holds_point True (holds_rel_positive.mpr trivial) : _ ∈ (∅ : Set Unit)).elim

end FreeLogic
