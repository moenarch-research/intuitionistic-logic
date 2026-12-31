/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Insert

/-!
# Formulas of propositional logic

Formulas are built from atoms and falsity with conjunction, disjunction and implication. Negation
is an abbreviation: `¬φ` is `φ → ⊥`. In intuitionistic logic none of the four connectives `⊥`, `∧`,
`∨`, `→` can be defined from the others, so all of them are primitive.

## Main definitions

* `IntuitionisticLogic.Formula`, with the notations `⋏`, `⋎`, `⇒`, `∼` in the scope
  `IntuitionisticLogic`.
* `IntuitionisticLogic.Formula.subst`: substitution of formulas for atoms.
* `IntuitionisticLogic.Formula.eval`, `IntuitionisticLogic.ClassicallyEntails`: classical truth and
  consequence.
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

/-- Formulas of propositional logic over the atoms `Atom`. -/
inductive Formula (Atom : Type u) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom
  /-- Falsity. -/
  | falsum : Formula Atom
  /-- Conjunction. -/
  | conj : Formula Atom → Formula Atom → Formula Atom
  /-- Disjunction. -/
  | disj : Formula Atom → Formula Atom → Formula Atom
  /-- Implication. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  deriving Repr, DecidableEq

@[inherit_doc] scoped infixr:70 " ⋏ " => Formula.conj
@[inherit_doc] scoped infixr:65 " ⋎ " => Formula.disj
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp

variable {Atom : Type u} {Atom' : Type v}

namespace Formula

/-- Negation: `φ ⇒ ⊥`. -/
abbrev neg (φ : Formula Atom) : Formula Atom := φ ⇒ falsum

/-- Truth, as `⊥ ⇒ ⊥`. -/
abbrev verum : Formula Atom := falsum ⇒ falsum

/-- Equivalence, as the conjunction of both implications. -/
abbrev iff (φ ψ : Formula Atom) : Formula Atom := (φ ⇒ ψ) ⋏ (ψ ⇒ φ)

end Formula

@[inherit_doc] scoped prefix:75 "∼" => Formula.neg

namespace Formula

/-- Simultaneous substitution of formulas for atoms. -/
def subst (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | atom a => σ a
  | falsum => falsum
  | φ ⋏ ψ => subst σ φ ⋏ subst σ ψ
  | φ ⋎ ψ => subst σ φ ⋎ subst σ ψ
  | φ ⇒ ψ => subst σ φ ⇒ subst σ ψ

/-- Substituting every atom for itself changes nothing. -/
@[simp]
theorem subst_atom (φ : Formula Atom) : φ.subst atom = φ := by
  induction φ <;> simp_all [subst]

/-- Classical truth under an assignment of propositions to the atoms. -/
def eval (v : Atom → Prop) : Formula Atom → Prop
  | atom a => v a
  | falsum => False
  | φ ⋏ ψ => eval v φ ∧ eval v ψ
  | φ ⋎ ψ => eval v φ ∨ eval v ψ
  | φ ⇒ ψ => eval v φ → eval v ψ

end Formula

/-- Classical consequence: `φ` is true under every assignment of truth values that makes all
members of `Γ` true. -/
def ClassicallyEntails (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ v : Atom → Prop, (∀ γ ∈ Γ, γ.eval v) → φ.eval v

end IntuitionisticLogic
