/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic

/-! Textbook theorems and non-theorems. All of them are decided by the decision procedure, which
runs in the kernel here. -/

namespace IntuitionisticLogicTest.Theorems

open IntuitionisticLogic Formula

/-- The atom `p`. -/
abbrev p : Formula (Fin 3) := atom 0
/-- The atom `q`. -/
abbrev q : Formula (Fin 3) := atom 1
/-- The atom `r`. -/
abbrev r : Formula (Fin 3) := atom 2

/-- `φ` is a theorem of intuitionistic logic. -/
abbrev Thm (φ : Formula (Fin 3)) : Prop := (∅ : Set (Formula (Fin 3))) ⊢ᵢ φ

/-! ### Theorems and non-theorems -/

/-- Double negation introduction holds and its elimination does not. -/
example : Thm (p ⇒ ∼∼p) ∧ ¬ Thm (∼∼p ⇒ p) := by decide +kernel

/-- Three negations are one. -/
example : Thm ((∼∼∼p).iff (∼p)) := by decide +kernel

/-- Excluded middle, its weak form, Peirce's law and Dummett's axiom are not theorems. -/
example : ¬ Thm (p ⋎ ∼p) ∧ ¬ Thm (weakEM p) ∧ ¬ Thm (peirce p q) ∧ ¬ Thm (dummett p q) := by
  decide +kernel

/-- The double negation of excluded middle is a theorem. -/
example : Thm (∼∼(p ⋎ ∼p)) := by decide +kernel

/-- Of the four implications in De Morgan's laws one fails. -/
example : Thm (∼(p ⋎ q) ⇒ ∼p ⋏ ∼q) ∧ Thm (∼p ⋏ ∼q ⇒ ∼(p ⋎ q)) ∧ Thm (∼p ⋎ ∼q ⇒ ∼(p ⋏ q)) ∧
    ¬ Thm (∼(p ⋏ q) ⇒ ∼p ⋎ ∼q) := by decide +kernel

/-- One direction of contraposition fails. -/
example : Thm ((p ⇒ q) ⇒ ∼q ⇒ ∼p) ∧ ¬ Thm ((∼q ⇒ ∼p) ⇒ p ⇒ q) := by decide +kernel

/-- Implication is not the material conditional. -/
example : Thm (∼p ⋎ q ⇒ p ⇒ q) ∧ ¬ Thm ((p ⇒ q) ⇒ ∼p ⋎ q) := by decide +kernel

/-- Disjunctive syllogism and currying. -/
example : Thm (p ⋎ q ⇒ ∼p ⇒ q) ∧ Thm ((p ⋏ q ⇒ r).iff (p ⇒ q ⇒ r)) := by decide +kernel

/-- Distributivity. -/
example : Thm ((p ⋏ (q ⋎ r)).iff (p ⋏ q ⋎ p ⋏ r)) := by decide +kernel

/-- Double negation does not commute with disjunction. For conjunction and implication see
`Exhaustive.lean`. -/
example : Thm (∼∼p ⋎ ∼∼q ⇒ ∼∼(p ⋎ q)) ∧ ¬ Thm (∼∼(p ⋎ q) ⇒ ∼∼p ⋎ ∼∼q) := by decide +kernel

/-- Consequence from premises: `p ⋎ q` and `∼p` give `q`. -/
example : (({p ⋎ q, ∼p} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ q := by
  decide +kernel

/-- Excluded middle for `p` gives double negation elimination for `p`, and not conversely. -/
example : (({p ⋎ ∼p} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ ∼∼p ⇒ p ∧
    ¬ (({∼∼p ⇒ p} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ p ⋎ ∼p := by
  decide +kernel

end IntuitionisticLogicTest.Theorems
