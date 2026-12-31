/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic

/-! Textbook examples for the calculus, the semantics and the translations. See `Theorems.lean` for
a list of theorems and non-theorems. -/

namespace IntuitionisticLogicTest.Examples

open IntuitionisticLogic Formula

/-- The atom `p`. -/
abbrev p : Formula (Fin 3) := atom 0
/-- The atom `q`. -/
abbrev q : Formula (Fin 3) := atom 1
/-- The atom `r`. -/
abbrev r : Formula (Fin 3) := atom 2

/-- `φ` is a theorem of intuitionistic logic. -/
abbrev Thm (φ : Formula (Fin 3)) : Prop := (∅ : Set (Formula (Fin 3))) ⊢ᵢ φ

/-! ### A derivation by hand -/

/-- The theorem `p ⇒ ∼∼p` with its natural deduction. -/
example (φ : Formula ℕ) : (∅ : Set (Formula ℕ)) ⊢ᵢ φ ⇒ ∼∼φ := .impIntro (.notNot .head)

/-- The same theorem in the Hilbert system. -/
example (φ : Formula ℕ) : Hilbert ∅ (φ ⇒ ∼∼φ) := derives_iff_hilbert.mp (.impIntro (.notNot .head))

/-! ### Kripke models -/

/-- The two-world model in which `p` becomes true at the later world. -/
def later : Model Bool (Fin 3) where
  val w a := w = true ∧ a = 0
  mono := by decide

instance (w : Bool) (a : Fin 3) : Decidable (later.val w a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- At the first world excluded middle fails, and `∼∼p` holds although `p` does not. -/
example : ¬ later.Forces false (p ⋎ ∼p) ∧ later.Forces false (∼∼p) ∧ ¬ later.Forces false p ∧
    later.Forces true (p ⋎ ∼p) := by decide

/-! ### Heyting algebras -/

/-- In the three-element chain excluded middle has the middle value. -/
example : (p ⋎ ∼p).value (fun _ => (1 : Fin 3)) = 1 := by decide

/-! ### Glivenko and the negative translation -/

/-- Peirce's law is classically valid, so its double negation is an intuitionistic theorem. -/
example (φ ψ : Formula ℕ) : ∅ ⊢ᵢ ∼∼(peirce φ ψ) :=
  glivenko.mpr fun v _ => by
    simp only [IntuitionisticLogic.peirce, Formula.eval]
    tauto

example : goedelGentzen (p ⋎ q) = ∼(∼∼∼p ⋏ ∼∼∼q) := rfl

example : Thm (goedelGentzen (p ⋎ ∼p)) ∧ ¬ Thm (p ⋎ ∼p) := by decide +kernel

/-! ### The Kreisel–Putnam rule -/

/-- The rule that leads from `∼p ⇒ q ⋎ r` to `(∼p ⇒ q) ⋎ (∼p ⇒ r)` is not derivable, and still it is
admissible. -/
example : Admissible (kreiselPutnamPremise p q r) (kreiselPutnamConclusion p q r) ∧
    ¬ {kreiselPutnamPremise p q r} ⊢ᵢ kreiselPutnamConclusion p q r :=
  ⟨admissible_kreiselPutnam p q r, not_derives_kreiselPutnam (p := id) Function.injective_id⟩

/-! ### S4 -/

example : (p ⇒ q).toModal =
    .box (.imp (.box (.atom 0)) (.box (.atom 1)) : ModalLogic.Formula (Fin 3)) := rfl

/-- The translation of excluded middle is `□p ∨ □¬□p`, which is not a theorem of S4. -/
example : ¬ ModalLogic.System.S4.Proves
    (.disj (.box (.atom 0)) (.box (.neg (.box (.atom 0)))) : ModalLogic.Formula (Fin 3)) :=
  mt (S4_toModal_iff (φ := p ⋎ ∼p)).mp (by decide +kernel)

end IntuitionisticLogicTest.Examples
