/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic
import Mathlib.Tactic.DeriveFintype

/-!
# Where is the key?

You have lost your key. It is in the drawer or in the coat, somebody says. You ask: in which of the
two? “I cannot tell you. But it cannot be missing from both.”

This may be right, and still it is not what you hoped for. **Intuitionistic logic** takes your side.
In it one may say “A or B” only if one can say which. In the same way “if A then B” needs a method
that leads from a proof of A to a proof of B. “Not A” means that A leads to a contradiction. L. E.
J. Brouwer had this idea more than a hundred years ago, and his student Arend Heyting turned it into
a system of rules.

One law of ordinary logic, called *classical* here, gets lost: “A or not A”, the **law of excluded
middle**. For a question that nobody has answered, we have neither a proof nor a refutation.
-/

namespace IntuitionisticLogicTest.Tour

open IntuitionisticLogic Formula
open ModalLogic.System (S4)

/-- The two basic claims: the key is in the drawer, the key is in the coat. -/
inductive Place
  | drawer | coat
  deriving DecidableEq

abbrev drawer : Formula Place := atom .drawer
abbrev coat : Formula Place := atom .coat

/-!
In formulas `⋏` means “and”, `⋎` means “or”, `⇒` means “if … then”, and `∼` means “not”.

# Knowledge that grows

Saul Kripke gave a picture for this logic. Imagine **stages** of knowledge. From each stage one may
reach later ones, where more is known. What has been found out once stays known.

```figure
now (1,1) "now" "nothing found"
d (0,0) "drawer" .accent
c (2,0) "coat" .accent
now -> d
now -> c
caption: Three stages in the search for the key. Later the key is found in the drawer, or in the coat.
```
-/

inductive Stage
  | now | inDrawer | inCoat
  deriving DecidableEq, Fintype

/-- `now` comes before both other stages, and these two are not connected. -/
instance : PartialOrder Stage where
  le s t := s = .now ∨ s = t
  le_refl := by simp
  le_trans := by rintro _ _ _ (rfl | rfl) (rfl | rfl) <;> simp
  le_antisymm := by rintro _ _ (rfl | rfl) (h | h) <;> simp_all

instance : DecidableLE Stage :=
  fun s t => inferInstanceAs (Decidable (s = .now ∨ s = t))

/-- What is known at each stage. `mono` says that nothing is forgotten. -/
def search : Model Stage Place where
  val
    | .inDrawer, .drawer => True
    | .inCoat, .coat => True
    | _, _ => False
  mono := by rintro _ _ (_ | _) (rfl | rfl) <;> simp

instance : ∀ s a, Decidable (search.val s a)
  | .inDrawer, .drawer => .isTrue trivial
  | .inCoat, .coat => .isTrue trivial
  | .now, .drawer | .now, .coat | .inDrawer, .coat | .inCoat, .drawer => .isFalse id

/-!
Truth at a stage is defined step by step. “A or B” is true at a stage if one of the two is true
there. “If A then B” looks ahead: at every later stage at which A is true, B is true. The stage
itself counts as later here. “Not A” says that A is true at no later stage.

What is true now?
-/

/-- `φ` is true at the first stage. -/
abbrev Now (φ : Formula Place) : Prop := search.Forces .now φ

/-- We cannot say that the key is in the drawer, and we cannot exclude it. -/
example : ¬ Now drawer ∧ ¬ Now (∼drawer) ∧ ¬ Now (drawer ⋎ ∼drawer) := by decide

/-- It cannot be in both places. But we cannot name a place where it is not. -/
example : Now (∼(drawer ⋏ coat)) ∧ ¬ Now (∼drawer ⋎ ∼coat) := by decide

/-- It is impossible that it is in neither place. But we cannot say in which it is. -/
example : Now (∼∼(drawer ⋎ coat)) ∧ ¬ Now (drawer ⋎ coat) := by decide

/-!
The last line is the answer from the beginning: two negations are weaker than none.

# What can be proved

The rules of intuitionistic logic are the usual ones for “and”, “or” and “if”, together with the
rule that a contradiction implies everything. `Γ ⊢ᵢ φ` says that they lead from the premises `Γ` to
`φ`. If `Γ` is empty, `φ` is a theorem. Here is a derivation that a claim implies its double
negation: assume `φ`, assume `∼φ`, and get a contradiction.
-/

example (φ : Formula Place) : ∅ ⊢ᵢ φ ⇒ ∼∼φ :=
  .impIntro (.impIntro (.impElim (.hyp (.inl rfl)) (.hyp (.inr (.inl rfl)))))

/-!
The picture and the rules agree. A formula can be derived from premises if and only if it is true at
every stage of every such model at which the premises are true. This is the **completeness
theorem**.
-/

example {Γ : Set (Formula Place)} {φ : Formula Place} :
    Γ ⊢ᵢ φ ↔ ∀ (W : Type) [Preorder W] (M : Model W Place) (w : W),
      (∀ γ ∈ Γ, M.Forces w γ) → M.Forces w φ :=
  derives_iff_kripkeEntails

/-!
So one model is enough to refute a formula, and our search refutes three famous laws. The library
can also find the answer alone: for finitely many premises there is a procedure that decides whether
a formula can be derived. It tries small models, and it is meant for short formulas.
-/

/-- `φ` is a theorem. -/
abbrev Theorem (φ : Formula Place) : Prop := (∅ : Set (Formula Place)) ⊢ᵢ φ

abbrev A := drawer
abbrev B := coat

/-!
Here are four laws of classical logic. The first and the third are lost:

1. If not both A and B, then not A or not B.
2. If neither A nor B, then not A and not B.
3. If not not A, then A.
4. If not not not A, then not A.
-/

/-- info: [false, true, false, true] -/
#guard_msgs in
#eval [∼(A ⋏ B) ⇒ ∼A ⋎ ∼B, ∼(A ⋎ B) ⇒ ∼A ⋏ ∼B, ∼∼A ⇒ A, ∼∼∼A ⇒ ∼A].map
  fun φ => decide (Theorem φ)

/-- The same procedure can also give proofs that Lean's kernel checks. -/
example : ¬ Theorem (∼∼A ⇒ A) ∧ Theorem (∼∼∼A ⇒ ∼A) := by decide +kernel

/-!
# A proof of “or” names one of the two

We began with the wish that “A or B” should say which. The logic keeps this promise. If a
disjunction is a theorem, one of its two parts is a theorem. This is called the **disjunction
property**.
-/

example {φ ψ : Formula Place} (h : ∅ ⊢ᵢ φ ⋎ ψ) : ∅ ⊢ᵢ φ ∨ ∅ ⊢ᵢ ψ :=
  disjunction_property h

/-!
In classical logic this fails: “A or not A” is a theorem, but neither A nor “not A” is one.

The property is about theorems. It does not hold for every set of premises: from the premise “A or
B” one can derive “A or B”, but neither A nor B. It does hold if in the premises “or” occurs only
inside the condition of an “if … then” (`harrop_disjunction_property`).

# Nothing classical is lost

It may seem that intuitionistic logic just proves less. Valery Glivenko found in 1929 that the lost
theorems are still there, behind two negations. For propositional logic, a formula follows
classically from premises if and only if its double negation can be derived intuitionistically.
-/

example {Γ : Set (Formula Place)} {φ : Formula Place} :
    Γ ⊢ᵢ ∼∼φ ↔ ClassicallyEntails Γ φ :=
  glivenko

/-- For example, nobody can refute the law of excluded middle. -/
example (φ : Formula Place) : ∅ ⊢ᵢ ∼∼(φ ⋎ ∼φ) :=
  glivenko.mpr fun _ _ => Classical.em _

/-!
# Between the two logics

One can add a law that is weaker than excluded middle, and gets a logic between the two. What the
law says can be seen from the shape of the stages. A formula is *valid* on an order of stages if it
is true at each stage, whatever is known when.

| law | valid exactly if |
| --- | --- |
| `A ⋎ ∼A` | no stage has a really later one |
| `(A ⇒ B) ⋎ (B ⇒ A)` | of two stages after a third, one comes after the other |
| `∼A ⋎ ∼∼A` | two stages after a third have a common later stage |

Our search has two ends that never meet again. So all three laws fail there. For the last one:
-/

example : ¬ Valid Stage (weakEM A) := fun h => by
  obtain ⟨t, h₁, h₂⟩ := (valid_weakEM_iff _).mp h .now .inDrawer .inCoat
    (by decide) (by decide)
  revert t
  decide

/-!
The logic with all instances of the third law is called KC. The library proves that it is complete
for the orders of this shape, and does the same for the second law, whose logic is called LC.
-/

example {φ : Formula Place} : weakExcludedMiddle Place ∪ ∅ ⊢ᵢ φ ↔
    ∀ (W : Type) [Preorder W], IsConvergent W →
      ∀ (M : Model W Place) (w : W), (∀ γ ∈ (∅ : Set _), M.Forces w γ) → M.Forces w φ :=
  weakExcludedMiddle_derives_iff

/-!
# “Provable” as a word of the language

Kurt Gödel gave another reading in 1933. Take classical logic and add a sign `□`, “it is provable
that”. Then an intuitionistic claim can be translated: a basic claim becomes “it is provable that
A”, and “if A then B” becomes “it is provable that A implies B”.
-/

example : (A ⇒ B).toModal =
    .box (.imp (.box (.atom .drawer)) (.box (.atom .coat))) := rfl

/-!
The rules for `□` are those of the logic S4: what is provable is true, what is provable is provably
provable, and `□` can be distributed over “if … then”. Gödel saw that the translation of every
intuitionistic theorem is a theorem of S4, and conjectured the converse. McKinsey and Tarski proved
it in 1948. There are several variants of the translation, and they come to the same in S4. The
system S4 with its completeness theorem comes from the library `ModalLogic`.
-/

example {φ : Formula Place} : S4.Proves φ.toModal ↔ ∅ ⊢ᵢ φ := S4_toModal_iff

/-- So excluded middle becomes “A is provable, or it is provable that A is not provable”. This is
not a theorem of S4. -/
example : ¬ S4.Proves (A ⋎ ∼A).toModal := mt S4_toModal_iff.mp (by decide +kernel)

end IntuitionisticLogicTest.Tour
