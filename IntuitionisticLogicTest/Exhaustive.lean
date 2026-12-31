/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic

/-! The decision procedure against a search through small Kripke models, for all formulas of small
size. The search uses only the truth definition. The statements marked `#guard` are evaluated by
the Lean interpreter and are not checked by the kernel. -/

namespace IntuitionisticLogicTest.Exhaustive

open IntuitionisticLogic Formula

/-- The relation on `Fin n` whose graph is given by the bits of a number, together with equality. -/
def rel (n code : ℕ) (w v : Fin n) : Bool := w == v || code.testBit (w.val * n + v.val)

/-- The codes of the partial orders on `Fin n` that go from smaller to larger numbers and have the
least element `0`. Every finite rooted partial order is isomorphic to one of these. -/
def orders (n : ℕ) : List ℕ :=
  let pairs := (List.range (n * n)).filter fun k => k / n < k % n
  let codes := pairs.foldl (fun cs k => cs ++ cs.map (· + 2 ^ k)) [0]
  codes.filter fun c => decide ((∀ w v u : Fin n, rel n c w v → rel n c v u → rel n c w u) ∧
    ∀ w : Fin n, ∀ v : Fin n, w.val = 0 → rel n c w v)

#guard (orders 1).length = 1
#guard (orders 2).length = 1
#guard (orders 3).length = 2
#guard (orders 4).length = 7

/-- Truth in the model given by an order and by a set of worlds for each atom. This repeats the
truth definition for functions with values in `Bool`. -/
def holds (n c : ℕ) (V : ℕ → ℕ) (w : Fin n) : Formula ℕ → Bool
  | atom a => (V a).testBit w.val
  | falsum => false
  | φ ⋏ ψ => holds n c V w φ && holds n c V w ψ
  | φ ⋎ ψ => holds n c V w φ || holds n c V w ψ
  | φ ⇒ ψ => (List.finRange n).all fun v => !rel n c w v || !holds n c V v φ || holds n c V v ψ

/-- The sets of worlds that are closed towards later worlds. -/
def upperSets (n c : ℕ) : List ℕ := (List.range (2 ^ n)).filter fun S =>
  decide (∀ w v : Fin n, rel n c w v → S.testBit w.val → S.testBit v.val)

/-- Truth at all worlds of all models with the atoms `0` and `1` on rooted partial orders with at
most `m` worlds. -/
def validUpTo (m : ℕ) (φ : Formula ℕ) : Bool :=
  (List.range (m + 1)).all fun n => (orders n).all fun c =>
    (upperSets n c).all fun S => (upperSets n c).all fun T =>
      (List.finRange n).all fun w => holds n c (fun a => if a = 0 then S else T) w φ

/-- The formulas with the given atoms and at most the given depth. From depth two on some formulas
occur twice. -/
def formulas (atoms : List (Formula ℕ)) : ℕ → List (Formula ℕ)
  | 0 => falsum :: atoms
  | n + 1 => formulas atoms n ++ (formulas atoms n).flatMap fun φ =>
      (formulas atoms n).flatMap fun ψ => [φ ⋏ ψ, φ ⋎ ψ, φ ⇒ ψ]

/-- The decision procedure agrees with the search. -/
def agrees (m : ℕ) (φ : Formula ℕ) : Bool :=
  decide ((∅ : Set (Formula ℕ)) ⊢ᵢ φ) == validUpTo m φ

#guard (formulas [atom 0] 2).length = 14 + 3 * 14 ^ 2
#guard (formulas [atom 0, atom 1] 1).length = 30

/-! All formulas of depth at most two in one atom, and all implications and disjunctions of formulas
of depth at most one in two atoms. Models with three worlds suffice for these. -/

#guard (formulas [atom 0] 2).all (agrees 3)
#guard (formulas [atom 0, atom 1] 1).all fun φ => (formulas [atom 0, atom 1] 1).all fun ψ =>
  agrees 3 (φ ⇒ ψ) && agrees 3 (φ ⋎ ψ)

/-- How many of the 602 entries in the list for depth two and one atom are theorems. So neither
answer is constant. -/
def countTheorems : ℕ :=
  ((formulas [atom 0] 2).filter fun φ => decide ((∅ : Set (Formula ℕ)) ⊢ᵢ φ)).length

/-- The disjunction property, tested for all pairs of formulas of depth at most one in one
atom. -/
example : ((formulas [atom 0] 1).all fun φ => (formulas [atom 0] 1).all fun ψ =>
    decide ((∅ : Set (Formula ℕ)) ⊢ᵢ φ ⋎ ψ) ==
      (decide ((∅ : Set (Formula ℕ)) ⊢ᵢ φ) || decide ((∅ : Set (Formula ℕ)) ⊢ᵢ ψ))) = true := by
  decide +kernel

/-- Glivenko's theorem, tested in the kernel for all formulas of depth at most one in two atoms.
The classical side is computed with truth values. -/
example : ((formulas [atom 0, atom 1] 1).all fun φ =>
    decide ((∅ : Set (Formula ℕ)) ⊢ᵢ ∼∼φ) ==
      ([0, 1].all fun S => [0, 1].all fun T =>
        holds 1 0 (fun a => if a = 0 then S else T) 0 φ)) = true := by
  decide +kernel

#guard countTheorems = 210

/-! ### The Rieger–Nishimura lattice -/

/-- The first members of the Rieger–Nishimura lattice after `⊥`: formulas in one atom. -/
def ladder : List (Formula ℕ) :=
  let p : Formula ℕ := atom 0
  [p, ∼p, p ⋎ ∼p, ∼∼p, ∼∼p ⇒ p, ∼p ⋎ ∼∼p, ∼∼p ⋎ (∼∼p ⇒ p)]

/-! They are pairwise inequivalent. -/

#guard decide (ladder.Pairwise fun φ ψ => ¬ (∅ : Set (Formula ℕ)) ⊢ᵢ φ.iff ψ)

/-! ### Larger formulas

Double negation commutes with conjunction and implication, and the Kreisel–Putnam axiom is not a
theorem. The library also proves the last fact, with an explicit countermodel. -/

#guard decide ((∅ : Set (Formula ℕ)) ⊢ᵢ
  (∼∼(atom 0 ⋏ atom 1)).iff (∼∼(atom 0) ⋏ ∼∼(atom 1)))
#guard decide ((∅ : Set (Formula ℕ)) ⊢ᵢ
  (∼∼(atom 0 ⇒ atom 1)).iff (∼∼(atom 0) ⇒ ∼∼(atom 1)))

#guard !decide ((∅ : Set (Formula ℕ)) ⊢ᵢ kreiselPutnam (atom 0) (atom 1) (atom 2))

end IntuitionisticLogicTest.Exhaustive
