/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic

/-! Each central definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace IntuitionisticLogicTest.Sanity

open IntuitionisticLogic Formula

/-- The atom `p`. -/
abbrev p : Formula (Fin 3) := atom 0
/-- The atom `q`. -/
abbrev q : Formula (Fin 3) := atom 1

/-! ### Conditions on preorders

The chain `Bool`, the fork with two tips, and the one-world order separate the conditions. -/

example : IsClassical Unit ∧ ¬ IsClassical Bool :=
  ⟨fun _ _ _ => le_rfl, fun h => absurd (h false true (by decide)) (by decide)⟩

/-- A preorder that is not a partial order can validate classical logic with two worlds that see
each other. -/
example : ∃ (W : Type) (_ : Preorder W), IsClassical W ∧ ∃ w v : W, w ≠ v ∧ w ≤ v :=
  ⟨Bool, Preorder.lift fun _ => (), fun _ _ _ => trivial, false, true, by decide, trivial⟩

example : IsConnected Bool ∧ IsConvergent Bool ∧ IsKreiselPutnam Bool :=
  ⟨fun _ v u _ _ => le_total v u, fun _ v u _ _ => ⟨v ⊔ u, le_sup_left, le_sup_right⟩,
    fun _ v u hv hu => ⟨v ⊓ u, le_inf hv hu, inf_le_left, inf_le_right, fun s hs => ⟨s, le_rfl,
      (le_total v u).imp (fun h => (le_inf le_rfl h).trans hs)
        fun h => (le_inf h le_rfl).trans hs⟩⟩⟩

/-- The fork with two tips is not convergent and not connected, but satisfies the condition for the
Kreisel–Putnam axiom. -/
example : ¬ IsConvergent (Fork 2) ∧ ¬ IsConnected (Fork 2) := by
  constructor <;> intro h
  · obtain ⟨t, h₀, h₁⟩ := h ⟨none⟩ ⟨some 0⟩ ⟨some 1⟩ (Fork.root_le _) (Fork.root_le _)
    rw [Fork.tip_le_iff] at h₀ h₁
    simp [h₀] at h₁
  · rcases h ⟨none⟩ ⟨some 0⟩ ⟨some 1⟩ (Fork.root_le _) (Fork.root_le _) with h | h <;>
      simp [Fork.tip_le_iff] at h

/-- The square is convergent and not connected, so KC does not contain Dummett's axiom. -/
example : IsConvergent (Bool × Bool) ∧ ¬ IsConnected (Bool × Bool) :=
  ⟨fun _ v u _ _ => ⟨v ⊔ u, le_sup_left, le_sup_right⟩, fun h => absurd
    (h (false, false) (true, false) (false, true) (by decide) (by decide)) (by decide)⟩

/-- KC proves the scheme for every formula in the place of an atom. The substitution lemma gives it
from the case of an atom. -/
example (φ : Formula (Fin 3)) : weakExcludedMiddle (Fin 3) ⊢ᵢ weakEM φ :=
  weakExcludedMiddle_derives_subst (fun _ : Unit => φ) (.hyp ⟨atom (), rfl⟩)

/-- A single instance of excluded middle is not closed under substitution, so the lemma needs its
hypothesis: `p ⋎ ∼p` does not give `q ⋎ ∼q`. -/
example : ¬ (({p ⋎ ∼p} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ q ⋎ ∼q := by
  decide +kernel

/-- The logics KC and LC are different: `(p ⇒ q) ⋎ (q ⇒ p)` is not a theorem of KC. -/
example : ¬ weakExcludedMiddle (Fin 3) ⊢ᵢ dummett p q := by
  rw [← Set.union_empty (weakExcludedMiddle _), weakExcludedMiddle_derives_iff]
  intro h
  have hW : IsConvergent (Bool × Bool) :=
    fun _ v u _ _ => ⟨v ⊔ u, le_sup_left, le_sup_right⟩
  have hc := (valid_dummett_iff (W := Bool × Bool) (show (0 : Fin 3) ≠ 1 by decide)).mp
    fun M w => h _ hW M w (by simp)
  exact absurd (hc (false, false) (true, false) (false, true) (by decide) (by decide)) (by decide)

/-- LC is weaker than classical logic. -/
example : ¬ dummettAxioms (Fin 3) ⊢ᵢ p ⋎ ∼p := by
  rw [← Set.union_empty (dummettAxioms _), dummett_derives_iff]
  intro h
  have := (valid_excludedMiddle_iff (W := Bool) (0 : Fin 3)).mp
    fun M w => h _ (fun _ v u _ _ => le_total v u) M w (by simp)
  exact absurd (this false true (by decide)) (by decide)

/-- With one atom in place of two, Dummett's formula is a theorem, so the hypothesis of the
correspondence is needed. -/
example : (∅ : Set (Formula (Fin 3))) ⊢ᵢ dummett p p := by decide +kernel

/-! ### Prime theories -/

/-- The formulas that are true under a classical assignment form a prime theory. -/
def trueAt (v : Fin 3 → Prop) : PrimeTheory (Fin 3) where
  carrier := {φ | φ.eval v}
  closed h := h.classicallyEntails v fun _ => id
  consistent := id
  prime := id

example : p ∈ (trueAt fun _ => True).carrier ∧ p ∉ (trueAt fun _ => False).carrier :=
  ⟨trivial, id⟩

/-- The set of theorems is not prime for classical logic: `p ⋎ ∼p` is derivable and neither part
is. So the disjunction property fails there. -/
example : excludedMiddle (Fin 3) ∪ ∅ ⊢ᵢ p ⋎ ∼p ∧ ¬ excludedMiddle (Fin 3) ∪ ∅ ⊢ᵢ p ∧
    ¬ excludedMiddle (Fin 3) ∪ ∅ ⊢ᵢ ∼p := by
  simp only [excludedMiddle_derives_iff]
  exact ⟨fun v _ => Classical.em _, fun h => h (fun _ => False) (by simp),
    fun h => h (fun _ => True) (by simp) trivial⟩

/-! ### Slash and Harrop formulas -/

example : (∼(p ⋎ q)).IsHarrop ∧ ¬ (p ⋎ q).IsHarrop ∧ ¬ (p ⇒ p ⋎ q).IsHarrop ∧
    (p ⋎ q ⇒ p).IsHarrop := by decide

/-- For premises that are not Harrop formulas the disjunction property fails. -/
example : {p ⋎ q} ⊢ᵢ p ⋎ q ∧ ¬ {p ⋎ q} ⊢ᵢ p ∧ ¬ {p ⋎ q} ⊢ᵢ q := by
  have h₁ : ¬ (({p ⋎ q} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ p := by
    decide +kernel
  have h₂ : ¬ (({p ⋎ q} : Finset (Formula (Fin 3))) : Set (Formula (Fin 3))) ⊢ᵢ q := by
    decide +kernel
  rw [Finset.coe_singleton] at h₁ h₂
  exact ⟨.hyp rfl, h₁, h₂⟩

example : Slash ∅ (p ⇒ p) ∧ ¬ Slash ∅ (p ⋎ ∼p) := by
  refine ⟨⟨.impIntro .head, id⟩, fun h => ?_⟩
  exact absurd h.derives (by decide +kernel)

/-- A rule that is not admissible: from `p` to `q`. -/
example : ¬ Admissible p q := fun h =>
  not_derives_falsum (h (fun a => if a = 0 then verum else falsum) (.impIntro .head))

/-! ### Soundness of the calculus and the classical side -/

/-- `ClassicallyEntails` is wider than derivability. -/
example : ClassicallyEntails ∅ (p ⋎ ∼p) ∧ ¬ ∅ ⊢ᵢ p ⋎ ∼p :=
  ⟨fun _ _ => Classical.em _, by decide +kernel⟩

/-- Infinite sets of premises: from `atom 0 ⇒ atom 1`, `atom 1 ⇒ atom 2`, … and `atom 0` one derives
every atom. -/
example (n : ℕ) : insert (atom 0) (Set.range fun k : ℕ => atom k ⇒ atom (k + 1)) ⊢ᵢ atom n := by
  induction n with
  | zero => exact .head
  | succ n ih => exact .impElim (.hyp (.inr ⟨n, rfl⟩)) ih

/-! ### S4 -/

/-- S4 has T and 4 but not 5 (`¬□a → □¬□a`), and truth does not imply necessity. -/
example : ¬ S4 (.imp (.imp (.box (.atom 0)) .falsum)
      (.box (.imp (.box (.atom 0)) .falsum)) : ModalFormula ℕ) ∧
    ¬ S4 (.imp (.atom 0) (.box (.atom 0)) : ModalFormula ℕ) := by
  constructor <;> intro h
  · exact h.sound (W := Bool) (fun w _ => w = true) false
      (fun h => absurd (h false le_rfl) (by simp [ModalFormula.Holds])) true (by decide)
      (fun v hv => top_le_iff.mp hv)
  · exact absurd (h.sound (W := Bool) (fun w _ => w = false) false rfl true (by decide))
      (by simp [ModalFormula.Holds])

/-- The valuation of a modal model need not be monotone, so atoms need their box in the translation:
`a → □a` is not valid, but the translation of `p ⇒ ∼∼p` is a theorem. -/
example : S4 (p ⇒ ∼∼p).toModal := S4_toModal_iff.mpr (.impIntro (.notNot .head))

/-! ### Heyting algebras -/

/-- A finite countermodel for double negation elimination. -/
example : (∼∼p ⇒ p).value (fun _ => (1 : Fin 3)) ≠ ⊤ := by decide

/-- In a Boolean algebra excluded middle has the value `⊤`. -/
example {B : Type*} [BooleanAlgebra B] (v : Fin 3 → B) : (p ⋎ ∼p).value v = ⊤ := by
  simp [Formula.value]

end IntuitionisticLogicTest.Sanity
