/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import IntuitionisticLogic
import Mathlib.Data.Fin.VecNotation
import ModalLogic.Decide

/-! Each central definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together. -/

namespace IntuitionisticLogicTest.Sanity

open IntuitionisticLogic Formula
open ModalLogic (System)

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

/-- The truth lemma needs a set of theories that is closed upwards. On the single theory of the
formulas that are true at the first world of a chain, truth is classical and differs from
membership. -/
example : ∃ (P : Set (PrimeTheory (Fin 3))) (T : P),
    (canonicalModel P).Forces T (p ⋎ ∼p) ∧ p ⋎ ∼p ∉ T.1.carrier := by
  let M : Model Bool (Fin 3) := ⟨fun w _ => w = true, fun h h' => top_le_iff.mp (h'.ge.trans h)⟩
  let T : PrimeTheory (Fin 3) :=
    ⟨{φ | M.Forces false φ}, fun h => Model.forces_of_derives h fun _ => id, id, id⟩
  have h₁ : ¬ M.Forces false p := Bool.false_ne_true
  have h₂ : ¬ M.Forces false (∼p) := fun h => h true (Bool.false_le _) rfl
  refine ⟨{T}, ⟨T, rfl⟩, .inr ?_, fun h => h.elim h₁ h₂⟩
  rintro ⟨_, rfl⟩ - h
  exact h₁ h

/-! ### Particular models -/

/-- In the model on the fork the root satisfies no atom, each tip its own atom only, and so the root
satisfies neither `∼p` nor `∼q` nor their disjunction. -/
example : let M := forkModel ![(0 : Fin 3), 1]
    ¬ M.Forces ⟨none⟩ p ∧ M.Forces ⟨some 0⟩ p ∧ ¬ M.Forces ⟨some 0⟩ q ∧ M.Forces ⟨some 1⟩ q ∧
      ¬ M.Forces ⟨none⟩ (∼p ⋎ ∼q) ∧ M.Forces ⟨none⟩ (∼(p ⋏ q)) := by
  intro M
  have tip (i : Fin 2) (a : Fin 3) : M.Forces ⟨some i⟩ (atom a) ↔ ![(0 : Fin 3), 1] i = a :=
    ⟨fun ⟨j, hj, ha⟩ => by cases hj; exact ha, fun h => ⟨i, rfl, h⟩⟩
  have hp := (tip 0 0).mpr rfl
  have hq := (tip 1 1).mpr rfl
  refine ⟨fun ⟨i, hi, _⟩ => (Option.some_ne_none i hi.symm).elim, hp,
    fun h => absurd ((tip 0 1).mp h) (by decide), hq,
    fun h => h.elim (fun h => h _ (Fork.root_le _) hp) fun h => h _ (Fork.root_le _) hq, ?_⟩
  rintro w - ⟨⟨i, hi, h₀⟩, j, hj, h₁⟩
  obtain rfl : i = j := Option.some_injective _ (hi.symm.trans hj)
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- An atom that is true now but not later is not true in the necessary model, and one that is true
from now on is. -/
example : ¬ (necessaryModel fun (w : Bool) (_ : Fin 3) => w = false).Forces false p ∧
    (necessaryModel fun (w : Bool) (_ : Fin 3) => w = true).Forces true p :=
  ⟨fun h => absurd (h true (Bool.false_le _)) (by decide), fun _ hv => top_le_iff.mp hv⟩

/-- The worlds that are not below 1 in the chain of four are 2 and 3. A model that makes `p` true
there refutes excluded middle at 0 and at 1. -/
example : (∀ v : Fin 4, v ∈ notBelow (1 : Fin 4) ↔ v = 2 ∨ v = 3) ∧
    ∀ w : Fin 4, (upperModel fun _ : Fin 3 => notBelow (1 : Fin 4)).Forces w (p ⋎ ∼p) ↔ 2 ≤ w := by
  have h (v : Fin 4) : (upperModel fun _ : Fin 3 => notBelow (1 : Fin 4)).Forces v p ↔ 2 ≤ v := by
    change ¬ v ≤ 1 ↔ _
    omega
  refine ⟨fun v => by rw [mem_notBelow]; omega,
    fun w => ⟨fun hw => ?_, fun hw => .inl ((h w).mpr hw)⟩⟩
  by_contra hlt
  exact hw.elim (fun hp => hlt ((h w).mp hp)) fun hn => hn 3 (by omega) ((h 3).mpr (by decide))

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

/-- The two-element chain as a frame. -/
abbrev chain : ModalLogic.Frame Bool := ⟨(· ≤ ·)⟩

instance : DecidableRel chain.access := fun w v => inferInstanceAs (Decidable (w ≤ v))

/-- All four connectives of the translation, on the chain with `p` true at the second world and `q`
at no world: at the first world `p ⋎ ∼p` and `∼p` fail, `∼∼p` and `∼(p ⋏ q)` hold. -/
example : let V : ModalLogic.Valuation Bool (Fin 3) := fun w a => w = true ∧ a = 0
    ¬ ModalLogic.Holds chain V false (p ⋎ ∼p).toModal ∧
    ¬ ModalLogic.Holds chain V false (∼p).toModal ∧
    ModalLogic.Holds chain V false (∼∼p).toModal ∧
    ModalLogic.Holds chain V false (∼(p ⋏ q)).toModal ∧
    ModalLogic.Holds chain V true (p ⋎ q).toModal ∧
    ¬ ModalLogic.Holds chain V true (p ⋏ q).toModal := by decide

/-- The valuation of a modal model need not be monotone, so atoms need their box in the translation:
`a → □a` is not a theorem of S4, but the translation of `p ⇒ ∼∼p` is one. -/
example : ¬ System.S4.Proves (.imp (.atom 0) (.box (.atom 0)) : ModalLogic.Formula ℕ) ∧
    System.S4.Proves (p ⇒ ∼∼p).toModal := by
  refine ⟨fun h => ?_, S4_toModal_iff.mpr (.impIntro (.notNot .head))⟩
  exact absurd (h.sound (F := chain) ⟨le_refl, fun _ _ _ => le_trans⟩ (fun w _ => w = false) false
    rfl true (Bool.false_le _)) (by simp [ModalLogic.Holds])

/-- The translation with premises: from `p ⋎ q` and `∼p` follows `q`, and it does not follow without
`∼p`. -/
example : System.S4.Derives (Formula.toModal '' {p ⋎ q, ∼p}) q.toModal ∧
    ¬ System.S4.Derives (Formula.toModal '' {p ⋎ q}) q.toModal := by
  rw [S4_derives_toModal_iff, S4_derives_toModal_iff]
  refine ⟨.disjElim (.hyp (.inl rfl)) (.exFalso (.impElim (.hyp (.inr (.inr rfl))) .head)) .head,
    fun h => ?_⟩
  exact absurd (glivenko.mp h.notNot (fun a => a = 0) (by simp [eval])) (by simp [eval])

/-! ### Heyting algebras -/

/-- A finite countermodel for double negation elimination. -/
example : (∼∼p ⇒ p).value (fun _ => (1 : Fin 3)) ≠ ⊤ := by decide

/-- In a Boolean algebra excluded middle has the value `⊤`. -/
example {B : Type*} [BooleanAlgebra B] (v : Fin 3 → B) : (p ⋎ ∼p).value v = ⊤ := by
  simp [Formula.value]

/-! ### The Lindenbaum algebra -/

/-- Two formulas have the same class if and only if each implies the other from the premises. -/
theorem mk_eq_mk_iff {Γ : Set (Formula (Fin 3))} {φ ψ : Formula (Fin 3)} :
    Lindenbaum.mk Γ φ = .mk Γ ψ ↔ Γ ⊢ᵢ φ ⇒ ψ ∧ Γ ⊢ᵢ ψ ⇒ φ :=
  ⟨fun h => ⟨Lindenbaum.mk_le_mk.mp h.le, Lindenbaum.mk_le_mk.mp h.ge⟩,
    fun h => le_antisymm (Lindenbaum.mk_le_mk.mpr h.1) (Lindenbaum.mk_le_mk.mpr h.2)⟩

/-- `p ⋏ q` and `q ⋏ p` are different formulas of the same class; `p` and `∼∼p` are of different
classes, and `∼p` and `∼∼∼p` of the same one. -/
example : (lindenbaumSetoid ∅).r (p ⋏ q) (q ⋏ p) ∧ ¬ (lindenbaumSetoid ∅).r p (∼∼p) ∧
    Lindenbaum.mk ∅ p ≠ .mk ∅ (∼∼p) ∧ Lindenbaum.mk ∅ (∼p) = .mk ∅ (∼∼∼p) := by
  have h : ¬ (∅ : Set (Formula (Fin 3))) ⊢ᵢ ∼∼p ⇒ p := by decide +kernel
  refine ⟨⟨?_, ?_⟩, fun h' => h h'.2, fun h' => h (mk_eq_mk_iff.mp h').2,
    mk_eq_mk_iff.mpr ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- The classes depend on the premises: from `p` the formulas `q` and `p ⇒ q` say the same. -/
example : Lindenbaum.mk {p} q = .mk {p} (p ⇒ q) ∧ Lindenbaum.mk ∅ q ≠ .mk ∅ (p ⇒ q) := by
  have h : ¬ (∅ : Set (Formula (Fin 3))) ⊢ᵢ (p ⇒ q) ⇒ q := by decide +kernel
  exact ⟨mk_eq_mk_iff.mpr ⟨.impIntro (.impIntro (.hyp (.inr (.inl rfl)))),
    .impIntro (.impElim .head (.hyp (.inr rfl)))⟩, fun h' => h (mk_eq_mk_iff.mp h').2⟩

/-- Without premises the algebra is not Boolean: `p` and its complement do not join to `⊤`. With
excluded middle as a premise for every formula, each class and its complement do. -/
example : Lindenbaum.mk ∅ p ⊔ (Lindenbaum.mk ∅ p)ᶜ ≠ ⊤ ∧
    ∀ x : Lindenbaum (excludedMiddle (Fin 3)), x ⊔ xᶜ = ⊤ := by
  have h : ¬ (∅ : Set (Formula (Fin 3))) ⊢ᵢ p ⋎ ∼p := by decide +kernel
  exact ⟨fun h' => h (Lindenbaum.mk_eq_top.mp h'),
    Quotient.ind fun φ => Lindenbaum.mk_eq_top.mpr (.hyp ⟨φ, rfl⟩)⟩

/-- The disjunction property in the algebra without premises: `⊤` is not the join of two smaller
elements. -/
example (x y : Lindenbaum (∅ : Set (Formula (Fin 3)))) : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  revert x y
  rintro ⟨φ⟩ ⟨ψ⟩
  refine ⟨fun h => ?_, ?_⟩
  · exact (disjunction_property (Lindenbaum.mk_eq_top.mp h)).imp Lindenbaum.mk_eq_top.mpr
      Lindenbaum.mk_eq_top.mpr
  · rintro (h | h)
    exacts [top_unique (h.ge.trans le_sup_left), top_unique (h.ge.trans le_sup_right)]

/-- The algebra is trivial exactly for inconsistent premises. -/
example : (⊥ : Lindenbaum (∅ : Set (Formula (Fin 3)))) ≠ ⊤ ∧
    (⊥ : Lindenbaum ({falsum} : Set (Formula (Fin 3)))) = ⊤ :=
  ⟨fun h => not_derives_falsum (Lindenbaum.mk_eq_top.mp h), Lindenbaum.mk_eq_top.mpr (.hyp rfl)⟩

/-! ### Sets of worlds as truth values -/

/-- A proposition is closed towards later worlds. -/
example {W : Type*} [Preorder W] (S : Propositions W) {w v : W} (h : w ≤ v)
    (hw : OrderDual.toDual w ∈ S) : OrderDual.toDual v ∈ S := S.lower h hw

/-- The chain of two worlds has three propositions: nothing, the later world, everything. The
earlier world alone is none. -/
theorem propositions_bool (S : Propositions Bool) :
    S = ⊥ ∨ S = LowerSet.Iic (OrderDual.toDual true) ∨ S = ⊤ := by
  have h : OrderDual.toDual false ∈ S → OrderDual.toDual true ∈ S := fun h =>
    S.lower (show OrderDual.toDual true ≤ OrderDual.toDual false from Bool.false_le _) h
  have mem (w : Bool) : OrderDual.toDual w ∈ LowerSet.Iic (OrderDual.toDual true) ↔ w = true :=
    (show _ ↔ true ≤ w from LowerSet.mem_Iic_iff).trans top_le_iff
  by_cases h₁ : OrderDual.toDual true ∈ S
  · by_cases h₀ : OrderDual.toDual false ∈ S
    · exact .inr (.inr (SetLike.ext fun w => iff_of_true (by cases w <;> assumption) trivial))
    · refine .inr (.inl (SetLike.ext fun w => ?_))
      cases w
      · exact iff_of_false h₀ fun h => absurd ((mem false).mp h) (by decide)
      · exact iff_of_true h₁ ((mem true).mpr rfl)
  · refine .inl (SetLike.ext fun w => iff_of_false (fun hw => ?_) id)
    cases w
    exacts [h₁ (h hw), h₁ hw]

/-- The chain of two worlds with the atoms true at the later one only. -/
def later : Model Bool (Fin 3) := ⟨fun w _ => w = true, fun h h' => top_le_iff.mp (h'.ge.trans h)⟩

/-- The value of an atom is the set of the worlds at which it is true, here the middle proposition.
Its complement is empty, so excluded middle has the middle value and `∼∼p` the value `⊤`. -/
example : later.truthValuation 0 = LowerSet.Iic (OrderDual.toDual true) ∧
    (∼p).value later.truthValuation = ⊥ ∧ (∼∼p).value later.truthValuation = ⊤ ∧
    (p ⋎ ∼p).value later.truthValuation = LowerSet.Iic (OrderDual.toDual true) := by
  have hp : later.truthValuation 0 = LowerSet.Iic (OrderDual.toDual true) :=
    SetLike.ext fun w =>
      ((show _ ↔ true ≤ OrderDual.ofDual w from LowerSet.mem_Iic_iff).trans top_le_iff).symm
  have hn : (∼p).value later.truthValuation = ⊥ := SetLike.ext fun w => by
    refine iff_of_false (fun h => ?_) id
    exact later.mem_value_truthValuation (w := OrderDual.ofDual w).mp h true (Bool.le_true _) rfl
  refine ⟨hp, hn, by rw [value_neg, hn, compl_bot], ?_⟩
  change later.truthValuation 0 ⊔ (∼p).value later.truthValuation = _
  rw [hn, sup_bot_eq, hp]

end IntuitionisticLogicTest.Sanity
