/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Decidable
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# Heyting algebras

Formulas are evaluated in a Heyting algebra. A formula follows from a set of premises if it has the
value `⊤` under every valuation that gives `⊤` to all premises. Completeness is proved with the
Lindenbaum algebra, whose elements are the formulas up to provable equivalence.

The upward closed sets of worlds of a Kripke model form a Heyting algebra, and the value of a
formula there is the set of worlds at which it is true. So the finite model property carries over to
finite Heyting algebras.

## Main definitions

* `IntuitionisticLogic.Formula.value`: the value of a formula in a Heyting algebra.
* `IntuitionisticLogic.Lindenbaum`: the Lindenbaum algebra of a set of premises.

## Main statements

* `IntuitionisticLogic.derives_iff_heyting`: soundness and strong completeness.
* `IntuitionisticLogic.derives_iff_finite_heyting`: finite Heyting algebras suffice for theorems.
* `IntuitionisticLogic.Model.mem_value_truthValuation`: truth sets as values.

## References

* H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics*, 1963
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

open Formula

variable {Atom : Type u} {H : Type v} [HeytingAlgebra H]

/-- The value of a formula in a Heyting algebra under a valuation of the atoms. -/
def Formula.value (v : Atom → H) : Formula Atom → H
  | atom a => v a
  | falsum => ⊥
  | φ ⋏ ψ => value v φ ⊓ value v ψ
  | φ ⋎ ψ => value v φ ⊔ value v ψ
  | φ ⇒ ψ => value v φ ⇨ value v ψ

/-- The value of a negation is the pseudocomplement. -/
theorem value_neg (v : Atom → H) (φ : Formula Atom) : (∼φ).value v = (φ.value v)ᶜ :=
  himp_bot _

/-- If `Γ` derives `φ`, then every lower bound of the values of `Γ` is a lower bound of the value of
`φ`. -/
theorem Derives.le_value {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : Γ ⊢ᵢ φ) {v : Atom → H}
    {x : H} (hx : ∀ γ ∈ Γ, x ≤ γ.value v) : x ≤ φ.value v := by
  have ins {Γ : Set (Formula Atom)} {ψ : Formula Atom} {x : H} (hx : ∀ γ ∈ Γ, x ≤ γ.value v) :
      ∀ γ ∈ insert ψ Γ, x ⊓ ψ.value v ≤ γ.value v :=
    Set.forall_mem_insert.mpr ⟨inf_le_right, fun γ hγ => inf_le_left.trans (hx γ hγ)⟩
  induction h generalizing x with
  | hyp h => exact hx _ h
  | exFalso _ ih => exact (ih hx).trans bot_le
  | conjIntro _ _ ih₁ ih₂ => exact le_inf (ih₁ hx) (ih₂ hx)
  | conjLeft _ ih => exact (ih hx).trans inf_le_left
  | conjRight _ ih => exact (ih hx).trans inf_le_right
  | disjLeft _ ih => exact (ih hx).trans le_sup_left
  | disjRight _ ih => exact (ih hx).trans le_sup_right
  | disjElim _ _ _ ih₁ ih₂ ih₃ =>
    refine (le_inf le_rfl (ih₁ hx)).trans ?_
    change x ⊓ (_ ⊔ _) ≤ _
    rw [inf_sup_left]
    exact sup_le (ih₂ (ins hx)) (ih₃ (ins hx))
  | impIntro _ ih => exact le_himp_iff.mpr (ih (ins hx))
  | impElim _ _ ih₁ ih₂ => exact (le_inf (ih₁ hx) (ih₂ hx)).trans himp_inf_le

/-- **Soundness** for Heyting algebras. -/
theorem Derives.value_eq_top {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : Γ ⊢ᵢ φ) {v : Atom → H}
    (hv : ∀ γ ∈ Γ, γ.value v = ⊤) : φ.value v = ⊤ :=
  top_le_iff.mp (h.le_value fun γ hγ => (hv γ hγ).ge)

/-! ### The Lindenbaum algebra -/

/-- Provable equivalence from the premises `Γ`. -/
def lindenbaumSetoid (Γ : Set (Formula Atom)) : Setoid (Formula Atom) where
  r φ ψ := Γ ⊢ᵢ φ ⇒ ψ ∧ Γ ⊢ᵢ ψ ⇒ φ
  iseqv :=
    { refl := fun _ => ⟨.impIntro .head, .impIntro .head⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- The **Lindenbaum algebra** of `Γ`: formulas up to provable equivalence from `Γ`. -/
def Lindenbaum (Γ : Set (Formula Atom)) : Type u := Quotient (lindenbaumSetoid Γ)

namespace Lindenbaum

variable {Γ : Set (Formula Atom)}

/-- The class of a formula. -/
def mk (Γ : Set (Formula Atom)) (φ : Formula Atom) : Lindenbaum Γ :=
  Quotient.mk (lindenbaumSetoid Γ) φ

/-- One class is below another if the implication is derivable. -/
instance : LE (Lindenbaum Γ) :=
  ⟨Quotient.lift₂ (fun φ ψ => Γ ⊢ᵢ φ ⇒ ψ) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => (h₁.2.trans h).trans h₂.1, fun h => (h₁.1.trans h).trans h₂.2⟩⟩

/-- One class is below another if and only if the implication is derivable from `Γ`. -/
theorem mk_le_mk {φ ψ : Formula Atom} : mk Γ φ ≤ mk Γ ψ ↔ Γ ⊢ᵢ φ ⇒ ψ := Iff.rfl

/-- One class is below another if and only if the second formula is derivable from `Γ` and the
first. -/
theorem mk_le_mk' {φ ψ : Formula Atom} : mk Γ φ ≤ mk Γ ψ ↔ insert φ Γ ⊢ᵢ ψ :=
  Derives.insert_iff.symm

open Derives in
instance : HeytingAlgebra (Lindenbaum Γ) where
  le_refl := Quotient.ind fun _ => mk_le_mk'.mpr head
  le_trans := by
    rintro ⟨φ⟩ ⟨ψ⟩ ⟨χ⟩ h₁ h₂
    exact Derives.trans h₁ h₂
  le_antisymm := by
    rintro ⟨φ⟩ ⟨ψ⟩ h₁ h₂
    exact Quotient.sound ⟨h₁, h₂⟩
  inf := Quotient.map₂ (· ⋏ ·) fun _ _ h₁ _ _ h₂ =>
    ⟨.impIntro (.conjIntro (h₁.1.lift.impElim (.conjLeft head))
        (h₂.1.lift.impElim (.conjRight head))),
      .impIntro (.conjIntro (h₁.2.lift.impElim (.conjLeft head))
        (h₂.2.lift.impElim (.conjRight head)))⟩
  inf_le_left := by rintro ⟨φ⟩ ⟨ψ⟩; exact mk_le_mk'.mpr (.conjLeft head)
  inf_le_right := by rintro ⟨φ⟩ ⟨ψ⟩; exact mk_le_mk'.mpr (.conjRight head)
  le_inf := by
    rintro ⟨φ⟩ ⟨ψ⟩ ⟨χ⟩ h₁ h₂
    exact mk_le_mk'.mpr (.conjIntro (mk_le_mk'.mp h₁) (mk_le_mk'.mp h₂))
  sup := Quotient.map₂ (· ⋎ ·) fun _ _ h₁ _ _ h₂ =>
    ⟨.impIntro (.disjElim head (.disjLeft (h₁.1.lift.lift.impElim head))
        (.disjRight (h₂.1.lift.lift.impElim head))),
      .impIntro (.disjElim head (.disjLeft (h₁.2.lift.lift.impElim head))
        (.disjRight (h₂.2.lift.lift.impElim head)))⟩
  le_sup_left := by rintro ⟨φ⟩ ⟨ψ⟩; exact mk_le_mk'.mpr (.disjLeft head)
  le_sup_right := by rintro ⟨φ⟩ ⟨ψ⟩; exact mk_le_mk'.mpr (.disjRight head)
  sup_le := by
    rintro ⟨φ⟩ ⟨ψ⟩ ⟨χ⟩ h₁ h₂
    exact mk_le_mk'.mpr (.disjElim head (h₁.lift.lift.impElim head) (h₂.lift.lift.impElim head))
  top := mk Γ verum
  le_top := by rintro ⟨φ⟩; exact mk_le_mk'.mpr (.impIntro head)
  bot := mk Γ falsum
  bot_le := by rintro ⟨φ⟩; exact mk_le_mk'.mpr (.exFalso head)
  himp := Quotient.map₂ (· ⇒ ·) fun _ _ h₁ _ _ h₂ =>
    ⟨.impIntro ((h₁.2.lift.trans head).trans h₂.1.lift),
      .impIntro ((h₁.1.lift.trans head).trans h₂.2.lift)⟩
  le_himp_iff := by
    rintro ⟨φ⟩ ⟨ψ⟩ ⟨χ⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact .impIntro ((h.lift.impElim (.conjLeft head)).impElim (.conjRight head))
    · exact .impIntro (.impIntro (h.lift.lift.impElim (.conjIntro head.lift head)))
  compl := Quotient.map (∼·) fun _ _ h => ⟨h.2.contrapose, h.1.contrapose⟩
  himp_bot := by rintro ⟨φ⟩; rfl

/-- A class is the greatest one if and only if its members are derivable. -/
theorem mk_eq_top {φ : Formula Atom} : mk Γ φ = ⊤ ↔ Γ ⊢ᵢ φ := by
  rw [← top_le_iff]
  exact ⟨fun h => Derives.impElim (φ := verum) h (.impIntro .head), fun h => .impIntro h.lift⟩

/-- In the Lindenbaum algebra, with every atom valued by its own class, the value of a formula is
its class. -/
theorem value_mk (φ : Formula Atom) : φ.value (fun a => mk Γ (atom a)) = mk Γ φ := by
  induction φ with
  | atom a => rfl
  | falsum => rfl
  | conj φ ψ ih₁ ih₂ | disj φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    rw [Formula.value, ih₁, ih₂]
    rfl

end Lindenbaum

/-- **Soundness and strong completeness** for Heyting algebras. -/
theorem derives_iff_heyting {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    Γ ⊢ᵢ φ ↔ ∀ (H : Type u) [HeytingAlgebra H] (v : Atom → H),
      (∀ γ ∈ Γ, γ.value v = ⊤) → φ.value v = ⊤ := by
  refine ⟨fun h H _ v hv => h.value_eq_top hv, fun h => ?_⟩
  have := h (Lindenbaum Γ) (fun a => .mk Γ (atom a)) fun γ hγ => by
    rw [Lindenbaum.value_mk, Lindenbaum.mk_eq_top]
    exact .hyp hγ
  rwa [Lindenbaum.value_mk, Lindenbaum.mk_eq_top] at this

/-! ### From Kripke models to Heyting algebras -/

section Kripke

variable {W : Type v} [Preorder W]

/-- The sets of worlds that are closed towards later worlds, ordered by inclusion. They are the
lower sets of the opposite order. -/
abbrev Propositions (W : Type v) [Preorder W] := LowerSet Wᵒᵈ

/-- The value of an implication: the worlds from which every later world in `S` is in `T`. -/
theorem mem_himp_iff {S T : Propositions W} {w : W} :
    OrderDual.toDual w ∈ S ⇨ T ↔
      ∀ v, w ≤ v → OrderDual.toDual v ∈ S → OrderDual.toDual v ∈ T := by
  rw [← LowerSet.Iic_le, le_himp_iff]
  exact ⟨fun h v hv hS => h ⟨OrderDual.toDual_le_toDual.mpr hv, hS⟩,
    fun h x hx => h (OrderDual.ofDual x) hx.1 hx.2⟩

/-- The valuation that takes each atom to the set of worlds at which it is true. -/
def Model.truthValuation (M : Model W Atom) (a : Atom) : Propositions W where
  carrier := {w | M.val (OrderDual.ofDual w) a}
  lower' _ _ h ha := M.mono h ha

/-- The value of a formula is the set of worlds at which it is true. -/
theorem Model.mem_value_truthValuation (M : Model W Atom) {w : W} {φ : Formula Atom} :
    OrderDual.toDual w ∈ φ.value M.truthValuation ↔ M.Forces w φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | disj φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp φ ψ ih₁ ih₂ =>
    refine mem_himp_iff.trans ?_
    simp only [ih₁, ih₂, Model.Forces]

end Kripke

/-- **The finite model property for Heyting algebras**: a formula is a theorem if it has the value
`⊤` in all finite Heyting algebras. -/
theorem derives_iff_finite_heyting {φ : Formula Atom} :
    (∅ : Set (Formula Atom)) ⊢ᵢ φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] [Finite H] (v : Atom → H), φ.value v = ⊤ := by
  classical
  refine ⟨fun h H _ _ v => h.value_eq_top (by simp), fun h => ?_⟩
  rw [← Finset.coe_empty, derives_iff_forces_finite]
  intro W _ _ M x _
  have : Finite (Propositions W) := Finite.of_injective _ SetLike.coe_injective
  rw [← M.mem_value_truthValuation, h]
  exact LowerSet.mem_top

end IntuitionisticLogic
