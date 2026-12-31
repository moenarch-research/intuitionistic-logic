/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Formula
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Natural deduction and the Hilbert system

`Γ ⊢ᵢ φ` is derivability in natural deduction, where `Γ` is any set of premises. `Hilbert Γ φ` is
derivability from axioms with modus ponens as the only rule. The two agree.

Intermediate logics need no calculus of their own. Derivability in the logic that is axiomatised
over intuitionistic logic by a scheme `S` is `S ∪ Γ ⊢ᵢ φ`, where `S` is the set of all instances of
the scheme. For classical logic the scheme is excluded middle.

## Main definitions

* `IntuitionisticLogic.Derives`: natural deduction, written `Γ ⊢ᵢ φ`.
* `IntuitionisticLogic.Hilbert`: the Hilbert system.

## Main statements

* `IntuitionisticLogic.derives_iff_hilbert`: the two systems are equivalent.
* `IntuitionisticLogic.Derives.cut`, `IntuitionisticLogic.Derives.exists_finite`,
  `IntuitionisticLogic.Derives.subst`: cut, finiteness of derivations, and substitution.

## References

* G. Gentzen, *Untersuchungen über das logische Schließen*, Mathematische Zeitschrift 39 (1935)
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, volume 1, 1988
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

variable {Atom : Type u} {Atom' : Type v}

open Formula

/-! ### Natural deduction -/

/-- Natural deduction for intuitionistic propositional logic. `Derives Γ φ` says that there is a
derivation of `φ` whose open assumptions belong to `Γ`. -/
inductive Derives : Set (Formula Atom) → Formula Atom → Prop
  /-- An assumption. -/
  | hyp {Γ : Set (Formula Atom)} {φ : Formula Atom} : φ ∈ Γ → Derives Γ φ
  /-- Ex falso quodlibet. -/
  | exFalso {Γ : Set (Formula Atom)} {φ : Formula Atom} : Derives Γ falsum → Derives Γ φ
  /-- Conjunction introduction. -/
  | conjIntro {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} :
      Derives Γ φ → Derives Γ ψ → Derives Γ (φ ⋏ ψ)
  /-- Left conjunction elimination. -/
  | conjLeft {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} : Derives Γ (φ ⋏ ψ) → Derives Γ φ
  /-- Right conjunction elimination. -/
  | conjRight {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} : Derives Γ (φ ⋏ ψ) → Derives Γ ψ
  /-- Left disjunction introduction. -/
  | disjLeft {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} : Derives Γ φ → Derives Γ (φ ⋎ ψ)
  /-- Right disjunction introduction. -/
  | disjRight {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} : Derives Γ ψ → Derives Γ (φ ⋎ ψ)
  /-- Disjunction elimination: a proof by cases, which discharges both cases. -/
  | disjElim {Γ : Set (Formula Atom)} {φ ψ χ : Formula Atom} : Derives Γ (φ ⋎ ψ) →
      Derives (insert φ Γ) χ → Derives (insert ψ Γ) χ → Derives Γ χ
  /-- Implication introduction, which discharges the antecedent. -/
  | impIntro {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} :
      Derives (insert φ Γ) ψ → Derives Γ (φ ⇒ ψ)
  /-- Implication elimination: modus ponens. -/
  | impElim {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} :
      Derives Γ (φ ⇒ ψ) → Derives Γ φ → Derives Γ ψ

@[inherit_doc] scoped infix:45 " ⊢ᵢ " => Derives

namespace Derives

variable {Γ Δ : Set (Formula Atom)} {φ ψ χ : Formula Atom}

/-- More premises derive more. -/
theorem weaken (h : Γ ⊢ᵢ φ) (hΔ : Γ ⊆ Δ) : Δ ⊢ᵢ φ := by
  induction h generalizing Δ with
  | hyp h => exact .hyp (hΔ h)
  | exFalso _ ih => exact .exFalso (ih hΔ)
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro (ih₁ hΔ) (ih₂ hΔ)
  | conjLeft _ ih => exact .conjLeft (ih hΔ)
  | conjRight _ ih => exact .conjRight (ih hΔ)
  | disjLeft _ ih => exact .disjLeft (ih hΔ)
  | disjRight _ ih => exact .disjRight (ih hΔ)
  | disjElim _ _ _ ih₁ ih₂ ih₃ =>
    exact .disjElim (ih₁ hΔ) (ih₂ (Set.insert_subset_insert hΔ)) (ih₃ (Set.insert_subset_insert hΔ))
  | impIntro _ ih => exact .impIntro (ih (Set.insert_subset_insert hΔ))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hΔ) (ih₂ hΔ)

/-- The most recent assumption. -/
theorem head : insert φ Γ ⊢ᵢ φ := .hyp (Set.mem_insert φ Γ)

/-- Add one unused premise. -/
theorem lift (h : Γ ⊢ᵢ φ) : insert ψ Γ ⊢ᵢ φ := h.weaken (Set.subset_insert ψ Γ)

/-- The **deduction theorem**, as an equivalence. -/
theorem insert_iff : insert φ Γ ⊢ᵢ ψ ↔ Γ ⊢ᵢ φ ⇒ ψ :=
  ⟨.impIntro, fun h => h.lift.impElim head⟩

/-- **Cut**: premises that are derivable can be dropped. -/
theorem cut (h : Δ ⊢ᵢ φ) (hΔ : ∀ ψ ∈ Δ, Γ ⊢ᵢ ψ) : Γ ⊢ᵢ φ := by
  induction h generalizing Γ with
  | hyp h => exact hΔ _ h
  | exFalso _ ih => exact .exFalso (ih hΔ)
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro (ih₁ hΔ) (ih₂ hΔ)
  | conjLeft _ ih => exact .conjLeft (ih hΔ)
  | conjRight _ ih => exact .conjRight (ih hΔ)
  | disjLeft _ ih => exact .disjLeft (ih hΔ)
  | disjRight _ ih => exact .disjRight (ih hΔ)
  | disjElim _ _ _ ih₁ ih₂ ih₃ =>
    refine .disjElim (ih₁ hΔ) (ih₂ ?_) (ih₃ ?_) <;>
      exact Set.forall_mem_insert.mpr ⟨head, fun ψ hψ => (hΔ ψ hψ).lift⟩
  | impIntro _ ih =>
    exact .impIntro (ih (Set.forall_mem_insert.mpr ⟨head, fun ψ hψ => (hΔ ψ hψ).lift⟩))
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hΔ) (ih₂ hΔ)

/-- A derivable premise can be dropped. -/
theorem cut_insert (h : insert ψ Γ ⊢ᵢ φ) (hψ : Γ ⊢ᵢ ψ) : Γ ⊢ᵢ φ :=
  (insert_iff.mp h).impElim hψ

/-- A derivation uses only finitely many premises. -/
theorem exists_finite (h : Γ ⊢ᵢ φ) : ∃ Δ ⊆ Γ, Δ.Finite ∧ Δ ⊢ᵢ φ := by
  have drop {Γ Δ : Set (Formula Atom)} {φ ψ : Formula Atom} (hΔ : Δ ⊆ insert φ Γ)
      (h : Δ ⊢ᵢ ψ) : insert φ (Δ \ {φ}) ⊢ᵢ ψ ∧ Δ \ {φ} ⊆ Γ := by
    refine ⟨h.weaken fun x hx => ?_, fun x hx => (hΔ hx.1).resolve_left hx.2⟩
    by_cases hxφ : x = φ
    · exact .inl hxφ
    · exact .inr ⟨hx, hxφ⟩
  induction h with
  | @hyp Γ φ h =>
    exact ⟨{φ}, Set.singleton_subset_iff.mpr h, Set.finite_singleton φ, .hyp rfl⟩
  | exFalso _ ih => obtain ⟨Δ, h, hf, hd⟩ := ih; exact ⟨Δ, h, hf, .exFalso hd⟩
  | conjIntro _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, hf₁, hd₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, hf₂, hd₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
      .conjIntro (hd₁.weaken Set.subset_union_left) (hd₂.weaken Set.subset_union_right)⟩
  | conjLeft _ ih => obtain ⟨Δ, h, hf, hd⟩ := ih; exact ⟨Δ, h, hf, .conjLeft hd⟩
  | conjRight _ ih => obtain ⟨Δ, h, hf, hd⟩ := ih; exact ⟨Δ, h, hf, .conjRight hd⟩
  | disjLeft _ ih => obtain ⟨Δ, h, hf, hd⟩ := ih; exact ⟨Δ, h, hf, .disjLeft hd⟩
  | disjRight _ ih => obtain ⟨Δ, h, hf, hd⟩ := ih; exact ⟨Δ, h, hf, .disjRight hd⟩
  | @disjElim Γ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨Δ₁, h₁, hf₁, hd₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, hf₂, hd₂⟩ := ih₂
    obtain ⟨Δ₃, h₃, hf₃, hd₃⟩ := ih₃
    obtain ⟨hd₂, h₂⟩ := drop h₂ hd₂
    obtain ⟨hd₃, h₃⟩ := drop h₃ hd₃
    refine ⟨Δ₁ ∪ (Δ₂ \ {φ} ∪ Δ₃ \ {ψ}), Set.union_subset h₁ (Set.union_subset h₂ h₃),
      hf₁.union (hf₂.sdiff.union hf₃.sdiff), .disjElim (hd₁.weaken Set.subset_union_left)
        (hd₂.weaken (Set.insert_subset_insert ?_)) (hd₃.weaken (Set.insert_subset_insert ?_))⟩
    · exact Set.subset_union_left.trans Set.subset_union_right
    · exact Set.subset_union_right.trans Set.subset_union_right
  | @impIntro Γ φ ψ _ ih =>
    obtain ⟨Δ, h, hf, hd⟩ := ih
    obtain ⟨hd, h⟩ := drop h hd
    exact ⟨Δ \ {φ}, h, hf.sdiff, .impIntro hd⟩
  | impElim _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, hf₁, hd₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, hf₂, hd₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
      .impElim (hd₁.weaken Set.subset_union_left) (hd₂.weaken Set.subset_union_right)⟩

/-- Derivations are closed under substitution. -/
theorem subst (σ : Atom → Formula Atom') (h : Γ ⊢ᵢ φ) :
    Formula.subst σ '' Γ ⊢ᵢ φ.subst σ := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem _ h)
  | exFalso _ ih => exact .exFalso ih
  | conjIntro _ _ ih₁ ih₂ => exact .conjIntro ih₁ ih₂
  | conjLeft _ ih => exact .conjLeft ih
  | conjRight _ ih => exact .conjRight ih
  | disjLeft _ ih => exact .disjLeft ih
  | disjRight _ ih => exact .disjRight ih
  | disjElim _ _ _ ih₁ ih₂ ih₃ =>
    rw [Set.image_insert_eq] at ih₂ ih₃
    exact .disjElim ih₁ ih₂ ih₃
  | impIntro _ ih =>
    rw [Set.image_insert_eq] at ih
    exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂

/-! ### Derived rules -/

/-- Implications compose. -/
theorem trans (h₁ : Γ ⊢ᵢ φ ⇒ ψ) (h₂ : Γ ⊢ᵢ ψ ⇒ χ) : Γ ⊢ᵢ φ ⇒ χ :=
  .impIntro (h₂.lift.impElim (h₁.lift.impElim head))

/-- Double negation introduction. -/
theorem notNot (h : Γ ⊢ᵢ φ) : Γ ⊢ᵢ ∼∼φ := .impIntro (head.impElim h.lift)

/-- The rule of contraposition. -/
theorem contrapose (h : Γ ⊢ᵢ φ ⇒ ψ) : Γ ⊢ᵢ ∼ψ ⇒ ∼φ :=
  .impIntro (.impIntro (head.lift.impElim (h.lift.lift.impElim head)))

/-- The double negation of excluded middle is derivable. -/
theorem notNot_em (φ : Formula Atom) : Γ ⊢ᵢ ∼∼(φ ⋎ ∼φ) :=
  .impIntro (head.impElim (.disjRight (.impIntro (head.lift.impElim (.disjLeft head)))))

end Derives

/-! ### The Hilbert system -/

/-- The axioms of the Hilbert system. -/
inductive HilbertAxiom : Formula Atom → Prop
  /-- Weakening. -/
  | weaken (φ ψ : Formula Atom) : HilbertAxiom (φ ⇒ ψ ⇒ φ)
  /-- Distribution of implication over itself. -/
  | distrib (φ ψ χ : Formula Atom) : HilbertAxiom ((φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ φ ⇒ χ)
  /-- Conjunction introduction. -/
  | conjIntro (φ ψ : Formula Atom) : HilbertAxiom (φ ⇒ ψ ⇒ φ ⋏ ψ)
  /-- Left conjunction elimination. -/
  | conjLeft (φ ψ : Formula Atom) : HilbertAxiom (φ ⋏ ψ ⇒ φ)
  /-- Right conjunction elimination. -/
  | conjRight (φ ψ : Formula Atom) : HilbertAxiom (φ ⋏ ψ ⇒ ψ)
  /-- Left disjunction introduction. -/
  | disjLeft (φ ψ : Formula Atom) : HilbertAxiom (φ ⇒ φ ⋎ ψ)
  /-- Right disjunction introduction. -/
  | disjRight (φ ψ : Formula Atom) : HilbertAxiom (ψ ⇒ φ ⋎ ψ)
  /-- Disjunction elimination. -/
  | disjElim (φ ψ χ : Formula Atom) : HilbertAxiom ((φ ⇒ χ) ⇒ (ψ ⇒ χ) ⇒ φ ⋎ ψ ⇒ χ)
  /-- Ex falso quodlibet. -/
  | exFalso (φ : Formula Atom) : HilbertAxiom (falsum ⇒ φ)

/-- Derivability from the premises `Γ` in the Hilbert system. Modus ponens is the only rule. -/
inductive Hilbert (Γ : Set (Formula Atom)) : Formula Atom → Prop
  /-- Premises are derivable. -/
  | premise {φ : Formula Atom} : φ ∈ Γ → Hilbert Γ φ
  /-- Axioms are derivable. -/
  | ax {φ : Formula Atom} : HilbertAxiom φ → Hilbert Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : Hilbert Γ (φ ⇒ ψ) → Hilbert Γ φ → Hilbert Γ ψ

/-- Every axiom of the Hilbert system is derivable in natural deduction. -/
theorem HilbertAxiom.derives {φ : Formula Atom} (h : HilbertAxiom φ) (Γ : Set (Formula Atom)) :
    Γ ⊢ᵢ φ := by
  open Derives in
  cases h with
  | weaken => exact .impIntro (.impIntro head.lift)
  | distrib =>
    exact .impIntro (.impIntro (.impIntro
      ((head.lift.lift.impElim head).impElim (head.lift.impElim head))))
  | conjIntro => exact .impIntro (.impIntro (.conjIntro head.lift head))
  | conjLeft => exact .impIntro (.conjLeft head)
  | conjRight => exact .impIntro (.conjRight head)
  | disjLeft => exact .impIntro (.disjLeft head)
  | disjRight => exact .impIntro (.disjRight head)
  | disjElim =>
    exact .impIntro (.impIntro (.impIntro (.disjElim head
      (head.lift.lift.lift.impElim head) (head.lift.lift.impElim head))))
  | exFalso => exact .impIntro (.exFalso head)

/-- The deduction theorem for the Hilbert system. -/
theorem Hilbert.deduction {Γ : Set (Formula Atom)} {φ ψ : Formula Atom}
    (h : Hilbert (insert φ Γ) ψ) : Hilbert Γ (φ ⇒ ψ) := by
  induction h with
  | premise h =>
    rcases h with rfl | h
    · exact .mp (.mp (.ax (.distrib _ (falsum ⇒ _) _)) (.ax (.weaken _ _)))
        (.ax (.weaken _ falsum))
    · exact .mp (.ax (.weaken _ _)) (.premise h)
  | ax h => exact .mp (.ax (.weaken _ _)) (.ax h)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax (.distrib _ _ _)) ih₁) ih₂

/-- **Natural deduction and the Hilbert system derive the same formulas** from the same premises. -/
theorem derives_iff_hilbert {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    Γ ⊢ᵢ φ ↔ Hilbert Γ φ := by
  constructor
  · intro h
    induction h with
    | hyp h => exact .premise h
    | exFalso _ ih => exact .mp (.ax (.exFalso _)) ih
    | conjIntro _ _ ih₁ ih₂ => exact .mp (.mp (.ax (.conjIntro _ _)) ih₁) ih₂
    | conjLeft _ ih => exact .mp (.ax (.conjLeft _ _)) ih
    | conjRight _ ih => exact .mp (.ax (.conjRight _ _)) ih
    | disjLeft _ ih => exact .mp (.ax (.disjLeft _ _)) ih
    | disjRight _ ih => exact .mp (.ax (.disjRight _ _)) ih
    | disjElim _ _ _ ih₁ ih₂ ih₃ =>
      exact .mp (.mp (.mp (.ax (.disjElim _ _ _)) ih₂.deduction) ih₃.deduction) ih₁
    | impIntro _ ih => exact ih.deduction
    | impElim _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · intro h
    induction h with
    | premise h => exact .hyp h
    | ax h => exact h.derives Γ
    | mp _ _ ih₁ ih₂ => exact ih₁.impElim ih₂

end IntuitionisticLogic
