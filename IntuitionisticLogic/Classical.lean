/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Heyting

/-!
# Classical logic inside intuitionistic logic

Classical logic is intuitionistic logic with all instances of excluded middle as additional
premises. Glivenko's theorem says that a formula is a classical consequence of a set of premises if
and only if its double negation is an intuitionistic one. The negative translation of Gödel and
Gentzen turns every classical derivation into an intuitionistic one.

## Main definitions

* `IntuitionisticLogic.excludedMiddle`: the instances of excluded middle.
* `IntuitionisticLogic.Formula.goedelGentzen`: the negative translation.

## Main statements

* `IntuitionisticLogic.glivenko`: Glivenko's theorem, for any set of premises.
* `IntuitionisticLogic.excludedMiddle_derives_iff`: completeness of classical logic.
* `IntuitionisticLogic.goedelGentzen_iff`: the translation is sound and faithful.

## References

* V. Glivenko, *Sur quelques points de la logique de M. Brouwer*, 1929
* K. Gödel, *Zur intuitionistischen Arithmetik und Zahlentheorie*, 1933
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, volume 1, 1988
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

open Formula

variable {Atom : Type u} {Γ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-! ### Glivenko's theorem -/

/-- If `Γ` does not derive `∼φ`, then some assignment of truth values makes `Γ` and `φ` true. -/
theorem exists_eval_of_not_derives_neg (h : ¬ Γ ⊢ᵢ ∼φ) :
    ∃ v : Atom → Prop, (∀ γ ∈ Γ, γ.eval v) ∧ φ.eval v := by
  obtain ⟨T, hT, hf, hmax⟩ := exists_maximal_primeTheory
    (Γ := insert φ Γ) (φ := falsum) fun hd => h (.impIntro hd)
  have key : ∀ ψ : Formula Atom, ψ.eval (fun a => atom a ∈ T.carrier) ↔ ψ ∈ T.carrier := by
    intro ψ
    induction ψ with
    | atom a => exact Iff.rfl
    | falsum => exact iff_of_false id hf
    | conj ψ χ ih₁ ih₂ => exact (and_congr ih₁ ih₂).trans PrimeTheory.conj_mem_iff.symm
    | disj ψ χ ih₁ ih₂ => exact (or_congr ih₁ ih₂).trans PrimeTheory.disj_mem_iff.symm
    | imp ψ χ ih₁ ih₂ =>
      refine (imp_congr ih₁ ih₂).trans ⟨fun h => ?_, fun h hψ =>
        T.closed (.impElim (.hyp h) (.hyp hψ))⟩
      by_cases hψ : ψ ∈ T.carrier
      · exact T.closed (.impIntro (.hyp (.inr (h hψ))))
      · exact T.closed (.impIntro (.exFalso (hmax ψ hψ)))
  exact ⟨_, fun γ hγ => (key γ).mpr (hT (.inr hγ)), (key φ).mpr (hT (.inl rfl))⟩

/-- **Glivenko's theorem**: `φ` follows classically from `Γ` if and only if `Γ` derives `∼∼φ`
intuitionistically. -/
theorem glivenko : Γ ⊢ᵢ ∼∼φ ↔ ClassicallyEntails Γ φ := by
  refine ⟨fun h v hv => not_not.mp (h.classicallyEntails v hv), fun h => ?_⟩
  by_contra hc
  obtain ⟨v, hv, hφ⟩ := exists_eval_of_not_derives_neg hc
  exact hφ (h v hv)

/-- For negated formulas intuitionistic and classical consequence agree. -/
theorem derives_neg_iff : Γ ⊢ᵢ ∼φ ↔ ClassicallyEntails Γ (∼φ) := by
  refine ⟨Derives.classicallyEntails, fun h => ?_⟩
  by_contra hc
  obtain ⟨v, hv, hφ⟩ := exists_eval_of_not_derives_neg hc
  exact h v hv hφ

/-- A set of formulas is intuitionistically consistent if and only if it is classically
satisfiable. -/
theorem not_derives_falsum_iff : ¬ Γ ⊢ᵢ falsum ↔ ∃ v : Atom → Prop, ∀ γ ∈ Γ, γ.eval v := by
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ h => h.classicallyEntails v hv⟩
  obtain ⟨v, hv, -⟩ := exists_eval_of_not_derives_neg (Γ := Γ) (φ := verum)
    fun hc => h (hc.impElim (.impIntro .head))
  exact ⟨v, hv⟩

/-! ### Classical logic as an extension by a scheme -/

/-- All instances `φ ⋎ ∼φ` of excluded middle. -/
def excludedMiddle (Atom : Type u) : Set (Formula Atom) := Set.range fun φ => φ ⋎ ∼φ

/-- **Soundness and completeness of classical logic**, as intuitionistic logic with excluded
middle. -/
theorem excludedMiddle_derives_iff :
    excludedMiddle Atom ∪ Γ ⊢ᵢ φ ↔ ClassicallyEntails Γ φ := by
  constructor
  · refine fun h v hv => h.classicallyEntails v ?_
    rintro _ (⟨ψ, rfl⟩ | hγ)
    exacts [Classical.em _, hv _ hγ]
  · intro h
    have hnn : excludedMiddle Atom ∪ Γ ⊢ᵢ ∼∼φ := (glivenko.mpr h).weaken Set.subset_union_right
    exact .disjElim (.hyp (.inl ⟨φ, rfl⟩)) .head (.exFalso (hnn.lift.impElim .head))

/-! ### The negative translation -/

/-- The **Gödel–Gentzen negative translation**: atoms are doubly negated, and `φ ⋎ ψ` becomes
`∼(∼φ ⋏ ∼ψ)`. The other connectives are kept. -/
def Formula.goedelGentzen : Formula Atom → Formula Atom
  | atom a => ∼∼(atom a)
  | falsum => falsum
  | φ ⋏ ψ => goedelGentzen φ ⋏ goedelGentzen ψ
  | φ ⋎ ψ => ∼(∼(goedelGentzen φ) ⋏ ∼(goedelGentzen ψ))
  | φ ⇒ ψ => goedelGentzen φ ⇒ goedelGentzen ψ

/-- In a Heyting algebra the translation has the value of the double negation. -/
theorem value_goedelGentzen {H : Type v} [HeytingAlgebra H] (v : Atom → H) (φ : Formula Atom) :
    φ.goedelGentzen.value v = (φ.value v)ᶜᶜ := by
  induction φ with
  | atom a => rw [goedelGentzen, value_neg, value_neg]
  | falsum => simp [goedelGentzen, value]
  | conj φ ψ ih₁ ih₂ => rw [goedelGentzen, value, ih₁, ih₂, value, compl_compl_inf_distrib]
  | disj φ ψ ih₁ ih₂ =>
    rw [goedelGentzen, value_neg, value, value_neg, value_neg, ih₁, ih₂, value, compl_compl_compl,
      compl_compl_compl, compl_sup]
  | imp φ ψ ih₁ ih₂ => rw [goedelGentzen, value, ih₁, ih₂, value, compl_compl_himp_distrib]

/-- The translation of `φ` is intuitionistically equivalent to `∼∼φ`. -/
theorem derives_goedelGentzen_iff_neg_neg (Γ : Set (Formula Atom)) (φ : Formula Atom) :
    Γ ⊢ᵢ φ.goedelGentzen.iff (∼∼φ) :=
  derives_iff_heyting.mpr fun H _ v _ => by
    change (φ.goedelGentzen.value v ⇨ (∼∼φ).value v) ⊓ ((∼∼φ).value v ⇨ _) = ⊤
    rw [value_neg, value_neg, value_goedelGentzen, himp_self, inf_top_eq]

/-- Classically the translation changes nothing. -/
theorem eval_goedelGentzen (v : Atom → Prop) (φ : Formula Atom) :
    φ.goedelGentzen.eval v ↔ φ.eval v := by
  induction φ with
  | atom a => exact not_not
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | disj φ ψ ih₁ ih₂ =>
    refine Iff.trans ?_ (or_congr ih₁ ih₂)
    change ¬ (¬ φ.goedelGentzen.eval v ∧ ¬ ψ.goedelGentzen.eval v) ↔ _
    tauto
  | imp φ ψ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- **The negative translation is sound and faithful**: `φ` follows classically from `Γ` if and only
if its translation follows intuitionistically from the translations of the premises. -/
theorem goedelGentzen_iff :
    goedelGentzen '' Γ ⊢ᵢ φ.goedelGentzen ↔ ClassicallyEntails Γ φ := by
  constructor
  · refine fun h v hv => (eval_goedelGentzen v φ).mp (h.classicallyEntails v ?_)
    rintro _ ⟨γ, hγ, rfl⟩
    exact (eval_goedelGentzen v γ).mpr (hv γ hγ)
  · intro h
    have h' : ClassicallyEntails (goedelGentzen '' Γ) φ := fun v hv =>
      h v fun γ hγ => (eval_goedelGentzen v γ).mp (hv _ (Set.mem_image_of_mem _ hγ))
    exact (derives_goedelGentzen_iff_neg_neg _ φ).conjRight.impElim (glivenko.mpr h')

end IntuitionisticLogic
