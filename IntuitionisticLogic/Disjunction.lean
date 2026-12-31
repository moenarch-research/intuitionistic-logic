/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Kripke

/-!
# The disjunction property and admissible rules

A derivable disjunction has a derivable part. This holds without premises, and more generally for
premises that are Harrop formulas, that is, formulas in which every disjunction lies in the
antecedent of an implication. The proof uses Kleene's slash.

As a consequence there are rules that are admissible in intuitionistic logic but not derivable: they
lead from theorems to theorems, but the conclusion does not follow from the premise. The example is
the Kreisel–Putnam rule, from `∼φ ⇒ ψ ⋎ χ` to `(∼φ ⇒ ψ) ⋎ (∼φ ⇒ χ)`.

## Main definitions

* `IntuitionisticLogic.Slash`: Kleene's slash, relative to a set of premises.
* `IntuitionisticLogic.Formula.IsHarrop`: Harrop formulas.
* `IntuitionisticLogic.Admissible`: admissible rules with one premise.

## Main statements

* `IntuitionisticLogic.disjunction_property`, `IntuitionisticLogic.harrop_disjunction_property`.
* `IntuitionisticLogic.admissible_kreiselPutnam`, `IntuitionisticLogic.not_derives_kreiselPutnam`.

## References

* S. C. Kleene, *Disjunction and existence under implication in elementary intuitionistic
  formalisms*, The Journal of Symbolic Logic 27 (1962)
* R. Harrop, *Concerning formulas of the types A → B ∨ C, A → (Ex)B(x) in intuitionistic formal
  systems*, The Journal of Symbolic Logic 25 (1960)
* G. Kreisel and H. Putnam, *Eine Unableitbarkeitsbeweismethode für den intuitionistischen
  Aussagenkalkül*, Archiv für mathematische Logik und Grundlagenforschung 3 (1957)
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

open Formula

variable {Atom : Type u} {Γ : Set (Formula Atom)} {φ ψ χ : Formula Atom}

/-! ### The slash -/

/-- Kleene's slash `Γ | φ`, in the variant in which an implication is slashed only if it is
derivable. This variant is often named after Aczel. -/
def Slash (Γ : Set (Formula Atom)) : Formula Atom → Prop
  | atom a => Γ ⊢ᵢ atom a
  | falsum => Γ ⊢ᵢ falsum
  | φ ⋏ ψ => Slash Γ φ ∧ Slash Γ ψ
  | φ ⋎ ψ => Slash Γ φ ∨ Slash Γ ψ
  | φ ⇒ ψ => Γ ⊢ᵢ φ ⇒ ψ ∧ (Slash Γ φ → Slash Γ ψ)

/-- Slashed formulas are derivable. -/
theorem Slash.derives (h : Slash Γ φ) : Γ ⊢ᵢ φ := by
  induction φ with
  | atom a => exact h
  | falsum => exact h
  | conj φ ψ ih₁ ih₂ => exact .conjIntro (ih₁ h.1) (ih₂ h.2)
  | disj φ ψ ih₁ ih₂ => exact h.elim (fun h => .disjLeft (ih₁ h)) fun h => .disjRight (ih₂ h)
  | imp φ ψ _ _ => exact h.1

/-- From an inconsistent set every formula is slashed. -/
theorem slash_of_derives_falsum (h : Γ ⊢ᵢ falsum) (φ : Formula Atom) : Slash Γ φ := by
  induction φ with
  | atom a => exact .exFalso h
  | falsum => exact h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | disj φ ψ ih₁ _ => exact .inl ih₁
  | imp φ ψ _ ih₂ => exact ⟨.exFalso h, fun _ => ih₂⟩

/-- If all premises are slashed, then so is every derivable formula. -/
theorem Derives.slash (h : Γ ⊢ᵢ φ) (hΓ : ∀ γ ∈ Γ, Slash Γ γ) : Slash Γ φ := by
  have h' := derives_iff_hilbert.mp h
  clear h
  induction h' with
  | premise h => exact hΓ _ h
  | mp _ _ ih₁ ih₂ => exact ih₁.2 ih₂
  | ax h =>
    refine ?_
    cases h with
    | weaken φ ψ =>
      refine ⟨(HilbertAxiom.weaken φ ψ).derives Γ, fun hφ =>
        ⟨.impIntro hφ.derives.lift, fun _ => hφ⟩⟩
    | distrib φ ψ χ =>
      refine ⟨(HilbertAxiom.distrib φ ψ χ).derives Γ, fun h₁ => ⟨?_, fun h₂ => ⟨?_, fun h₃ =>
        (h₁.2 h₃).2 (h₂.2 h₃)⟩⟩⟩
      · exact ((HilbertAxiom.distrib φ ψ χ).derives Γ).impElim h₁.1
      · exact (((HilbertAxiom.distrib φ ψ χ).derives Γ).impElim h₁.1).impElim h₂.1
    | conjIntro φ ψ =>
      exact ⟨(HilbertAxiom.conjIntro φ ψ).derives Γ, fun hφ =>
        ⟨.impIntro (.conjIntro hφ.derives.lift .head), fun hψ => ⟨hφ, hψ⟩⟩⟩
    | conjLeft φ ψ => exact ⟨(HilbertAxiom.conjLeft φ ψ).derives Γ, fun h => h.1⟩
    | conjRight φ ψ => exact ⟨(HilbertAxiom.conjRight φ ψ).derives Γ, fun h => h.2⟩
    | disjLeft φ ψ => exact ⟨(HilbertAxiom.disjLeft φ ψ).derives Γ, .inl⟩
    | disjRight φ ψ => exact ⟨(HilbertAxiom.disjRight φ ψ).derives Γ, .inr⟩
    | disjElim φ ψ χ =>
      refine ⟨(HilbertAxiom.disjElim φ ψ χ).derives Γ, fun h₁ => ⟨?_, fun h₂ => ⟨?_, fun h₃ =>
        h₃.elim h₁.2 h₂.2⟩⟩⟩
      · exact ((HilbertAxiom.disjElim φ ψ χ).derives Γ).impElim h₁.1
      · exact (((HilbertAxiom.disjElim φ ψ χ).derives Γ).impElim h₁.1).impElim h₂.1
    | exFalso φ =>
      exact ⟨(HilbertAxiom.exFalso φ).derives Γ, fun h => slash_of_derives_falsum h φ⟩

/-! ### Harrop formulas and the disjunction property -/

/-- A Harrop formula: every disjunction in it lies in the antecedent of an implication. -/
def Formula.IsHarrop : Formula Atom → Prop
  | atom _ => True
  | falsum => True
  | φ ⋏ ψ => IsHarrop φ ∧ IsHarrop ψ
  | _ ⋎ _ => False
  | _ ⇒ ψ => IsHarrop ψ

instance Formula.decidableIsHarrop : (φ : Formula Atom) → Decidable φ.IsHarrop
  | atom _ => inferInstanceAs (Decidable True)
  | falsum => inferInstanceAs (Decidable True)
  | φ ⋏ ψ =>
    have := decidableIsHarrop φ
    have := decidableIsHarrop ψ
    inferInstanceAs (Decidable (φ.IsHarrop ∧ ψ.IsHarrop))
  | _ ⋎ _ => inferInstanceAs (Decidable False)
  | _ ⇒ ψ => decidableIsHarrop ψ

/-- Derivable Harrop formulas are slashed. -/
theorem Formula.IsHarrop.slash (hφ : φ.IsHarrop) (h : Γ ⊢ᵢ φ) : Slash Γ φ := by
  induction φ with
  | atom a => exact h
  | falsum => exact h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1 (.conjLeft h), ih₂ hφ.2 (.conjRight h)⟩
  | disj φ ψ _ _ => exact hφ.elim
  | imp φ ψ _ ih => exact ⟨h, fun h' => ih hφ (h.impElim h'.derives)⟩

/-- The **disjunction property** from premises that are Harrop formulas (Harrop 1960). -/
theorem harrop_disjunction_property (hΓ : ∀ γ ∈ Γ, γ.IsHarrop) (h : Γ ⊢ᵢ φ ⋎ ψ) :
    Γ ⊢ᵢ φ ∨ Γ ⊢ᵢ ψ :=
  (h.slash fun γ hγ => (hΓ γ hγ).slash (.hyp hγ)).imp Slash.derives Slash.derives

/-- The **disjunction property**: if a disjunction is a theorem, then one of its parts is. -/
theorem disjunction_property (h : (∅ : Set (Formula Atom)) ⊢ᵢ φ ⋎ ψ) :
    (∅ : Set (Formula Atom)) ⊢ᵢ φ ∨ (∅ : Set (Formula Atom)) ⊢ᵢ ψ :=
  harrop_disjunction_property (by simp) h

/-- Harrop's rule: a disjunction in the consequent can be split if the antecedent is a Harrop
formula. -/
theorem harrop_rule (hφ : φ.IsHarrop) (h : (∅ : Set (Formula Atom)) ⊢ᵢ φ ⇒ ψ ⋎ χ) :
    (∅ : Set (Formula Atom)) ⊢ᵢ φ ⇒ ψ ∨ (∅ : Set (Formula Atom)) ⊢ᵢ φ ⇒ χ := by
  rw [← Derives.insert_iff] at h
  refine (harrop_disjunction_property ?_ h).imp .impIntro .impIntro
  simpa using hφ

/-! ### Admissible and derivable rules -/

/-- The rule from `φ` to `ψ` is **admissible**: every substitution that turns the premise into a
theorem turns the conclusion into a theorem. The substituted formulas may contain infinitely many
different atoms. The rule is *derivable* if `{φ} ⊢ᵢ ψ`. -/
def Admissible (φ ψ : Formula Atom) : Prop :=
  ∀ σ : Atom → Formula ℕ, (∅ : Set (Formula ℕ)) ⊢ᵢ φ.subst σ → (∅ : Set (Formula ℕ)) ⊢ᵢ ψ.subst σ

/-- Derivable rules are admissible. -/
theorem Derives.admissible (h : {φ} ⊢ᵢ ψ) : Admissible φ ψ := fun σ hφ =>
  (h.subst σ).cut fun χ hχ => by
    rw [Set.image_singleton, Set.mem_singleton_iff] at hχ
    exact hχ ▸ hφ

/-- The premise `∼φ ⇒ ψ ⋎ χ` of the Kreisel–Putnam rule. -/
def kreiselPutnamPremise (φ ψ χ : Formula Atom) : Formula Atom := ∼φ ⇒ ψ ⋎ χ

/-- The conclusion `(∼φ ⇒ ψ) ⋎ (∼φ ⇒ χ)` of the Kreisel–Putnam rule. -/
def kreiselPutnamConclusion (φ ψ χ : Formula Atom) : Formula Atom := (∼φ ⇒ ψ) ⋎ (∼φ ⇒ χ)

/-- **The Kreisel–Putnam rule is admissible.** -/
theorem admissible_kreiselPutnam (φ ψ χ : Formula Atom) :
    Admissible (kreiselPutnamPremise φ ψ χ) (kreiselPutnamConclusion φ ψ χ) := fun σ h =>
  (harrop_rule (φ := ∼(φ.subst σ)) (ψ := ψ.subst σ) (χ := χ.subst σ) trivial h).elim
    .disjLeft .disjRight

/-- A root with `n` unrelated worlds above it. -/
@[ext]
structure Fork (n : ℕ) where
  /-- The number of the upper world, or `none` for the root. -/
  tip : Option (Fin n)
  deriving DecidableEq

/-- The root is below all worlds, and there are no other relations. -/
instance (n : ℕ) : PartialOrder (Fork n) where
  le x y := x.tip = none ∨ x = y
  le_refl _ := .inr rfl
  le_trans := by rintro x y z (h | rfl) h'; exacts [.inl h, h']
  le_antisymm := by
    rintro ⟨x⟩ ⟨y⟩ (h | h) (h' | h')
    exacts [by simp_all, h'.symm, h, h]

/-- The root is below every world. -/
theorem Fork.root_le {n : ℕ} (x : Fork n) : (⟨none⟩ : Fork n) ≤ x := .inl rfl

/-- An upper world is below no other world. -/
theorem Fork.tip_le_iff {n : ℕ} {i : Fin n} {x : Fork n} : ⟨some i⟩ ≤ x ↔ x = ⟨some i⟩ :=
  ⟨fun h => h.elim (by simp) Eq.symm, fun h => .inr h.symm⟩

/-- The model on a fork in which each upper world satisfies its own atom. -/
def forkModel {n : ℕ} (p : Fin n → Atom) : Model (Fork n) Atom where
  val x a := ∃ i, x.tip = some i ∧ p i = a
  mono := by
    rintro x y a (h | rfl) ⟨i, hi, ha⟩
    · simp [h] at hi
    · exact ⟨i, hi, ha⟩

/-- **The Kreisel–Putnam rule is not derivable** for three different atoms. The conclusion does not
even follow from the premise, so the corresponding axiom is not a theorem. -/
theorem not_derives_kreiselPutnam {p : Fin 3 → Atom} (hp : p.Injective) :
    ¬ {kreiselPutnamPremise (atom (p 0)) (atom (p 1)) (atom (p 2))} ⊢ᵢ
      kreiselPutnamConclusion (atom (p 0)) (atom (p 1)) (atom (p 2)) := by
  intro h
  have tip (i j : Fin 3) : (forkModel p).Forces ⟨some i⟩ (atom (p j)) ↔ i = j := by
    simp [Model.Forces, forkModel, hp.eq_iff]
  have neg (i : Fin 3) (hi : i ≠ 0) : (forkModel p).Forces ⟨some i⟩ (∼(atom (p 0))) := by
    intro x hx
    rw [Fork.tip_le_iff.mp hx, tip]
    exact hi
  have := Model.forces_of_derives h (M := forkModel p) (w := ⟨none⟩) (by
    rintro _ rfl ⟨_ | i⟩ _ hx
    · exact absurd ((tip 0 0).mpr rfl) (hx _ (Fork.root_le _))
    · have hi : i ≠ 0 := fun hi => hx _ le_rfl ((tip i 0).mpr hi)
      have : i = 1 ∨ i = 2 := by omega
      exact this.imp (tip i 1).mpr (tip i 2).mpr)
  rcases this with h | h
  · exact absurd ((tip 2 1).mp (h ⟨some 2⟩ (Fork.root_le _) (neg 2 (by decide)))) (by decide)
  · exact absurd ((tip 1 2).mp (h ⟨some 1⟩ (Fork.root_le _) (neg 1 (by decide)))) (by decide)

/-- So admissibility is weaker than derivability in intuitionistic logic. -/
theorem exists_admissible_not_derives :
    ∃ φ ψ : Formula (Fin 3), Admissible φ ψ ∧ ¬ {φ} ⊢ᵢ ψ :=
  ⟨_, _, admissible_kreiselPutnam (atom 0) (atom 1) (atom 2),
    not_derives_kreiselPutnam (p := id) Function.injective_id⟩

end IntuitionisticLogic
