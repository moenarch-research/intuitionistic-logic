/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Deduction
public import Mathlib.Order.Zorn

/-!
# Kripke semantics

A Kripke model is a preordered type of worlds with a valuation that is monotone: an atom that is
true at a world stays true at all later worlds. Implication quantifies over all later worlds.

Completeness is proved with a canonical model, whose worlds are the prime theories ordered by
inclusion. The result is strong: it holds for arbitrary sets of premises.

## Main definitions

* `IntuitionisticLogic.Model`, `IntuitionisticLogic.Model.Forces`: models and truth at a world.
* `IntuitionisticLogic.KripkeEntails`: consequence over all worlds of all models.
* `IntuitionisticLogic.PrimeTheory`: consistent, deductively closed sets with the disjunction
  property.

## Main statements

* `IntuitionisticLogic.Model.Forces.mono`: persistence.
* `IntuitionisticLogic.derives_iff_kripkeEntails`: soundness and strong completeness.
* `IntuitionisticLogic.exists_primeTheory`: a set that does not derive `φ` is contained in a prime
  theory without `φ`.
* `IntuitionisticLogic.kripkeEntails_compact`: compactness of the semantic consequence.

## References

* S. A. Kripke, *Semantical analysis of intuitionistic logic I*, in: Formal Systems and Recursive
  Functions, 1965
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, volume 1, 1988
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v w

open Formula

variable {Atom : Type u}

/-- A Kripke model on the preordered type `W`. -/
@[ext]
structure Model (W : Type v) [Preorder W] (Atom : Type u) where
  /-- `val w a` says that the atom `a` is true at the world `w`. -/
  val : W → Atom → Prop
  /-- Atoms that are true stay true. -/
  mono {w v : W} {a : Atom} : w ≤ v → val w a → val v a

namespace Model

variable {W : Type v} [Preorder W] (M : Model W Atom)

/-- Truth of a formula at a world, also called forcing. -/
def Forces : W → Formula Atom → Prop
  | w, atom a => M.val w a
  | _, falsum => False
  | w, φ ⋏ ψ => Forces w φ ∧ Forces w ψ
  | w, φ ⋎ ψ => Forces w φ ∨ Forces w ψ
  | w, φ ⇒ ψ => ∀ v, w ≤ v → Forces v φ → Forces v ψ

variable {M}

/-- **Persistence**: what is true at a world is true at all later worlds. -/
theorem Forces.mono {w v : W} {φ : Formula Atom} (h : M.Forces w φ) (hwv : w ≤ v) :
    M.Forces v φ := by
  induction φ with
  | atom a => exact M.mono hwv h
  | falsum => exact h
  | conj φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | disj φ ψ ih₁ ih₂ => exact h.imp ih₁ ih₂
  | imp φ ψ _ _ => exact fun u hvu => h u (hwv.trans hvu)

/-- A negation is true where the formula is true at no later world. -/
theorem forces_neg {w : W} {φ : Formula Atom} :
    M.Forces w (∼φ) ↔ ∀ v, w ≤ v → ¬ M.Forces v φ := Iff.rfl

/-- A double negation is true where every later world has a still later one at which the formula is
true. -/
theorem forces_neg_neg {w : W} {φ : Formula Atom} :
    M.Forces w (∼∼φ) ↔ ∀ v, w ≤ v → ∃ u, v ≤ u ∧ M.Forces u φ := by
  simp only [forces_neg, not_forall, not_not, exists_prop]

/-- An equivalence is true where both formulas are true at the same later worlds. -/
theorem forces_iff {w : W} {φ ψ : Formula Atom} :
    M.Forces w (φ.iff ψ) ↔ ∀ v, w ≤ v → (M.Forces v φ ↔ M.Forces v ψ) :=
  ⟨fun h v hv => ⟨h.1 v hv, h.2 v hv⟩, fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩

/-- Truth depends only on the worlds that are later than the given one: an order embedding with an
upward closed image that respects the atoms preserves truth. More generally this holds for bounded
morphisms. -/
theorem forces_iff_of_boundedMorphism {W' : Type w} [Preorder W'] {M' : Model W' Atom} (f : W → W')
    (hmono : Monotone f) (hback : ∀ w v', f w ≤ v' → ∃ v, w ≤ v ∧ f v = v')
    (hval : ∀ w a, M.val w a ↔ M'.val (f w) a) (w : W) (φ : Formula Atom) :
    M.Forces w φ ↔ M'.Forces (f w) φ := by
  induction φ generalizing w with
  | atom a => exact hval w a
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | disj φ ψ ih₁ ih₂ => exact or_congr (ih₁ w) (ih₂ w)
  | imp φ ψ ih₁ ih₂ =>
    refine ⟨fun h v' hv' hφ => ?_, fun h v hv hφ => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hback w v' hv'
      exact (ih₂ v).mp (h v hv ((ih₁ v).mpr hφ))
    · exact (ih₂ v).mpr (h (f v) (hmono hv) ((ih₁ v).mp hφ))

/-- **Soundness**: truth at a world is closed under derivations. -/
theorem forces_of_derives {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : Γ ⊢ᵢ φ) {w : W}
    (hΓ : ∀ γ ∈ Γ, M.Forces w γ) : M.Forces w φ := by
  induction h generalizing w with
  | hyp h => exact hΓ _ h
  | exFalso _ ih => exact (ih hΓ).elim
  | conjIntro _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ, ih₂ hΓ⟩
  | conjLeft _ ih => exact (ih hΓ).1
  | conjRight _ ih => exact (ih hΓ).2
  | disjLeft _ ih => exact .inl (ih hΓ)
  | disjRight _ ih => exact .inr (ih hΓ)
  | disjElim _ _ _ ih₁ ih₂ ih₃ =>
    exact (ih₁ hΓ).elim (fun h => ih₂ (Set.forall_mem_insert.mpr ⟨h, hΓ⟩))
      fun h => ih₃ (Set.forall_mem_insert.mpr ⟨h, hΓ⟩)
  | impIntro _ ih =>
    exact fun v hv h => ih (Set.forall_mem_insert.mpr ⟨h, fun γ hγ => (hΓ γ hγ).mono hv⟩)
  | impElim _ _ ih₁ ih₂ => exact ih₁ hΓ w le_rfl (ih₂ hΓ)

/-- The model with a single world, which is classical. -/
def point (v : Atom → Prop) : Model Unit Atom := ⟨fun _ => v, fun _ => id⟩

/-- In a model with a single world truth is classical truth. -/
theorem forces_point (v : Atom → Prop) (w : Unit) (φ : Formula Atom) :
    (point v).Forces w φ ↔ φ.eval v := by
  induction φ with
  | atom a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | disj φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp φ ψ ih₁ ih₂ => exact ⟨fun h hφ => ih₂.mp (h () le_rfl (ih₁.mpr hφ)),
      fun h _ _ hφ => ih₂.mpr (h (ih₁.mp hφ))⟩

end Model

/-- Kripke consequence: `φ` is true at every world of every model at which all members of `Γ` are
true. The worlds range over types in the universe `w`. -/
def KripkeEntails (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ (W : Type w) [Preorder W] (M : Model W Atom) (x : W),
    (∀ γ ∈ Γ, M.Forces x γ) → M.Forces x φ

/-- Intuitionistic derivations are classically correct. -/
theorem Derives.classicallyEntails {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : Γ ⊢ᵢ φ) :
    ClassicallyEntails Γ φ := fun v hv =>
  (Model.forces_point v () φ).mp
    (Model.forces_of_derives h fun γ hγ => (Model.forces_point v () γ).mpr (hv γ hγ))

/-- Intuitionistic logic is consistent. -/
theorem not_derives_falsum : ¬ (∅ : Set (Formula Atom)) ⊢ᵢ falsum :=
  fun h => h.classicallyEntails (fun _ => True) (by simp)

/-! ### Prime theories -/

/-- A prime theory: a consistent and deductively closed set of formulas that contains a disjunction
only if it contains one of its parts. -/
structure PrimeTheory (Atom : Type u) where
  /-- The formulas of the theory. -/
  carrier : Set (Formula Atom)
  /-- What is derivable belongs to the theory. -/
  closed {φ : Formula Atom} : carrier ⊢ᵢ φ → φ ∈ carrier
  /-- Falsity does not belong to the theory. -/
  consistent : falsum ∉ carrier
  /-- One part of each disjunction belongs to the theory. -/
  prime {φ ψ : Formula Atom} : φ ⋎ ψ ∈ carrier → φ ∈ carrier ∨ ψ ∈ carrier

namespace PrimeTheory

/-- Prime theories are ordered by inclusion. -/
instance : PartialOrder (PrimeTheory Atom) :=
  PartialOrder.lift carrier fun S T h => by cases S; cases T; congr

theorem le_def {S T : PrimeTheory Atom} : S ≤ T ↔ S.carrier ⊆ T.carrier := Iff.rfl

variable {T : PrimeTheory Atom} {φ ψ : Formula Atom}

/-- A prime theory contains a conjunction if and only if it contains both parts. -/
theorem conj_mem_iff : φ ⋏ ψ ∈ T.carrier ↔ φ ∈ T.carrier ∧ ψ ∈ T.carrier :=
  ⟨fun h => ⟨T.closed (.conjLeft (.hyp h)), T.closed (.conjRight (.hyp h))⟩,
    fun h => T.closed (.conjIntro (.hyp h.1) (.hyp h.2))⟩

/-- A prime theory contains a disjunction if and only if it contains one of the parts. -/
theorem disj_mem_iff : φ ⋎ ψ ∈ T.carrier ↔ φ ∈ T.carrier ∨ ψ ∈ T.carrier :=
  ⟨T.prime, fun h => h.elim (fun h => T.closed (.disjLeft (.hyp h)))
    fun h => T.closed (.disjRight (.hyp h))⟩

end PrimeTheory

/-- A set that does not derive `φ` is contained in a prime theory that is as large as possible among
the sets that do not derive `φ`. -/
theorem exists_maximal_primeTheory {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : ¬ Γ ⊢ᵢ φ) :
    ∃ T : PrimeTheory Atom, Γ ⊆ T.carrier ∧ φ ∉ T.carrier ∧
      ∀ ψ ∉ T.carrier, insert ψ T.carrier ⊢ᵢ φ := by
  obtain ⟨M, hΓ, hM⟩ := zorn_subset_nonempty {Δ | ¬ Δ ⊢ᵢ φ} (fun c hc hchain hne =>
    ⟨⋃₀ c, fun hd => by
      obtain ⟨Δ, hΔ, hf, hd⟩ := hd.exists_finite
      obtain ⟨S, hS, hΔS⟩ :=
        hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hf hΔ
      exact hc hS (hd.weaken hΔS), fun S hS => Set.subset_sUnion_of_mem hS⟩) Γ h
  have key {ψ : Formula Atom} (hψ : ψ ∉ M) : insert ψ M ⊢ᵢ φ := by
    by_contra hc
    exact hψ (hM.le_of_ge hc (Set.subset_insert ψ M) (Set.mem_insert ψ M))
  have hM' : ¬ M ⊢ᵢ φ := hM.prop
  refine ⟨⟨M, fun {ψ} hψ => ?_, fun hf => hM' (.exFalso (.hyp hf)), fun {ψ χ} hd => ?_⟩, hΓ,
    fun hφ => hM' (.hyp hφ), fun ψ => key⟩
  · by_contra hc
    exact hM' ((key hc).cut_insert hψ)
  · by_contra hc
    rw [not_or] at hc
    exact hM' (.disjElim (.hyp hd) (key hc.1) (key hc.2))

/-- The **prime extension lemma**: a set that does not derive `φ` is contained in a prime theory to
which `φ` does not belong. -/
theorem exists_primeTheory {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : ¬ Γ ⊢ᵢ φ) :
    ∃ T : PrimeTheory Atom, Γ ⊆ T.carrier ∧ φ ∉ T.carrier :=
  let ⟨T, hT, hφ, _⟩ := exists_maximal_primeTheory h
  ⟨T, hT, hφ⟩

/-- An implication belongs to a prime theory if and only if every larger prime theory that contains
the antecedent contains the consequent. -/
theorem PrimeTheory.imp_mem_iff {T : PrimeTheory Atom} {φ ψ : Formula Atom} :
    φ ⇒ ψ ∈ T.carrier ↔ ∀ S : PrimeTheory Atom, T ≤ S → φ ∈ S.carrier → ψ ∈ S.carrier := by
  refine ⟨fun h S hTS hφ => S.closed (.impElim (.hyp (hTS h)) (.hyp hφ)), fun h => ?_⟩
  by_contra hc
  obtain ⟨S, hS, hψ⟩ := exists_primeTheory (Γ := insert φ T.carrier) (φ := ψ)
    fun hd => hc (T.closed (.impIntro hd))
  exact hψ (h S ((Set.subset_insert _ _).trans hS) (hS (Set.mem_insert _ _)))

/-! ### The canonical model -/

/-- The canonical model on a set `P` of prime theories. Only upward closed sets `P` are of
interest. -/
def canonicalModel (P : Set (PrimeTheory Atom)) : Model P Atom where
  val T a := atom a ∈ T.1.carrier
  mono h ha := h ha

/-- The **truth lemma**: on an upward closed set of prime theories, truth is membership. -/
theorem forces_canonicalModel {P : Set (PrimeTheory Atom)}
    (hP : ∀ S ∈ P, ∀ T, S ≤ T → T ∈ P) (T : P) (φ : Formula Atom) :
    (canonicalModel P).Forces T φ ↔ φ ∈ T.1.carrier := by
  induction φ generalizing T with
  | atom a => exact Iff.rfl
  | falsum => exact iff_of_false id T.1.consistent
  | conj φ ψ ih₁ ih₂ => exact (and_congr (ih₁ T) (ih₂ T)).trans PrimeTheory.conj_mem_iff.symm
  | disj φ ψ ih₁ ih₂ => exact (or_congr (ih₁ T) (ih₂ T)).trans PrimeTheory.disj_mem_iff.symm
  | imp φ ψ ih₁ ih₂ =>
    rw [PrimeTheory.imp_mem_iff]
    exact ⟨fun h S hTS hφ => (ih₂ ⟨S, hP T T.2 S hTS⟩).mp (h _ hTS ((ih₁ ⟨S, _⟩).mpr hφ)),
      fun h S hTS hφ => (ih₂ S).mpr (h S hTS ((ih₁ S).mp hφ))⟩

/-- Completeness in a sharp form. If `Γ` does not derive `φ`, then `φ` is false at some world of the
canonical model on the prime theories that contain a given subset `Δ` of `Γ`. -/
theorem exists_canonical_countermodel {Γ Δ : Set (Formula Atom)} (hΔ : Δ ⊆ Γ) {φ : Formula Atom}
    (h : ¬ Γ ⊢ᵢ φ) : ∃ T : {T : PrimeTheory Atom | Δ ⊆ T.carrier},
      (∀ γ ∈ Γ, (canonicalModel _).Forces T γ) ∧ ¬ (canonicalModel _).Forces T φ := by
  have hP : ∀ S ∈ {T : PrimeTheory Atom | Δ ⊆ T.carrier}, ∀ T, S ≤ T →
      T ∈ {T : PrimeTheory Atom | Δ ⊆ T.carrier} := fun S hS T hST => Set.Subset.trans hS hST
  obtain ⟨T, hT, hφ⟩ := exists_primeTheory h
  exact ⟨⟨T, hΔ.trans hT⟩, fun γ hγ => (forces_canonicalModel hP _ γ).mpr (hT hγ),
    fun hc => hφ ((forces_canonicalModel hP _ φ).mp hc)⟩

/-- **Soundness and strong completeness** for Kripke models. The set of premises may be infinite. -/
theorem derives_iff_kripkeEntails {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    Γ ⊢ᵢ φ ↔ KripkeEntails.{u, u} Γ φ := by
  refine ⟨fun h W _ M x hx => Model.forces_of_derives h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨T, hT, hφ⟩ := exists_canonical_countermodel (Set.empty_subset Γ) hc
  exact hφ (h _ _ T hT)

/-- **Compactness**: what follows from `Γ` in all Kripke models follows from a finite part. -/
theorem kripkeEntails_compact {Γ : Set (Formula Atom)} {φ : Formula Atom}
    (h : KripkeEntails.{u, u} Γ φ) : ∃ Δ ⊆ Γ, Δ.Finite ∧ KripkeEntails.{u, u} Δ φ := by
  obtain ⟨Δ, hΔ, hf, hd⟩ := (derives_iff_kripkeEntails.mpr h).exists_finite
  exact ⟨Δ, hΔ, hf, derives_iff_kripkeEntails.mp hd⟩

end IntuitionisticLogic
