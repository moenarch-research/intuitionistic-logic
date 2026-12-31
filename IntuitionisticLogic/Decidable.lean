/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Kripke
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite models and decidability

The truth value of a formula at a world is determined by the atoms and implications among its
subformulas that are true there. So a finite model for a formula can be built from sets of such
atoms and implications. A set is a candidate for a world if it is closed under modus ponens, and
contains an implication whenever it makes the consequent true. A candidate is kept if every
implication that it lacks is refuted at the candidate itself or at a larger one that is kept.

The candidates that are kept form a Kripke model in which truth can be read off from the world, and
this model refutes every non-theorem for which it was built. So intuitionistic logic has the finite
model property, and derivability from finitely many premises is decidable.

The number of candidates is exponential in the number of atoms and implications. The procedure is
meant for small formulas.

## Main definitions

* `IntuitionisticLogic.base`: the atoms and implications on which a formula depends.
* `IntuitionisticLogic.worlds`: the candidates that are kept.
* `IntuitionisticLogic.decidableDerives`: the decision procedure.
* `IntuitionisticLogic.Model.decidableForces`: truth in a given finite model.

## Main statements

* `IntuitionisticLogic.derives_iff_forall_worlds`: the procedure is correct.
* `IntuitionisticLogic.derives_iff_forces_finite`: the **finite model property**.
* `IntuitionisticLogic.exists_countermodel_card_le`: a bound for the number of worlds.
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

open Formula

variable {Atom : Type u} [DecidableEq Atom]

/-- The atoms and the implications among the subformulas of a formula. -/
def base : Formula Atom → Finset (Formula Atom)
  | atom a => {atom a}
  | falsum => ∅
  | φ ⋏ ψ => base φ ∪ base ψ
  | φ ⋎ ψ => base φ ∪ base ψ
  | φ ⇒ ψ => insert (φ ⇒ ψ) (base φ ∪ base ψ)

/-- The truth value of a formula at a world where exactly the atoms and implications in `X` are
true. -/
def peval (X : Finset (Formula Atom)) : Formula Atom → Bool
  | atom a => decide (atom a ∈ X)
  | falsum => false
  | φ ⋏ ψ => peval X φ && peval X ψ
  | φ ⋎ ψ => peval X φ || peval X ψ
  | φ ⇒ ψ => decide (φ ⇒ ψ ∈ X)

/-- For an implication `φ ⇒ ψ`: the set `X` respects modus ponens with it, and contains it if `X`
makes `ψ` true. -/
def localOk (X : Finset (Formula Atom)) : Formula Atom → Bool
  | φ ⇒ ψ => if φ ⇒ ψ ∈ X then !peval X φ || peval X ψ else !peval X ψ
  | _ => true

/-- For an implication `φ ⇒ ψ` that does not belong to `X`: it is refuted at `X` or at a member of
`L` above `X`. -/
def refuted (L : Finset (Finset (Formula Atom))) (X : Finset (Formula Atom)) : Formula Atom → Bool
  | φ ⇒ ψ => decide (φ ⇒ ψ ∈ X ∨ (peval X φ ∧ ¬ peval X ψ) ∨
      ∃ Y ∈ L, X ⊆ Y ∧ peval Y φ ∧ ¬ peval Y ψ)
  | _ => true

/-- The sets of atoms and implications in `S` that respect all implications in `S`. -/
def candidates (S : Finset (Formula Atom)) : Finset (Finset (Formula Atom)) :=
  S.powerset.filter fun X => ∀ φ ∈ S, localOk X φ

/-- The antecedents of the implications in `S`. -/
def antecedents (S : Finset (Formula Atom)) : Finset (Formula Atom) :=
  S.biUnion fun
    | φ ⇒ _ => {φ}
    | _ => ∅

/-- The candidates that are kept after `n` steps, built up from the largest ones. -/
def layer (S : Finset (Formula Atom)) : ℕ → Finset (Finset (Formula Atom))
  | 0 => ∅
  | n + 1 =>
    let L := layer S n
    (candidates S).filter fun X => ∀ φ ∈ S, refuted L X φ

/-- The worlds of the finite model for `S`. A step from a world to a larger one that refutes an
implication makes a new antecedent true, so the number of antecedents bounds the number of steps. -/
def worlds (S : Finset (Formula Atom)) : Finset (Finset (Formula Atom)) :=
  layer S ((antecedents S).card + 1)

/-- `S` contains the atoms and implications on which its members depend. -/
def BaseClosed (S : Finset (Formula Atom)) : Prop := ∀ φ ∈ S, base φ ⊆ S

theorem baseClosed_base (φ : Formula Atom) : BaseClosed (base φ) := by
  induction φ with
  | atom a => simp [BaseClosed, base]
  | falsum => simp [BaseClosed, base]
  | conj φ ψ ih₁ ih₂ | disj φ ψ ih₁ ih₂ =>
    intro χ hχ
    rcases Finset.mem_union.mp hχ with h | h
    · exact (ih₁ χ h).trans Finset.subset_union_left
    · exact (ih₂ χ h).trans Finset.subset_union_right
  | imp φ ψ ih₁ ih₂ =>
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact Finset.Subset.refl _
    refine Finset.Subset.trans ?_ (Finset.subset_insert _ _)
    rcases Finset.mem_union.mp hχ with h | h
    · exact (ih₁ χ h).trans Finset.subset_union_left
    · exact (ih₂ χ h).trans Finset.subset_union_right

/-- The atoms and implications on which finitely many formulas depend. -/
def baseOf (Γ : Finset (Formula Atom)) : Finset (Formula Atom) := Γ.biUnion base

theorem base_subset_baseOf {Γ : Finset (Formula Atom)} {φ : Formula Atom} (h : φ ∈ Γ) :
    base φ ⊆ baseOf Γ := Finset.subset_biUnion_of_mem base h

theorem baseClosed_baseOf (Γ : Finset (Formula Atom)) : BaseClosed (baseOf Γ) := fun φ hφ => by
  obtain ⟨γ, hγ, h⟩ := Finset.mem_biUnion.mp hφ
  exact (baseClosed_base γ φ h).trans (base_subset_baseOf hγ)

theorem BaseClosed.imp {S : Finset (Formula Atom)} (hS : BaseClosed S) {φ ψ : Formula Atom}
    (h : φ ⇒ ψ ∈ S) : base φ ⊆ S ∧ base ψ ⊆ S :=
  Finset.union_subset_iff.mp ((Finset.subset_insert _ _).trans (hS _ h))

section Layer

variable {S X : Finset (Formula Atom)} {n : ℕ}

theorem mem_layer_succ : X ∈ layer S (n + 1) ↔
    X ⊆ S ∧ (∀ φ ∈ S, localOk X φ) ∧ ∀ φ ∈ S, refuted (layer S n) X φ := by
  simp [layer, candidates, and_assoc]

theorem refuted_mono {L L' : Finset (Finset (Formula Atom))} (hL : L ⊆ L') {φ : Formula Atom}
    (h : refuted L X φ) : refuted L' X φ := by
  cases φ with
  | imp φ ψ =>
    simp only [refuted, decide_eq_true_iff] at h ⊢
    exact h.imp_right (Or.imp_right fun ⟨Y, hY, h⟩ => ⟨Y, hL hY, h⟩)
  | _ => rfl

theorem layer_mono (S : Finset (Formula Atom)) : Monotone (layer S) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    intro X hX
    rw [mem_layer_succ] at hX ⊢
    exact ⟨hX.1, hX.2.1, fun φ hφ => refuted_mono ih (hX.2.2 φ hφ)⟩

theorem of_mem_worlds (h : X ∈ worlds S) :
    X ⊆ S ∧ (∀ φ ∈ S, localOk X φ) ∧ ∀ φ ∈ S, refuted (worlds S) X φ :=
  have := mem_layer_succ.mp h
  ⟨this.1, this.2.1, fun φ hφ => refuted_mono (layer_mono S (Nat.le_succ _)) (this.2.2 φ hφ)⟩

end Layer

/-- The finite model for `S`. The worlds are ordered by inclusion. -/
def finiteModel (S : Finset (Formula Atom)) : Model (worlds S) Atom where
  val X a := atom a ∈ X.1
  mono h ha := h ha

/-- In the finite model for `S` truth can be read off from the world. -/
theorem forces_finiteModel {S : Finset (Formula Atom)} (hS : BaseClosed S) (X : worlds S)
    {φ : Formula Atom} (hφ : base φ ⊆ S) :
    (finiteModel S).Forces X φ ↔ peval X.1 φ = true := by
  induction φ generalizing X with
  | atom a => simp [Model.Forces, finiteModel, peval]
  | falsum => exact iff_of_false id Bool.false_ne_true
  | conj φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hφ
    exact (and_congr (ih₁ X h₁) (ih₂ X h₂)).trans (Bool.and_eq_true_iff).symm
  | disj φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hφ
    exact (or_congr (ih₁ X h₁) (ih₂ X h₂)).trans (Bool.or_eq_true_iff).symm
  | imp φ ψ ih₁ ih₂ =>
    have hmem : φ ⇒ ψ ∈ S := hφ (Finset.mem_insert_self _ _)
    have ih₁ := fun Y => ih₁ Y (hS.imp hmem).1
    have ih₂ := fun Y => ih₂ Y (hS.imp hmem).2
    simp only [Model.Forces, ih₁, ih₂, peval, decide_eq_true_iff]
    constructor
    · intro h
      have hr := (of_mem_worlds X.2).2.2 _ hmem
      simp only [refuted, decide_eq_true_iff] at hr
      rcases hr with hr | ⟨h₁, h₂⟩ | ⟨Y, hY, hXY, h₁, h₂⟩
      · exact hr
      · exact absurd (h X le_rfl h₁) h₂
      · exact absurd (h ⟨Y, hY⟩ hXY h₁) h₂
    · intro h Y hXY hY
      have hl := (of_mem_worlds Y.2).2.1 _ hmem
      have hY' : φ ⇒ ψ ∈ Y.1 := hXY h
      simpa [localOk, hY', hY] using hl

open Classical in
/-- The part of a prime theory in `S` gives its members their truth values. -/
theorem PrimeTheory.peval_filter {S : Finset (Formula Atom)} (T : PrimeTheory Atom)
    {φ : Formula Atom} (hφ : base φ ⊆ S) :
    peval (S.filter (· ∈ T.carrier)) φ = true ↔ φ ∈ T.carrier := by
  induction φ with
  | atom a => simpa [peval] using fun _ => hφ (by simp [base])
  | falsum => simpa [peval] using T.consistent
  | conj φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hφ
    rw [peval, Bool.and_eq_true_iff, ih₁ h₁, ih₂ h₂, PrimeTheory.conj_mem_iff]
  | disj φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hφ
    rw [peval, Bool.or_eq_true_iff, ih₁ h₁, ih₂ h₂, PrimeTheory.disj_mem_iff]
  | imp φ ψ _ _ => simpa [peval] using fun _ => hφ (Finset.mem_insert_self _ _)

open Classical in
/-- The part of a prime theory in `S` is a world of the finite model for `S`. -/
theorem PrimeTheory.filter_mem_worlds {S : Finset (Formula Atom)} (hS : BaseClosed S)
    (T : PrimeTheory Atom) : S.filter (· ∈ T.carrier) ∈ worlds S := by
  have key : ∀ (n : ℕ) (T : PrimeTheory Atom),
      ((antecedents S).filter (· ∉ T.carrier)).card ≤ n →
      S.filter (· ∈ T.carrier) ∈ layer S (n + 1) := by
    intro n
    induction n with
    | zero | succ n ih =>
      intro T hT
      rw [mem_layer_succ]
      refine ⟨Finset.filter_subset _ _, fun φ hφ => ?_, fun φ hφ => ?_⟩
      · cases φ with
        | imp φ ψ =>
          have h₁ := T.peval_filter (hS.imp hφ).1
          have h₂ := T.peval_filter (hS.imp hφ).2
          have h₃ : φ ⇒ ψ ∈ T.carrier → φ ∈ T.carrier → ψ ∈ T.carrier :=
            fun h h' => T.closed (.impElim (.hyp h) (.hyp h'))
          have h₄ : ψ ∈ T.carrier → φ ⇒ ψ ∈ T.carrier :=
            fun h => T.closed (.impIntro (.hyp (.inr h)))
          simp only [localOk, Finset.mem_filter, hφ, true_and]
          split
          · next h => simpa [← Bool.not_eq_true, h₁, h₂, ← imp_iff_not_or] using h₃ h
          · next h => simpa [← Bool.not_eq_true, h₂] using mt h₄ h
        | _ => rfl
      · cases φ with
        | imp φ ψ =>
          have h₁ := T.peval_filter (hS.imp hφ).1
          have h₂ := T.peval_filter (hS.imp hφ).2
          simp only [refuted, Finset.mem_filter, hφ, h₁, h₂, true_and, decide_eq_true_iff]
          by_cases hT' : φ ⇒ ψ ∈ T.carrier
          · exact .inl hT'
          right
          by_cases hφT : φ ∈ T.carrier
          · exact .inl ⟨hφT, fun h => hT' (T.closed (.impIntro (.hyp (.inr h))))⟩
          right
          have := mt PrimeTheory.imp_mem_iff.mpr hT'
          simp only [not_forall] at this
          obtain ⟨U, hTU, hφU, hψU⟩ := this
          have h₃ : φ ∈ antecedents S := Finset.mem_biUnion.mpr ⟨_, hφ, Finset.mem_singleton_self φ⟩
          have hlt : ((antecedents S).filter (· ∉ U.carrier)).card <
              ((antecedents S).filter (· ∉ T.carrier)).card := by
            refine Finset.card_lt_card ⟨fun χ hχ => ?_, fun hsub => ?_⟩
            · rw [Finset.mem_filter] at hχ ⊢
              exact ⟨hχ.1, fun h => hχ.2 (hTU h)⟩
            · exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨h₃, hφT⟩))).2 hφU
          first
          | omega
          | refine ⟨_, ih U (by omega), fun χ hχ => ?_, ?_, ?_⟩
            · rw [Finset.mem_filter] at hχ ⊢
              exact ⟨hχ.1, hTU hχ.2⟩
            · exact (U.peval_filter (hS.imp hφ).1).mpr hφU
            · exact mt (U.peval_filter (hS.imp hφ).2).mp hψU
        | _ => rfl
  exact key _ T (Finset.card_filter_le _ _)

/-- The finite model for `S` decides derivability between formulas that depend on `S` only. -/
theorem derives_iff_forall_worlds {S Γ : Finset (Formula Atom)} (hS : BaseClosed S)
    (hΓ : ∀ γ ∈ Γ, base γ ⊆ S) {φ : Formula Atom} (hφ : base φ ⊆ S) :
    (Γ : Set (Formula Atom)) ⊢ᵢ φ ↔ ∀ X ∈ worlds S, (∀ γ ∈ Γ, peval X γ) → peval X φ := by
  refine ⟨fun h X hX hΓX => ?_, fun h => ?_⟩
  · refine (forces_finiteModel hS ⟨X, hX⟩ hφ).mp (Model.forces_of_derives h fun γ hγ => ?_)
    exact (forces_finiteModel hS ⟨X, hX⟩ (hΓ γ hγ)).mpr (hΓX γ hγ)
  · by_contra hc
    obtain ⟨T, hT, hφT⟩ := exists_primeTheory hc
    exact hφT ((T.peval_filter hφ).mp
      (h _ (T.filter_mem_worlds hS) fun γ hγ => (T.peval_filter (hΓ γ hγ)).mpr (hT hγ)))

/-- **Decidability**: whether a formula is derivable from finitely many premises can be computed. -/
instance decidableDerives (Γ : Finset (Formula Atom)) (φ : Formula Atom) :
    Decidable ((Γ : Set (Formula Atom)) ⊢ᵢ φ) :=
  decidable_of_iff _ (derives_iff_forall_worlds (baseClosed_baseOf (insert φ Γ))
    (fun _ hγ => base_subset_baseOf (Finset.mem_insert_of_mem hγ))
    (base_subset_baseOf (Finset.mem_insert_self φ Γ))).symm

/-- Whether a formula is a theorem can be computed. -/
instance decidableDerivesEmpty (φ : Formula Atom) :
    Decidable ((∅ : Set (Formula Atom)) ⊢ᵢ φ) :=
  decidable_of_iff (((∅ : Finset (Formula Atom)) : Set (Formula Atom)) ⊢ᵢ φ) (by simp)

/-- If `φ` is not derivable from the finite set `Γ`, then there is a countermodel with at most `2 ^
n` worlds, where `n` is the number of atoms and implications among the subformulas. -/
theorem exists_countermodel_card_le {Γ : Finset (Formula Atom)} {φ : Formula Atom}
    (h : ¬ (Γ : Set (Formula Atom)) ⊢ᵢ φ) :
    ∃ (W : Type u) (_ : PartialOrder W) (_ : Fintype W) (M : Model W Atom) (x : W),
      Fintype.card W ≤ 2 ^ (baseOf (insert φ Γ)).card ∧
        (∀ γ ∈ Γ, M.Forces x γ) ∧ ¬ M.Forces x φ := by
  have hS := baseClosed_baseOf (insert φ Γ)
  have hΓ : ∀ γ ∈ Γ, base γ ⊆ baseOf (insert φ Γ) :=
    fun _ hγ => base_subset_baseOf (Finset.mem_insert_of_mem hγ)
  have hφ : base φ ⊆ baseOf (insert φ Γ) := base_subset_baseOf (Finset.mem_insert_self φ Γ)
  rw [derives_iff_forall_worlds hS hΓ hφ] at h
  push Not at h
  obtain ⟨X, hX, hΓX, hφX⟩ := h
  refine ⟨worlds (baseOf (insert φ Γ)), inferInstance, inferInstance, finiteModel _, ⟨X, hX⟩, ?_,
    fun γ hγ => (forces_finiteModel hS _ (hΓ γ hγ)).mpr (hΓX γ hγ),
    fun h => hφX ((forces_finiteModel hS _ hφ).mp h)⟩
  rw [Fintype.card_coe, ← Finset.card_powerset]
  exact Finset.card_le_card fun Y hY => Finset.mem_powerset.mpr (of_mem_worlds hY).1

omit [DecidableEq Atom] in
/-- The **finite model property**: for finitely many premises, derivability is truth in all models
on finite partial orders. -/
theorem derives_iff_forces_finite {Γ : Finset (Formula Atom)} {φ : Formula Atom} :
    (Γ : Set (Formula Atom)) ⊢ᵢ φ ↔ ∀ (W : Type u) [PartialOrder W] [Finite W] (M : Model W Atom)
      (x : W), (∀ γ ∈ Γ, M.Forces x γ) → M.Forces x φ := by
  classical
  refine ⟨fun h W _ _ M x hx => Model.forces_of_derives h hx, fun h => ?_⟩
  by_contra hc
  obtain ⟨W, _, _, M, x, -, hx, hφ⟩ := exists_countermodel_card_le hc
  exact hφ (h W M x hx)

/-! ### Truth in a given finite model -/

omit [DecidableEq Atom] in
/-- Truth at a world of a finite model is decidable. This is meant for testing small models. -/
instance Model.decidableForces {W : Type v} [Preorder W] [Fintype W] [DecidableLE W]
    (M : Model W Atom) [∀ w a, Decidable (M.val w a)] :
    ∀ (w : W) (φ : Formula Atom), Decidable (M.Forces w φ)
  | w, atom a => inferInstanceAs (Decidable (M.val w a))
  | _, falsum => inferInstanceAs (Decidable False)
  | w, φ ⋏ ψ =>
    have := decidableForces M w φ
    have := decidableForces M w ψ
    inferInstanceAs (Decidable (M.Forces w φ ∧ M.Forces w ψ))
  | w, φ ⋎ ψ =>
    have := decidableForces M w φ
    have := decidableForces M w ψ
    inferInstanceAs (Decidable (M.Forces w φ ∨ M.Forces w ψ))
  | w, φ ⇒ ψ =>
    have := fun v => decidableForces M v φ
    have := fun v => decidableForces M v ψ
    inferInstanceAs (Decidable (∀ v, w ≤ v → M.Forces v φ → M.Forces v ψ))

end IntuitionisticLogic
