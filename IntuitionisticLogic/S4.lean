/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Kripke
public import IntuitionisticLogic.Maximal

/-!
# The translation into S4

Gödel (1933) read intuitionistic truth as provability and translated intuitionistic formulas into
the modal logic S4. This file uses the variant of the translation that puts a box before atoms and
implications. McKinsey and Tarski proved that the translation is faithful. Here this is proved first
semantically, for consequence on reflexive transitive frames, and then for theorems, with a Hilbert
system for S4 that is shown to be sound and complete for these frames.

A reflexive transitive frame is a preorder. The valuations of a modal model need not be monotone.

## Main definitions

* `IntuitionisticLogic.ModalFormula`, `IntuitionisticLogic.ModalFormula.Holds`: modal formulas and
  truth on a preorder.
* `IntuitionisticLogic.S4`: the Hilbert system S4.
* `IntuitionisticLogic.Formula.toModal`: the translation.

## Main statements

* `IntuitionisticLogic.derives_iff_toModal`: the translation preserves and reflects consequence.
* `IntuitionisticLogic.S4_iff_forall_holds`: soundness and completeness of S4.
* `IntuitionisticLogic.S4_toModal_iff`: the translation preserves and reflects theoremhood.

## References

* K. Gödel, *Eine Interpretation des intuitionistischen Aussagenkalküls*, 1933
* J. C. C. McKinsey and A. Tarski, *Some theorems about the sentential calculi of Lewis and
  Heyting*, The Journal of Symbolic Logic 13 (1948)
* A. Chagrov and M. Zakharyaschev, *Modal Logic*, 1997
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v

variable {Atom : Type u}

/-- Formulas of propositional modal logic, with the box as the only modality. -/
inductive ModalFormula (Atom : Type u) where
  /-- An atomic formula. -/
  | atom : Atom → ModalFormula Atom
  /-- Falsity. -/
  | falsum : ModalFormula Atom
  /-- Conjunction. -/
  | conj : ModalFormula Atom → ModalFormula Atom → ModalFormula Atom
  /-- Disjunction. -/
  | disj : ModalFormula Atom → ModalFormula Atom → ModalFormula Atom
  /-- Implication. -/
  | imp : ModalFormula Atom → ModalFormula Atom → ModalFormula Atom
  /-- Necessity. -/
  | box : ModalFormula Atom → ModalFormula Atom
  deriving Repr, DecidableEq

namespace ModalFormula

/-- Truth of a modal formula at a world of a preorder under a valuation `V`. The connectives are
classical. -/
def Holds {W : Type v} [Preorder W] (V : W → Atom → Prop) : W → ModalFormula Atom → Prop
  | w, atom a => V w a
  | _, falsum => False
  | w, conj φ ψ => Holds V w φ ∧ Holds V w ψ
  | w, disj φ ψ => Holds V w φ ∨ Holds V w ψ
  | w, imp φ ψ => Holds V w φ → Holds V w ψ
  | w, box φ => ∀ v, w ≤ v → Holds V v φ

/-- An assignment of truth values to modal formulas that respects the classical connectives. Atoms
and boxes may have any values. -/
structure IsBoolean (t : ModalFormula Atom → Prop) : Prop where
  /-- Falsity is false. -/
  falsum : ¬ t falsum
  /-- The truth table of conjunction. -/
  conj (φ ψ : ModalFormula Atom) : t (conj φ ψ) ↔ t φ ∧ t ψ
  /-- The truth table of disjunction. -/
  disj (φ ψ : ModalFormula Atom) : t (disj φ ψ) ↔ t φ ∨ t ψ
  /-- The truth table of implication. -/
  imp (φ ψ : ModalFormula Atom) : t (imp φ ψ) ↔ (t φ → t ψ)

/-- An instance of a propositional tautology: true under every assignment that respects the
classical connectives. -/
def IsTautology (φ : ModalFormula Atom) : Prop := ∀ t, IsBoolean t → t φ

/-- Truth at a world respects the classical connectives. -/
theorem isBoolean_holds {W : Type v} [Preorder W] (V : W → Atom → Prop) (w : W) :
    IsBoolean (Holds V w) :=
  ⟨id, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end ModalFormula

open ModalFormula

/-! ### The translation -/

/-- The **Gödel–McKinsey–Tarski translation** into modal logic, in the variant that puts a box
before atoms and implications and leaves falsity, conjunction and disjunction as they are. Other
variants put a box before every subformula. -/
def Formula.toModal : Formula Atom → ModalFormula Atom
  | .atom a => .box (.atom a)
  | .falsum => .falsum
  | .conj φ ψ => .conj (toModal φ) (toModal ψ)
  | .disj φ ψ => .disj (toModal φ) (toModal ψ)
  | .imp φ ψ => .box (.imp (toModal φ) (toModal ψ))

/-- The Kripke model in which an atom is true where it is necessary under `V`. -/
def necessaryModel {W : Type v} [Preorder W] (V : W → Atom → Prop) : Model W Atom where
  val w a := ∀ v, w ≤ v → V v a
  mono hwv h u hvu := h u (hwv.trans hvu)

/-- The translation of a formula is true where the formula is true in the necessary model. -/
theorem holds_toModal {W : Type v} [Preorder W] (V : W → Atom → Prop) (w : W) (φ : Formula Atom) :
    Holds V w φ.toModal ↔ (necessaryModel V).Forces w φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | disj φ ψ ih₁ ih₂ => exact or_congr (ih₁ w) (ih₂ w)
  | imp φ ψ ih₁ ih₂ => exact forall₂_congr fun v _ => imp_congr (ih₁ v) (ih₂ v)

/-- Every Kripke model is the necessary model of its own valuation. -/
theorem necessaryModel_val {W : Type v} [Preorder W] (M : Model W Atom) :
    necessaryModel M.val = M := by
  ext w a
  exact ⟨fun h => h w le_rfl, fun h v hv => M.mono hv h⟩

/-- **The translation is sound and faithful for consequence on reflexive transitive frames**
(Gödel, McKinsey and Tarski). -/
theorem derives_iff_toModal {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    Γ ⊢ᵢ φ ↔ ∀ (W : Type u) [Preorder W] (V : W → Atom → Prop) (w : W),
      (∀ γ ∈ Γ, Holds V w γ.toModal) → Holds V w φ.toModal := by
  constructor
  · intro h W _ V w hw
    rw [holds_toModal]
    exact Model.forces_of_derives h fun γ hγ => (holds_toModal V w γ).mp (hw γ hγ)
  · refine fun h => derives_iff_kripkeEntails.mpr fun W _ M w hw => ?_
    have := h W M.val w fun γ hγ => by
      rw [holds_toModal, necessaryModel_val]
      exact hw γ hγ
    rwa [holds_toModal, necessaryModel_val] at this

/-! ### The Hilbert system S4 -/

/-- The theorems of S4. -/
inductive S4 : ModalFormula Atom → Prop
  /-- Propositional tautologies. -/
  | taut {φ : ModalFormula Atom} : IsTautology φ → S4 φ
  /-- K: `□(φ → ψ) → □φ → □ψ`. -/
  | axiomK (φ ψ : ModalFormula Atom) :
    S4 (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- T: `□φ → φ`. -/
  | axiomT (φ : ModalFormula Atom) : S4 (.imp (.box φ) φ)
  /-- 4: `□φ → □□φ`. -/
  | axiom4 (φ : ModalFormula Atom) : S4 (.imp (.box φ) (.box (.box φ)))
  /-- Modus ponens. -/
  | mp {φ ψ : ModalFormula Atom} : S4 (.imp φ ψ) → S4 φ → S4 ψ
  /-- Necessitation. -/
  | nec {φ : ModalFormula Atom} : S4 φ → S4 (.box φ)

/-- S4 is sound for reflexive transitive frames. -/
theorem S4.sound {φ : ModalFormula Atom} (h : S4 φ) {W : Type v} [Preorder W]
    (V : W → Atom → Prop) (w : W) : Holds V w φ := by
  induction h generalizing w with
  | taut h => exact h _ (isBoolean_holds V w)
  | axiomK φ ψ => exact fun h₁ h₂ v hv => h₁ v hv (h₂ v hv)
  | axiomT φ => exact fun h => h w le_rfl
  | axiom4 φ => exact fun h v hv u hu => h u (hv.trans hu)
  | mp _ _ ih₁ ih₂ => exact ih₁ w (ih₂ w)
  | nec _ ih => exact fun v _ => ih v

/-- S4 as a calculus in the sense of `Calculus`. -/
def S4.calculus (Atom : Type u) : Calculus (ModalFormula Atom) where
  bot := .falsum
  imp := .imp
  Thm := S4
  mp := .mp
  weaken φ ψ := .taut fun t ht => by simp only [ht.imp]; tauto
  distrib φ ψ χ := .taut fun t ht => by simp only [ht.imp]; tauto
  dne φ := .taut fun t ht => by simp only [ht.imp, iff_false_intro ht.falsum]; tauto

namespace S4

/-- The worlds of the canonical model: maximal consistent sets. -/
def World (Atom : Type u) : Type u := {T : Set (ModalFormula Atom) // (calculus Atom).IsMaximal T}

/-- A world sees the worlds that contain all of its boxes. -/
instance : Preorder (World Atom) where
  le S T := ∀ φ, .box φ ∈ S.1 → .box φ ∈ T.1
  le_refl _ _ := id
  le_trans _ _ _ h₁ h₂ φ h := h₂ φ (h₁ φ h)

variable {T : Set (ModalFormula Atom)} {φ ψ : ModalFormula Atom}

/-- Membership in a maximal consistent set respects the classical connectives. -/
theorem isBoolean_mem (hT : (calculus Atom).IsMaximal T) : IsBoolean (· ∈ T) := by
  have himp (φ ψ : ModalFormula Atom) : .imp φ ψ ∈ T ↔ (φ ∈ T → ψ ∈ T) := hT.imp_mem_iff
  have htaut {φ : ModalFormula Atom} (h : IsTautology φ) : φ ∈ T := hT.mem_of_thm (.taut h)
  refine ⟨hT.bot_notMem, fun φ ψ => ?_, fun φ ψ => ?_, himp⟩
  · have h₁ := htaut (φ := .imp (.conj φ ψ) φ) fun t ht => by simp only [ht.imp, ht.conj]; tauto
    have h₂ := htaut (φ := .imp (.conj φ ψ) ψ) fun t ht => by simp only [ht.imp, ht.conj]; tauto
    have h₃ := htaut (φ := .imp φ (.imp ψ (.conj φ ψ))) fun t ht => by
      simp only [ht.imp, ht.conj]; tauto
    simp only [himp] at h₁ h₂ h₃
    tauto
  · have h₁ := htaut (φ := .imp φ (.disj φ ψ)) fun t ht => by simp only [ht.imp, ht.disj]; tauto
    have h₂ := htaut (φ := .imp ψ (.disj φ ψ)) fun t ht => by simp only [ht.imp, ht.disj]; tauto
    have h₃ := htaut (φ := .imp (.disj φ ψ) (.imp (.imp φ .falsum) ψ)) fun t ht => by
      simp only [ht.imp, ht.disj, iff_false_intro ht.falsum]; tauto
    simp only [himp] at h₁ h₂ h₃
    tauto

/-- What is derivable from boxes in a maximal consistent set is necessary there. -/
theorem box_mem_of_derives (hT : (calculus Atom).IsMaximal T)
    (h : (calculus Atom).Derives {ψ | ∃ χ, ψ = .box χ ∧ .box χ ∈ T} φ) : .box φ ∈ T := by
  have himp (φ ψ : ModalFormula Atom) : .imp φ ψ ∈ T ↔ (φ ∈ T → ψ ∈ T) := hT.imp_mem_iff
  induction h with
  | hyp h =>
    obtain ⟨χ, rfl, hχ⟩ := h
    exact (himp _ _).mp (hT.mem_of_thm (.axiom4 χ)) hχ
  | thm h => exact hT.mem_of_thm (.nec h)
  | @mp φ ψ _ _ ih₁ ih₂ =>
    exact (himp _ _).mp ((himp _ _).mp (hT.mem_of_thm (.axiomK φ ψ)) ih₁) ih₂

/-- In the canonical model truth is membership. -/
theorem holds_canonical (S : World Atom) (φ : ModalFormula Atom) :
    Holds (fun (S : World Atom) a => .atom a ∈ S.1) S φ ↔ φ ∈ S.1 := by
  induction φ generalizing S with
  | atom a => exact Iff.rfl
  | falsum => exact iff_of_false id S.2.bot_notMem
  | conj φ ψ ih₁ ih₂ => exact (and_congr (ih₁ S) (ih₂ S)).trans ((isBoolean_mem S.2).conj φ ψ).symm
  | disj φ ψ ih₁ ih₂ => exact (or_congr (ih₁ S) (ih₂ S)).trans ((isBoolean_mem S.2).disj φ ψ).symm
  | imp φ ψ ih₁ ih₂ => exact (imp_congr (ih₁ S) (ih₂ S)).trans ((isBoolean_mem S.2).imp φ ψ).symm
  | box φ ih =>
    refine ⟨fun h => ?_, fun h T hST => (ih T).mpr ?_⟩
    · by_contra hc
      obtain ⟨T, hT, hΓ, hφ⟩ := Calculus.exists_isMaximal (mt (box_mem_of_derives S.2) hc)
      exact hφ ((ih ⟨T, hT⟩).mp (h ⟨T, hT⟩ fun χ hχ => hΓ ⟨χ, rfl, hχ⟩))
    · exact ((isBoolean_mem T.2).imp _ _).mp (T.2.mem_of_thm (.axiomT φ)) (hST φ h)

end S4

/-- **S4 is sound and complete** for reflexive transitive frames. -/
theorem S4_iff_forall_holds {φ : ModalFormula Atom} :
    S4 φ ↔ ∀ (W : Type u) [Preorder W] (V : W → Atom → Prop) (w : W), Holds V w φ := by
  refine ⟨fun h W _ V w => h.sound V w, fun h => ?_⟩
  exact (Calculus.thm_iff_forall_mem (C := S4.calculus Atom)).mpr fun T hT =>
    (S4.holds_canonical ⟨T, hT⟩ φ).mp (h _ _ _)

/-- **Intuitionistic logic is embedded in S4**: a formula is an intuitionistic theorem if and only
if its translation is a theorem of S4. -/
theorem S4_toModal_iff {φ : Formula Atom} :
    S4 φ.toModal ↔ (∅ : Set (Formula Atom)) ⊢ᵢ φ := by
  rw [S4_iff_forall_holds, derives_iff_toModal]
  simp

end IntuitionisticLogic
