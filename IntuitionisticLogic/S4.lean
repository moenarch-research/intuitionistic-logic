/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Kripke
public import ModalLogic.Completeness

/-!
# The translation into S4

Gödel (1933) read intuitionistic truth as provability and translated intuitionistic formulas into
the modal logic S4. This file uses the variant of the translation that puts a box before atoms and
implications. McKinsey and Tarski proved that the translation is faithful. Here this is proved first
semantically, for consequence on reflexive transitive frames, and then for derivability, also from
premises.

The modal formulas, the system S4 and its completeness are those of the library `ModalLogic`. There
conjunction and disjunction are not primitive: they are abbreviations with negation and implication,
which are classically equivalent. `ModalLogic.holds_conj` and `ModalLogic.holds_disj` say that they
have the usual truth conditions. In the intuitionistic formulas both are primitive.

A reflexive transitive frame is a preorder. The valuations of a modal model need not be monotone.

## Main definitions

* `IntuitionisticLogic.Formula.toModal`: the translation.
* `IntuitionisticLogic.necessaryModel`: the Kripke model that belongs to a modal model.

## Main statements

* `IntuitionisticLogic.derives_iff_toModal`: the translation preserves and reflects consequence.
* `IntuitionisticLogic.S4_derives_toModal_iff`: the translation preserves and reflects derivability
  from premises.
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

open ModalLogic (Frame Holds System)

variable {Atom : Type u}

/-- The **Gödel–McKinsey–Tarski translation** into modal logic, in the variant that puts a box
before atoms and implications and leaves falsity, conjunction and disjunction as they are. The
conjunction and the disjunction on the modal side are those of `ModalLogic.Formula`. Other variants
put a box before every subformula. -/
def Formula.toModal : Formula Atom → ModalLogic.Formula Atom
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
    Holds ⟨(· ≤ ·)⟩ V w φ.toModal ↔ (necessaryModel V).Forces w φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact (ModalLogic.holds_conj ..).trans (and_congr (ih₁ w) (ih₂ w))
  | disj φ ψ ih₁ ih₂ => exact (ModalLogic.holds_disj ..).trans (or_congr (ih₁ w) (ih₂ w))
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
      (∀ γ ∈ Γ, Holds ⟨(· ≤ ·)⟩ V w γ.toModal) → Holds ⟨(· ≤ ·)⟩ V w φ.toModal := by
  constructor
  · intro h W _ V w hw
    rw [holds_toModal]
    exact Model.forces_of_derives h fun γ hγ => (holds_toModal V w γ).mp (hw γ hγ)
  · refine fun h => derives_iff_kripkeEntails.mpr fun W _ M w hw => ?_
    have := h W M.val w fun γ hγ => by
      rw [holds_toModal, necessaryModel_val]
      exact hw γ hγ
    rwa [holds_toModal, necessaryModel_val] at this

/-- **The translation is sound and faithful for derivability in S4**, also from infinitely many
premises. -/
theorem S4_derives_toModal_iff {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    System.S4.Derives (Formula.toModal '' Γ) φ.toModal ↔ Γ ⊢ᵢ φ := by
  rw [System.derives_iff_entails.{u}, derives_iff_toModal]
  constructor
  · exact fun h W _ V w hw =>
      h W ⟨(· ≤ ·)⟩ ⟨le_refl, fun _ _ _ => le_trans⟩ V w (Set.forall_mem_image.mpr hw)
  · intro h W F hF V w hw
    let _ : Preorder W :=
      { le := F.access, le_refl := hF.1, le_trans := fun _ _ _ => hF.2 _ _ _ }
    exact h W V w (Set.forall_mem_image.mp hw)

/-- **Intuitionistic logic is embedded in S4**: a formula is an intuitionistic theorem if and only
if its translation is a theorem of S4. -/
theorem S4_toModal_iff {φ : Formula Atom} :
    System.S4.Proves φ.toModal ↔ (∅ : Set (Formula Atom)) ⊢ᵢ φ := by
  rw [← S4_derives_toModal_iff, Set.image_empty, System.derives_empty_iff]

end IntuitionisticLogic
