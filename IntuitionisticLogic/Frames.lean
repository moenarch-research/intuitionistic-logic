/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import IntuitionisticLogic.Classical
public import IntuitionisticLogic.Disjunction

/-!
# Frame correspondence and intermediate logics

A scheme is valid on a preorder if it is true at every world of every model on it. Five classical
principles are matched with the preorders on which they are valid:

| principle | condition on the preorder |
| --- | --- |
| `φ ⋎ ∼φ` | no world has a strictly later one |
| `((φ ⇒ ψ) ⇒ φ) ⇒ φ` (Peirce) | the same |
| `∼φ ⋎ ∼∼φ` | two worlds that are later than a third have a common later world |
| `(φ ⇒ ψ) ⋎ (ψ ⇒ φ)` (Dummett) | two worlds that are later than a third are comparable |
| `(∼φ ⇒ ψ ⋎ χ) ⇒ (∼φ ⇒ ψ) ⋎ (∼φ ⇒ χ)` (Kreisel–Putnam) | see `IsKreiselPutnam` |

Adding all instances of a scheme to intuitionistic logic gives an intermediate logic. It is written
here as derivability from the set of instances, and its theorems are closed under substitution
(`derives_subst_of_forall_mem`). For weak
excluded middle (Jankov's logic KC) and Dummett's scheme (the logic LC) this file proves strong
completeness with respect to the matching preorders. For excluded middle see
`excludedMiddle_derives_iff`.

## Main statements

* `IntuitionisticLogic.valid_excludedMiddle_iff`, `IntuitionisticLogic.valid_peirce_iff`,
  `IntuitionisticLogic.valid_weakEM_iff`, `IntuitionisticLogic.valid_dummett_iff`,
  `IntuitionisticLogic.valid_kreiselPutnam_iff`: the correspondences.
* `IntuitionisticLogic.weakExcludedMiddle_derives_iff`, `IntuitionisticLogic.dummett_derives_iff`:
  completeness of KC and LC.

## References

* M. Dummett, *A propositional calculus with denumerable matrix*, The Journal of Symbolic Logic 24
  (1959)
* A. Chagrov and M. Zakharyaschev, *Modal Logic*, 1997
-/

@[expose] public section

namespace IntuitionisticLogic

universe u v w

open Formula

variable {Atom : Type u} {W : Type v} [Preorder W]

/-! ### Conditions on preorders -/

/-- No world has a strictly later one. On a partial order this says that different worlds are
unrelated. -/
def IsClassical (W : Type v) [Preorder W] : Prop := ∀ w v : W, w ≤ v → v ≤ w

/-- Two worlds that are later than a third have a common later world. -/
def IsConvergent (W : Type v) [Preorder W] : Prop :=
  ∀ w v u : W, w ≤ v → w ≤ u → ∃ t, v ≤ t ∧ u ≤ t

/-- Two worlds that are later than a third are comparable. -/
def IsConnected (W : Type v) [Preorder W] : Prop :=
  ∀ w v u : W, w ≤ v → w ≤ u → v ≤ u ∨ u ≤ v

/-- The condition for the Kreisel–Putnam axiom. If `v` and `u` are later than `w`, then there is a
world `t` between `w` and both of them, such that every world later than `t` has a still later one
that is later than `v` or than `u`. For comparable `v` and `u` this always holds. -/
def IsKreiselPutnam (W : Type v) [Preorder W] : Prop :=
  ∀ w v u : W, w ≤ v → w ≤ u →
    ∃ t, w ≤ t ∧ t ≤ v ∧ t ≤ u ∧ ∀ s, t ≤ s → ∃ s', s ≤ s' ∧ (v ≤ s' ∨ u ≤ s')

/-- `φ` is valid on the preorder `W`: it is true at every world of every model on `W`. -/
def Valid (W : Type v) [Preorder W] (φ : Formula Atom) : Prop :=
  ∀ (M : Model W Atom) (w : W), M.Forces w φ

/-- Theorems are valid on every preorder. -/
theorem Derives.valid {φ : Formula Atom} (h : (∅ : Set (Formula Atom)) ⊢ᵢ φ) : Valid W φ :=
  fun _ _ => Model.forces_of_derives h (by simp)


/-- The model in which the atoms are true on given upward closed sets. -/
def upperModel (S : Atom → UpperSet W) : Model W Atom where
  val w a := w ∈ S a
  mono h ha := (S _).upper h ha

/-- The upward closed set of worlds that are not earlier than `w`. -/
def notBelow (w : W) : UpperSet W where
  carrier := {v | ¬ v ≤ w}
  upper' _ _ h hv h' := hv (h.trans h')

/-- A world belongs to `notBelow w` if and only if it is not earlier than or equal to `w`. -/
theorem mem_notBelow {w v : W} : v ∈ notBelow w ↔ ¬ v ≤ w := Iff.rfl

/-! ### Excluded middle and Peirce's law -/

/-- Peirce's formula. -/
def peirce (φ ψ : Formula Atom) : Formula Atom := ((φ ⇒ ψ) ⇒ φ) ⇒ φ

/-- On classical preorders excluded middle is valid for every formula. -/
theorem IsClassical.valid_excludedMiddle (h : IsClassical W) (φ : Formula Atom) :
    Valid W (φ ⋎ ∼φ) := fun M w => by
  by_cases hφ : M.Forces w φ
  · exact .inl hφ
  · exact .inr fun v hv hv' => hφ (hv'.mono (h w v hv))

/-- On classical preorders Peirce’s formula is valid for all formulas. -/
theorem IsClassical.valid_peirce (h : IsClassical W) (φ ψ : Formula Atom) :
    Valid W (peirce φ ψ) := fun M w v _ hv => by
  by_contra hφ
  exact hφ (hv v le_rfl fun u hu hu' => (hφ (hu'.mono (h v u hu))).elim)

/-- **Excluded middle** for an atom is valid exactly if no world has a strictly later one. -/
theorem valid_excludedMiddle_iff (a : Atom) : Valid W (atom a ⋎ ∼(atom a)) ↔ IsClassical W := by
  refine ⟨fun h w v hwv => ?_, fun h => h.valid_excludedMiddle _⟩
  by_contra hc
  rcases h (upperModel fun _ => notBelow w) w with h | h
  · exact h le_rfl
  · exact h v hwv hc

/-- **Peirce's law** for two different atoms is valid under the same condition. -/
theorem valid_peirce_iff {a b : Atom} (hab : a ≠ b) :
    Valid W (peirce (atom a) (atom b)) ↔ IsClassical W := by
  classical
  refine ⟨fun h w v hwv => ?_, fun h => h.valid_peirce _ _⟩
  by_contra hc
  let M : Model W Atom := upperModel fun c => if c = a then notBelow w else ⊤
  have hM (x : W) : M.Forces x (atom a) ↔ ¬ x ≤ w := by
    simp [M, Model.Forces, upperModel, mem_notBelow]
  refine (hM w).mp (h M w w le_rfl fun u _ hu => ?_) le_rfl
  by_contra hu'
  have huw : u ≤ w := not_not.mp (mt (hM u).mpr hu')
  have := hu v (huw.trans hwv) ((hM v).mpr hc)
  simp [M, Model.Forces, upperModel, hab.symm] at this

/-! ### Weak excluded middle -/

/-- Weak excluded middle. -/
def weakEM (φ : Formula Atom) : Formula Atom := ∼φ ⋎ ∼∼φ

/-- On convergent preorders weak excluded middle is valid for every formula. -/
theorem IsConvergent.valid_weakEM (h : IsConvergent W) (φ : Formula Atom) :
    Valid W (weakEM φ) := fun M w => by
  by_cases hφ : M.Forces w (∼φ)
  · exact .inl hφ
  · simp only [Model.forces_neg, not_forall, not_not] at hφ
    obtain ⟨v, hwv, hv⟩ := hφ
    refine .inr fun u hwu hu => ?_
    obtain ⟨t, hvt, hut⟩ := h w v u hwv hwu
    exact hu t hut (hv.mono hvt)

/-- **Weak excluded middle** corresponds to convergence. -/
theorem valid_weakEM_iff (a : Atom) : Valid W (weakEM (atom a)) ↔ IsConvergent W := by
  refine ⟨fun h w v u hwv hwu => ?_, fun h => h.valid_weakEM _⟩
  rcases h (upperModel fun _ => UpperSet.Ici v) w with h | h
  · exact (h v hwv le_rfl).elim
  · obtain ⟨t, hut, hvt⟩ := Model.forces_neg_neg.mp h u hwu
    exact ⟨t, hvt, hut⟩

/-! ### Dummett's axiom -/

/-- Dummett's formula. -/
def dummett (φ ψ : Formula Atom) : Formula Atom := (φ ⇒ ψ) ⋎ (ψ ⇒ φ)

/-- On connected preorders Dummett’s formula is valid for all formulas. -/
theorem IsConnected.valid_dummett (h : IsConnected W) (φ ψ : Formula Atom) :
    Valid W (dummett φ ψ) := fun M w => by
  by_contra hc
  simp only [dummett, Model.Forces, not_or, not_forall] at hc
  obtain ⟨⟨v, hwv, hv, hv'⟩, u, hwu, hu, hu'⟩ := hc
  rcases h w v u hwv hwu with h | h
  · exact hu' (hv.mono h)
  · exact hv' (hu.mono h)

/-- **Dummett's axiom** corresponds to connectedness. -/
theorem valid_dummett_iff {a b : Atom} (hab : a ≠ b) :
    Valid W (dummett (atom a) (atom b)) ↔ IsConnected W := by
  classical
  refine ⟨fun h w v u hwv hwu => ?_, fun h => h.valid_dummett _ _⟩
  rcases h (upperModel fun c => if c = a then UpperSet.Ici v else UpperSet.Ici u) w with h | h
  · right
    simpa [Model.Forces, upperModel, hab.symm] using h v hwv (by simp [Model.Forces, upperModel])
  · left
    simpa [Model.Forces, upperModel] using h u hwu (by simp [Model.Forces, upperModel, hab.symm])

/-! ### The Kreisel–Putnam axiom -/

/-- The Kreisel–Putnam formula. -/
def kreiselPutnam (φ ψ χ : Formula Atom) : Formula Atom :=
  kreiselPutnamPremise φ ψ χ ⇒ kreiselPutnamConclusion φ ψ χ

/-- On preorders with the Kreisel–Putnam condition the Kreisel–Putnam formula is valid for all
formulas. -/
theorem IsKreiselPutnam.valid (h : IsKreiselPutnam W) (φ ψ χ : Formula Atom) :
    Valid W (kreiselPutnam φ ψ χ) := fun M x w _ hw => by
  by_contra hc
  change ¬ (M.Forces w (∼φ ⇒ ψ) ∨ M.Forces w (∼φ ⇒ χ)) at hc
  simp only [Model.Forces.eq_5, not_or, not_forall] at hc
  obtain ⟨⟨v, hwv, hv, hv'⟩, u, hwu, hu, hu'⟩ := hc
  obtain ⟨t, hwt, htv, htu, ht⟩ := h w v u hwv hwu
  rcases hw t hwt fun s hts hs => by
    obtain ⟨s', hss', h | h⟩ := ht s hts
    exacts [hv s' h (hs.mono hss'), hu s' h (hs.mono hss')] with h | h
  exacts [hv' (h.mono htv), hu' (h.mono htu)]

/-- **The Kreisel–Putnam axiom** for three different atoms corresponds to `IsKreiselPutnam`. -/
theorem valid_kreiselPutnam_iff {a b c : Atom} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Valid W (kreiselPutnam (atom a) (atom b) (atom c)) ↔ IsKreiselPutnam W := by
  classical
  refine ⟨fun h w v u hwv hwu => ?_, fun h => h.valid _ _ _⟩
  let P : UpperSet W :=
    { carrier := {x | ∀ y, x ≤ y → ¬ (v ≤ y ∨ u ≤ y)}
      upper' := fun x x' hx h y hy => h y (hx.trans hy) }
  let M : Model W Atom := upperModel fun d =>
    if d = a then P else if d = b then notBelow v else notBelow u
  have hP (x : W) : M.Forces x (atom a) ↔ ∀ y, x ≤ y → ¬ (v ≤ y ∨ u ≤ y) := by
    simp only [M, Model.Forces, upperModel, ite_true]
    exact Iff.rfl
  have hQ (x : W) : M.Forces x (atom b) ↔ ¬ x ≤ v := by
    simp [M, Model.Forces, upperModel, hab.symm, mem_notBelow]
  have hR (x : W) : M.Forces x (atom c) ↔ ¬ x ≤ u := by
    simp [M, Model.Forces, upperModel, hac.symm, hbc.symm, mem_notBelow]
  have hneg (x : W) :
      M.Forces x (∼(atom a)) ↔ ∀ s, x ≤ s → ∃ s', s ≤ s' ∧ (v ≤ s' ∨ u ≤ s') := by
    simp only [Model.forces_neg, hP, not_forall, not_not, exists_prop]
  by_contra hc
  have hw : M.Forces w (kreiselPutnamPremise (atom a) (atom b) (atom c)) := fun t hwt ht => by
    by_contra hc'
    change ¬ (M.Forces t (atom b) ∨ M.Forces t (atom c)) at hc'
    rw [hQ, hR, not_or, not_not, not_not] at hc'
    exact hc ⟨t, hwt, hc'.1, hc'.2, (hneg t).mp ht⟩
  rcases h M w w le_rfl hw with h | h
  · exact (hQ v).mp (h v hwv ((hneg v).mpr fun s hs => ⟨s, le_rfl, .inl hs⟩)) le_rfl
  · exact (hR u).mp (h u hwu ((hneg u).mpr fun s hs => ⟨s, le_rfl, .inr hs⟩)) le_rfl

/-! ### Completeness of KC and LC -/

/-- All instances of weak excluded middle. Added to intuitionistic logic they give KC. -/
def weakExcludedMiddle (Atom : Type u) : Set (Formula Atom) := Set.range weakEM

/-- All instances of Dummett's axiom. Added to intuitionistic logic they give LC. -/
def dummettAxioms (Atom : Type u) : Set (Formula Atom) :=
  Set.range fun x : Formula Atom × Formula Atom => dummett x.1 x.2

/-- If a derivation uses premises from a prime theory, one of its members can do their work. -/
theorem PrimeTheory.exists_insert_derives {T : PrimeTheory Atom} {Γ : Set (Formula Atom)}
    {φ : Formula Atom} (h : T.carrier ∪ Γ ⊢ᵢ φ) : ∃ χ ∈ T.carrier, insert χ Γ ⊢ᵢ φ := by
  obtain ⟨Δ, hΔ, hf, hd⟩ := h.exists_finite
  have key : ∃ χ ∈ T.carrier, ∀ δ ∈ Δ, insert χ Γ ⊢ᵢ δ := by
    clear hd
    induction Δ, hf using Set.Finite.induction_on with
    | empty => exact ⟨verum, T.closed (.impIntro .head), by simp⟩
    | @insert δ Δ _ _ ih =>
      obtain ⟨χ, hχ, h⟩ := ih ((Set.subset_insert δ Δ).trans hΔ)
      rcases hΔ (Set.mem_insert δ Δ) with hδ | hδ
      · refine ⟨χ ⋏ δ, PrimeTheory.conj_mem_iff.mpr ⟨hχ, hδ⟩, Set.forall_mem_insert.mpr
          ⟨.conjRight .head, fun ε hε => (h ε hε).cut ?_⟩⟩
        exact Set.forall_mem_insert.mpr ⟨.conjLeft .head, fun γ hγ => .hyp (.inr hγ)⟩
      · exact ⟨χ, hχ, Set.forall_mem_insert.mpr ⟨.hyp (.inr hδ), h⟩⟩
  obtain ⟨χ, hχ, h⟩ := key
  exact ⟨χ, hχ, hd.cut h⟩

/-- **KC is sound and strongly complete** for convergent preorders. -/
theorem weakExcludedMiddle_derives_iff {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    weakExcludedMiddle Atom ∪ Γ ⊢ᵢ φ ↔ ∀ (W : Type u) [Preorder W], IsConvergent W →
      ∀ (M : Model W Atom) (x : W), (∀ γ ∈ Γ, M.Forces x γ) → M.Forces x φ := by
  constructor
  · refine fun h W _ hW M x hx => Model.forces_of_derives h ?_
    rintro _ (⟨ψ, rfl⟩ | hγ)
    exacts [hW.valid_weakEM ψ M x, hx _ hγ]
  · intro h
    by_contra hc
    obtain ⟨T, hT, hφ⟩ := exists_canonical_countermodel Set.subset_union_left hc
    refine hφ (h _ ?_ _ T fun γ hγ => hT γ (.inr hγ))
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ (hXY : X ≤ Y) (hXZ : X ≤ Z)
    have hcons : ¬ Y.carrier ∪ Z.carrier ⊢ᵢ falsum := by
      intro hd
      obtain ⟨χ, hχ, hd⟩ := PrimeTheory.exists_insert_derives hd
      rcases X.prime (hX ⟨χ, rfl⟩) with hn | hn
      · exact Y.consistent (Y.closed (.impElim (.hyp (hXY hn)) (.hyp hχ)))
      · exact Z.consistent (Z.closed (.impElim (.hyp (hXZ hn)) (.impIntro hd)))
    obtain ⟨U, hU, -⟩ := exists_primeTheory hcons
    have hYU : Y ≤ U := Set.subset_union_left.trans hU
    exact ⟨⟨U, Set.Subset.trans hY hYU⟩, hYU, Set.subset_union_right.trans hU⟩

/-- **LC is sound and strongly complete** for connected preorders. Dummett (1959) proved
completeness for an infinite truth table. -/
theorem dummett_derives_iff {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    dummettAxioms Atom ∪ Γ ⊢ᵢ φ ↔ ∀ (W : Type u) [Preorder W], IsConnected W →
      ∀ (M : Model W Atom) (x : W), (∀ γ ∈ Γ, M.Forces x γ) → M.Forces x φ := by
  constructor
  · refine fun h W _ hW M x hx => Model.forces_of_derives h ?_
    rintro _ (⟨ψ, rfl⟩ | hγ)
    exacts [hW.valid_dummett _ _ M x, hx _ hγ]
  · intro h
    by_contra hc
    obtain ⟨T, hT, hφ⟩ := exists_canonical_countermodel Set.subset_union_left hc
    refine hφ (h _ ?_ _ T fun γ hγ => hT γ (.inr hγ))
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ (hXY : X ≤ Y) (hXZ : X ≤ Z)
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.mp hc
    obtain ⟨α, hα, hα'⟩ := Set.not_subset.mp h₁
    obtain ⟨β, hβ, hβ'⟩ := Set.not_subset.mp h₂
    rcases X.prime (hX ⟨(α, β), rfl⟩) with h | h
    · exact hβ' (Y.closed (.impElim (.hyp (hXY h)) (.hyp hα)))
    · exact hα' (Z.closed (.impElim (.hyp (hXZ h)) (.hyp hβ)))

/-- **Intermediate logics are closed under substitution.** Let the set `S` of axioms be closed under
substitution, up to derivability. Then so are the theorems that it gives. -/
theorem derives_subst_of_forall_mem {Atom' : Type v} {S : Set (Formula Atom)}
    {S' : Set (Formula Atom')} {φ : Formula Atom} (σ : Atom → Formula Atom')
    (hS : ∀ ψ ∈ S, S' ⊢ᵢ ψ.subst σ) (h : S ⊢ᵢ φ) : S' ⊢ᵢ φ.subst σ :=
  (h.subst σ).cut (Set.forall_mem_image.mpr hS)

/-- The theorems of KC are closed under substitution. -/
theorem weakExcludedMiddle_derives_subst {Atom' : Type v} {φ : Formula Atom}
    (σ : Atom → Formula Atom') (h : weakExcludedMiddle Atom ⊢ᵢ φ) :
    weakExcludedMiddle Atom' ⊢ᵢ φ.subst σ :=
  derives_subst_of_forall_mem σ (Set.forall_mem_range.mpr fun ψ => .hyp ⟨ψ.subst σ, rfl⟩) h

/-- The theorems of LC are closed under substitution. -/
theorem dummettAxioms_derives_subst {Atom' : Type v} {φ : Formula Atom}
    (σ : Atom → Formula Atom') (h : dummettAxioms Atom ⊢ᵢ φ) :
    dummettAxioms Atom' ⊢ᵢ φ.subst σ :=
  derives_subst_of_forall_mem σ
    (Set.forall_mem_range.mpr fun x => .hyp ⟨(x.1.subst σ, x.2.subst σ), rfl⟩) h

/-- LC is at least as strong as KC. -/
theorem derives_weakEM_of_dummett (φ : Formula Atom) : dummettAxioms Atom ⊢ᵢ weakEM φ := by
  rw [← Set.union_empty (dummettAxioms Atom), dummett_derives_iff]
  refine fun W _ hW M x _ => IsConvergent.valid_weakEM (fun w v u hwv hwu => ?_) φ M x
  exact (hW w v u hwv hwu).elim (fun h => ⟨u, h, le_rfl⟩) fun h => ⟨v, le_rfl, h⟩

end IntuitionisticLogic
