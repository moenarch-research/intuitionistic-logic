# intuitionistic-logic

[![CI](https://github.com/moenarch-research/intuitionistic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/intuitionistic-logic/actions/workflows/ci.yml)

Intuitionistic propositional logic: natural deduction, Kripke models, Heyting algebras and a decision procedure, in Lean 4 on top of Mathlib and [modal-logic](https://github.com/moenarch-research/modal-logic).

**[Tour with examples](https://moenarch-research.github.io/intuitionistic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/intuitionistic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`IntuitionisticLogic.Formula`](IntuitionisticLogic/Formula.lean) | formulas, substitution, classical truth |
| [`IntuitionisticLogic.Deduction`](IntuitionisticLogic/Deduction.lean) | natural deduction and a Hilbert system, with a proof that they agree |
| [`IntuitionisticLogic.Kripke`](IntuitionisticLogic/Kripke.lean) | Kripke models, soundness and strong completeness, compactness |
| [`IntuitionisticLogic.Decidable`](IntuitionisticLogic/Decidable.lean) | the finite model property with a bound, and a decision procedure |
| [`IntuitionisticLogic.Heyting`](IntuitionisticLogic/Heyting.lean) | strong completeness for Heyting algebras, and finite ones for theorems |
| [`IntuitionisticLogic.Classical`](IntuitionisticLogic/Classical.lean) | Glivenko’s theorem, the negative translation of Gödel and Gentzen, completeness of classical logic |
| [`IntuitionisticLogic.Disjunction`](IntuitionisticLogic/Disjunction.lean) | the disjunction property, also for Harrop premises; a rule that is admissible and not derivable |
| [`IntuitionisticLogic.Frames`](IntuitionisticLogic/Frames.lean) | frame correspondence for five principles, completeness of the intermediate logics KC and LC |
| [`IntuitionisticLogic.S4`](IntuitionisticLogic/S4.lean) | the Gödel–McKinsey–Tarski translation into S4 preserves and reflects derivability, also from premises |

The modal formulas, the system S4 and its completeness are those of `ModalLogic`. Only `IntuitionisticLogic.S4` uses them.

For example:

```lean
theorem glivenko : Γ ⊢ᵢ ∼∼φ ↔ ClassicallyEntails Γ φ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "IntuitionisticLogic"
git = "https://github.com/moenarch-research/intuitionistic-logic"
rev = "v0.2.0"
```

Then `import IntuitionisticLogic`, or a single module. Version 0.2.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The library is about propositional logic. The decision procedure is an instance of `Decidable`, so `decide +kernel` proves theorems and non-theorems. It lists sets of subformulas, their number is exponential, and it is meant for small formulas.

Missing are:

* first-order logic and arithmetic;
* a sequent calculus, cut elimination and normalisation;
* topological semantics, Beth models and realisability;
* completeness of the Kreisel–Putnam logic. Only the condition on frames is here;
* the theorem that the Rieger–Nishimura formulas are all formulas in one atom up to equivalence. A test shows that the first ones are pairwise inequivalent.

## Related work

These Lean 4 projects also treat intuitionistic logic:

* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation): Heyting algebras for propositional and Kripke models for first-order intuitionistic logic, besides classical logic and arithmetic. The archive in [FormalizedFormalLogic/ModalLogic](https://github.com/FormalizedFormalLogic/ModalLogic) covers much of the same ground for propositional logic, and goes further with intermediate logics: Kripke completeness for intuitionistic logic, KC, LC and the Kreisel–Putnam logic, Glivenko’s theorem, the disjunction property, and modal companions, for example S4 and Grz for intuitionistic logic.
* [leanprover/cslib](https://github.com/leanprover/cslib): natural deduction with soundness and completeness for Heyting algebras.
* [DafinaTrufas/Intuitionistic-Logic-Lean](https://github.com/DafinaTrufas/Intuitionistic-Logic-Lean): a Hilbert system with completeness for Kripke models and for Heyting algebras.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers): a collection with, among much else, Glivenko’s theorem and negative translations.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

Some tests compare the decision procedure with a search through all Kripke models on rooted partial orders with at most three worlds, for all formulas of depth at most two in one atom. These tests use `#guard`: the results are computed by Lean’s evaluator and not checked by its kernel. Other tests run the decision procedure with `decide +kernel`, inside the kernel.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* V. Glivenko, *Sur quelques points de la logique de M. Brouwer*, Académie Royale de Belgique, Bulletins de la classe des sciences 15, 1929
* K. Gödel, *Zur intuitionistischen Arithmetik und Zahlentheorie*, 1933
* K. Gödel, *Eine Interpretation des intuitionistischen Aussagenkalküls*, 1933
* G. Gentzen, *Untersuchungen über das logische Schließen*, Mathematische Zeitschrift 39, 1935
* J. C. C. McKinsey and A. Tarski, *Some theorems about the sentential calculi of Lewis and Heyting*, The Journal of Symbolic Logic 13, 1948
* G. Kreisel and H. Putnam, *Eine Unableitbarkeitsbeweismethode für den intuitionistischen Aussagenkalkül*, Archiv für mathematische Logik und Grundlagenforschung 3, 1957
* M. Dummett, *A propositional calculus with denumerable matrix*, The Journal of Symbolic Logic 24, 1959
* R. Harrop, *Concerning formulas of the types A → B ∨ C, A → (Ex)B(x) in intuitionistic formal systems*, The Journal of Symbolic Logic 25, 1960
* S. C. Kleene, *Disjunction and existence under implication in elementary intuitionistic formalisms*, The Journal of Symbolic Logic 27, 1962
* H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics*, 1963
* S. A. Kripke, *Semantical analysis of intuitionistic logic I*, in *Formal Systems and Recursive Functions*, 1965
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, volume 1, 1988
* A. Chagrov and M. Zakharyaschev, *Modal Logic*, 1997

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
