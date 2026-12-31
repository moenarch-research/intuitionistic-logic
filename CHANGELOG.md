# Changelog

## 0.2.0

* Depends on [modal-logic](https://github.com/moenarch-research/modal-logic) 0.2.0.
* The translation into S4 has its values in `ModalLogic.Formula`, where conjunction and disjunction are abbreviations with negation and implication. S4 is `ModalLogic.System.S4`.
* New: `S4_derives_toModal_iff`, the translation preserves and reflects derivability from premises.
* `S4_toModal_iff` is about `System.S4.Proves`, and `holds_toModal` and `derives_iff_toModal` are about `ModalLogic.Holds` on the frame of a preorder.
* Removed, with what takes their place in modal-logic:
  * `ModalFormula`, `ModalFormula.Holds`: `ModalLogic.Formula`, `ModalLogic.Holds`;
  * `ModalFormula.IsBoolean`, `ModalFormula.IsTautology`, `ModalFormula.isBoolean_holds`: `ModalLogic.BoolVal`, `ModalLogic.Tautology`, `ModalLogic.boolVal_holds`;
  * `S4`, `S4.sound`, `S4_iff_forall_holds`: `System.S4.Proves`, `System.Proves.sound`, `System.proves_iff_valid`;
  * `S4.calculus`, `S4.World`, `S4.isBoolean_mem`, `S4.box_mem_of_derives`, `S4.holds_canonical`: `kCalculus`, `CanonicalWorld`, `CanonicalWorld.boolVal`, `KProves.derives_box`, `holds_canonical_iff`;
  * the module `IntuitionisticLogic.Maximal` with `Calculus`: `ModalLogic.Calculus`, with the same names inside.
* Tests for every definition, and docstrings for the theorems.

## 0.1.0

First version.
