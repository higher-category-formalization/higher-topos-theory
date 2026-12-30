module

import HigherToposTheory

/-!
Public API check for `HigherToposTheory.Chapter7.KSpaceConstantRealizationProduct`
(HTT Remark 7.1.5.4).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.kSpaceRealization,
    ``HigherToposTheory.kSpaceRealization_eq_kToTop,
    ``HigherToposTheory.isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated,
    ``HigherToposTheory.isIso_relativeSingularBasisPresheaf_constantRealizationToProduct_of_compactlyGenerated,
    ``HigherToposTheory.constantRealizationToProduct_weakEquivalence_of_compactlyGenerated,
    ``HigherToposTheory.homotopyClassesEquivPi0KFunction,
    ``HigherToposTheory.kFunction_pi0_equiv_paracompact_constantSheaf,
    ``HigherToposTheory.kFunction_pi0_equiv_paracompact_constantSheaf_comp ]
