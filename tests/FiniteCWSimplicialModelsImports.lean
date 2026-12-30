module

import HigherToposTheory

/-! Public import checks for finite simplicial models of finite CW complexes (HTT 1.2.14.2). -/

open CategoryTheory HigherToposTheory SSet

example : List Lean.Name :=
  [``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_simplicialModel_of_classicalCW,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_simplicialModel_of_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_geometricWeakEquivalence_toSSet_of_classicalCW,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_geometricWeakEquivalence_toSSet_of_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_sSetTopAdj_unit,
    ``HigherToposTheory.FiniteCWSimplicialModels.FiniteGraph.originalGraph_finiteModel]
