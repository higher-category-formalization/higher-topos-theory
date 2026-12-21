module

import HigherToposTheory.Chapter5.UndercategoryMappingFiber

/-! The narrow public module supports the original arrows as standard-simplex
maps and provides the actual endpoint restrictions and fiber comparison. -/

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial SSet.modelCategoryQuillen

universe u

example {C : SSet.{u}} [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ C) :
    Fibration (precompositionMap (arrowCone f) y) ∧
      HigherToposTheory.trivialKanFibrations (terminalComparison (arrowCone f) y) :=
  ⟨fibration_precompositionMap _ _, trivialKanFibrations_terminalComparison _ _⟩

example : List Lean.Name :=
  [ ``precompositionFiberIsoOfEdges
  , ``precompositionFiberIso_hom_fst
  , ``compositionSpace_restrict_homEquiv
  , ``terminalComparisonClass_precompositionClass
  , ``originalPointStrict_fst ]
