module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.ToposShape.small_uliftFunctor_obj
  , ``HigherToposTheory.ToposShape.small_uliftFunctor_twoStep
  , ``HigherToposTheory.ToposShape.small_op
  , ``HigherToposTheory.ToposShape.uliftTwoStepIso
  , ``HigherToposTheory.ToposShape.uliftTwoStepIso_hom_naturality
  , ``HigherToposTheory.ToposShape.isFiltered_uliftFunctor_obj
  , ``HigherToposTheory.ToposShape.isFiltered_op_ulift
  , ``HigherToposTheory.ToposShape.isFiltered_op_ulift_twoStep
  , ``HigherToposTheory.ToposShape.rTop_admitsCofilteredLimits_and_preservesCofilteredLimits
  , ``HigherToposTheory.ToposShape.rTop_admitsCofilteredLimits_of_smallIndex
  , ``HigherToposTheory.ToposShape.dualizeLTopDiagram
  , ``HigherToposTheory.ToposShape.rTop_admitsCofilteredLimits_of_lTopDiagram
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.apex
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.cast
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.cast_apex
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.apex_eq_app
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.cone_point
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.apex_isInfinityTopos
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.coneVertex
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.isFinal_coneVertex
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.leg
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.trivialKanFibrations_overcategoryRestrict_to_base
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.trivialKanFibrations_overcategoryRestrict_to_apex
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.trivialKanFibrations_mappingSpace_zigzag
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.hasSimplicialHomotopyInverse_mappingSpace_zigzag
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.exists_coneFactorization
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.trivialKanFibrations_factorizationSpace
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.exists_coherentConeFamilyFactorization
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.hasSimplicialHomotopyInverse_representableSectionRestriction
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.areHomotopic_of_areHomotopic_base
  , ``HigherToposTheory.ToposShape.CofilteredRTopLimitCone.nonempty_iso_apex_of_areHomotopic_base
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitCone
  , ``HigherToposTheory.ToposShape.exists_cofilteredRTopLimitCompletion
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitCompletion
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitCompletion_section
  , ``HigherToposTheory.ToposShape.isQuasicategoryLeftAdjoint_cofilteredRTopLimitCompletion
  , ``HigherToposTheory.ToposShape.isFullyFaithful_cofilteredRTopLimitCompletion
  , ``HigherToposTheory.ToposShape.trivialKanFibrations_limitConeRestriction_rTop
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitFunctor
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitConeOfCompletion
  , ``HigherToposTheory.ToposShape.cofilteredRTopLimitFunctor_vertex
  , ``HigherToposTheory.ToposShape.existsUnique_coneHom_of_diagramHom
  , ``HigherToposTheory.ToposShape.inducedApexHom
  , ``HigherToposTheory.ToposShape.inducedApexHom_id
  , ``HigherToposTheory.ToposShape.inducedApexHom_comp
  , ``HigherToposTheory.ToposShape.isIso_inducedApexHom_of_isIso
  , ``HigherToposTheory.ToposShape.reindexCone
  , ``HigherToposTheory.ToposShape.reindexCone_base
  , ``HigherToposTheory.ToposShape.reindexCone_point
  , ``HigherToposTheory.ToposShape.exists_reindexingComparison
  , ``HigherToposTheory.ToposShape.reindexCofilteredRTopLimitCone
  , ``HigherToposTheory.ToposShape.nonempty_iso_apex_of_op_cofinal
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram
  , ``HigherToposTheory.ToposShape.SuppliedRepresentableSliceFunctor
  , ``HigherToposTheory.ToposShape.SuppliedRepresentableSliceFunctor.ofLTop
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram.liftedIndex
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram.small_liftedIndex
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram.isFiltered_liftedIndex_op
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram.inducedRTopDiagram
  , ``HigherToposTheory.ToposShape.CofilteredSpaceDiagram.inducedRTopDiagram_eq
  , ``HigherToposTheory.ToposShape.receiveCofilteredSliceLimit
  , ``HigherToposTheory.ToposShape.receiveCofilteredSliceLimit_iso_of_areHomotopic_sliceFunctor
  , ``HigherToposTheory.ToposShape.receiveCofilteredSliceLimit_iso_of_areHomotopic_diagram
  , ``HigherToposTheory.ToposShape.isCofinal_op_uliftTwoStep
  , ``HigherToposTheory.ToposShape.receiveCofilteredSliceLimit_iso_of_op_cofinal
  ]

open CategoryTheory in
example (P : HigherToposTheory.ToposShape.CofilteredSpaceDiagram.{u})
    (S : HigherToposTheory.ToposShape.SuppliedRepresentableSliceFunctor.{u}) :
    P.inducedRTopDiagram S =
      (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ S.toRTop :=
  rfl

open CategoryTheory in
example (P : HigherToposTheory.ToposShape.CofilteredSpaceDiagram.{u})
    (S : HigherToposTheory.ToposShape.SuppliedRepresentableSliceFunctor.{u}) :
    HigherToposTheory.simplicialLeftConeDiagram.app P.liftedIndex ≫
        (HigherToposTheory.ToposShape.receiveCofilteredSliceLimit P S).cone =
      (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ S.toRTop := by
  rw [(HigherToposTheory.ToposShape.receiveCofilteredSliceLimit P S).cone_base,
    HigherToposTheory.ToposShape.CofilteredSpaceDiagram.inducedRTopDiagram_eq]
