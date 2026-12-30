module

import HigherToposTheory.Chapter7.ResolutionGlobalSectionCohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open HigherToposTheory.ResolutionGlobalSections

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.ResolutionGlobalSections.scalarCoefficient
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryCoefficient
  , ``HigherToposTheory.ResolutionGlobalSections.scalarGlobalSections
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryGlobalSections
  , ``HigherToposTheory.ResolutionGlobalSections.scalarEvaluation
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryEvaluation
  , ``HigherToposTheory.ResolutionGlobalSections.scalarEvaluation_apply
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryEvaluation_apply
  , ``HigherToposTheory.ResolutionGlobalSections.scalarEvaluation_natural
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryEvaluation_natural
  , ``HigherToposTheory.ResolutionGlobalSections.scalarEvaluationIso
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryEvaluationIso
  , ``HigherToposTheory.ResolutionGlobalSections.scalarGlobalSections_additive
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryGlobalSections_additive
  , ``HigherToposTheory.ResolutionGlobalSections.homResolution
  , ``HigherToposTheory.ResolutionGlobalSections.cycleClass
  , ``HigherToposTheory.ResolutionGlobalSections.extMk_zero_degree_eq_zero_iff
  , ``HigherToposTheory.ResolutionGlobalSections.homResolution_cycle_closed
  , ``HigherToposTheory.ResolutionGlobalSections.homologyExtEquiv
  , ``HigherToposTheory.ResolutionGlobalSections.homologyExtEquiv_cycleClass
  , ``HigherToposTheory.ResolutionGlobalSections.cycleRepMap
  , ``HigherToposTheory.ResolutionGlobalSections.cycleRepMap_val
  , ``HigherToposTheory.ResolutionGlobalSections.cycleClass_eq_π
  , ``HigherToposTheory.ResolutionGlobalSections.cycleClass_naturality
  , ``HigherToposTheory.ResolutionGlobalSections.cycleClass_surjective
  , ``HigherToposTheory.ResolutionGlobalSections.homologyExtEquiv_naturality
  , ``HigherToposTheory.ResolutionGlobalSections.resolutionComplexIso
  , ``HigherToposTheory.ResolutionGlobalSections.resolutionHomologyEquiv
  , ``HigherToposTheory.ResolutionGlobalSections.homResolution_cycle
  , ``HigherToposTheory.ResolutionGlobalSections.homResolution_cycle_val
  , ``HigherToposTheory.ResolutionGlobalSections.resolutionHomologyEquiv_extMk
  , ``HigherToposTheory.ResolutionGlobalSections.resolutionHomologyEquiv_natural
  , ``HigherToposTheory.ResolutionGlobalSections.scalarCohomology
  , ``HigherToposTheory.ResolutionGlobalSections.scalarSectionComplex
  , ``HigherToposTheory.ResolutionGlobalSections.ordinarySectionComplex
  , ``HigherToposTheory.ResolutionGlobalSections.scalarResolutionComplexIso
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryResolutionComplexIso
  , ``HigherToposTheory.ResolutionGlobalSections.scalarResolutionEquiv
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryResolutionEquiv
  , ``HigherToposTheory.ResolutionGlobalSections.scalarResolutionComplexIso_hom_f_apply
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryResolutionComplexIso_hom_f_apply
  , ``HigherToposTheory.ResolutionGlobalSections.scalarResolutionEquiv_extMk
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryResolutionEquiv_extMk
  , ``HigherToposTheory.ResolutionGlobalSections.scalarResolutionEquiv_natural
  , ``HigherToposTheory.ResolutionGlobalSections.ordinaryResolutionEquiv_natural
  ]

-- Both comparisons are on the actual original injective resolution.
noncomputable example {X : TopCat.{u}} {R : Type u} [CommRing R]
    {F : X.Sheaf (ModuleCat.{u} R)} (I : InjectiveResolution F) (n : ℕ) :
    scalarCohomology X R F n ≃+ (scalarSectionComplex X R I).homology n :=
  scalarResolutionEquiv X R I n

noncomputable example {X : TopCat.{u}} {F : X.Sheaf AddCommGrpCat.{u}}
    (I : InjectiveResolution F) (n : ℕ) :
    CategoryTheory.Sheaf.H F n ≃+ (ordinarySectionComplex X I).homology n :=
  ordinaryResolutionEquiv X I n
