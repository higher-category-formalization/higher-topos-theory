module

import HigherToposTheory.Chapter7.ModuleSheafCohomologyComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open HigherToposTheory.FlasqueCohomology

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.FlasqueCohomology.moduleInjective_isFlasque
  , ``HigherToposTheory.FlasqueCohomology.liftedIntegerModuleEquivalence
  , ``HigherToposTheory.FlasqueCohomology.liftedIntegerSheafEquivalence
  , ``HigherToposTheory.FlasqueCohomology.abelianInjective_isFlasque
  , ``HigherToposTheory.FlasqueCohomology.abelianFlasque_acyclic
  , ``HigherToposTheory.FlasqueCohomology.underlyingAdditive
  , ``HigherToposTheory.FlasqueCohomology.underlyingAdditive_eq_forget₂
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars
  , ``HigherToposTheory.FlasqueCohomology.forgetScalarsIso
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_isLeftAdjoint
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_isRightAdjoint
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_preservesFiniteLimits
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_preservesFiniteColimits
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_additive
  , ``HigherToposTheory.FlasqueCohomology.forgetScalars_isFlasque_iff
  , ``HigherToposTheory.FlasqueCohomology.moduleCoefficient
  , ``HigherToposTheory.FlasqueCohomology.abelianCoefficient
  , ``HigherToposTheory.FlasqueCohomology.integerUnit
  , ``HigherToposTheory.FlasqueCohomology.integerUnit_one
  , ``HigherToposTheory.FlasqueCohomology.coefficientMap
  , ``HigherToposTheory.FlasqueCohomology.homComparison
  , ``HigherToposTheory.FlasqueCohomology.moduleAdj
  , ``HigherToposTheory.FlasqueCohomology.abelianAdj
  , ``HigherToposTheory.FlasqueCohomology.homComparison_adjoint
  , ``HigherToposTheory.FlasqueCohomology.homComparison_bijective
  , ``HigherToposTheory.FlasqueCohomology.extComparison
  , ``HigherToposTheory.FlasqueCohomology.extComparison_mk₀
  , ``HigherToposTheory.FlasqueCohomology.extComparison_comp
  , ``HigherToposTheory.FlasqueCohomology.extComparison_bijective
  , ``HigherToposTheory.FlasqueCohomology.moduleH
  , ``HigherToposTheory.FlasqueCohomology.moduleHMap
  , ``HigherToposTheory.FlasqueCohomology.forgottenInjective_acyclic
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonMap
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonMap_mk₀
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonMap_bijective
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparison
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonMap_natural
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonMap_delta
  , ``HigherToposTheory.FlasqueCohomology.cohomologyComparisonNaturalIso
  , ``HigherToposTheory.FlasqueCohomology.forgottenResolution_isFlasque
  , ``HigherToposTheory.FlasqueCohomology.forgottenResolution_quasiIso
  , ``HigherToposTheory.FlasqueCohomology.forgottenResolution_acyclic
  ]

example (X : TopCat.{u}) (R : Type u) [CommRing R] :
    PreservesFiniteLimits (forgetScalars X R) ∧
      PreservesFiniteColimits (forgetScalars X R) := ⟨inferInstance, inferInstance⟩

example {X : TopCat.{u}} {R : Type u} [CommRing R]
    (F : X.Sheaf (ModuleCat.{u} R)) [Injective F] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H ((forgetScalars X R).obj F) (n + 1)) :=
  forgottenInjective_acyclic F n

noncomputable example {X : TopCat.{u}} {R : Type u} [CommRing R]
    (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    moduleH F n ≃+ CategoryTheory.Sheaf.H ((forgetScalars X R).obj F) n :=
  cohomologyComparison F n
