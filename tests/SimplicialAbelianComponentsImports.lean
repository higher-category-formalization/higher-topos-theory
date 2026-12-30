module

import HigherToposTheory.Chapter4.SimplicialAbelianMooreBoundary

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial
open HigherToposTheory.SimplicialAbelianComponents

universe u

example : List Lean.Name :=
  [ ``underlyingSSet
  , ``vertexGroup
  , ``edgeGroup
  , ``face
  , ``degeneracy
  , ``face_zero_degeneracy
  , ``face_one_degeneracy
  , ``boundarySubgroup
  , ``degreeZeroQuotient
  , ``quotientMap
  , ``quotientMap_eq_iff
  , ``edge_iff
  , ``componentToQuotient
  , ``componentToQuotient_mk
  , ``components_iff
  , ``componentsEquiv
  , ``componentsEquiv_mk
  , ``map_face
  , ``preserves_boundarySubgroup
  , ``quotientHom
  , ``componentsEquiv_natural
  , ``components_iff_exists
  , ``degreeZeroQuotientFunctor
  , ``underlyingFunctor
  , ``componentsNaturalIso
  , ``componentsNaturalIso_hom_app_mk
  , ``mooreBoundary_range_eq_boundarySubgroup
  , ``components_iff_mooreBoundary
  ]

-- The natural isomorphism is on the original component and quotient functors.
example (A : SimplicialObject AddCommGrpCat.{u}) (a : vertexGroup A) :
    componentsNaturalIso.hom.app A (SSet.π₀.mk (X := underlyingSSet A) a) =
      quotientMap A a := rfl

-- The coordinate witness is exactly a normalized Moore chain in degree one.
example (A : SimplicialObject AddCommGrpCat.{u}) (x y : vertexGroup A) :
    SSet.π₀.mk (X := underlyingSSet A) x = SSet.π₀.mk y ↔
      ∃ z : edgeGroup A, face A 1 z = 0 ∧ face A 0 z = y - x :=
  components_iff_exists A x y
