module

import HigherToposTheory.Chapter7.OrdinaryGroupObjects
import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
import HigherToposTheory.Chapter5.TruncatedObjects

/-!
Import regression test for `HigherToposTheory.Chapter7.OrdinaryGroupObjects` and
`HigherToposTheory.Chapter4.OrdinaryNerveJoinCones`: the public declarations resolve, and a
`module` consumer can read off the terminal degree-zero term from membership in `Grp(N(C))`.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.joinCone
  , ``HigherToposTheory.joinCone_pt
  , ``HigherToposTheory.joinCone_π_app
  , ``HigherToposTheory.nerveConeDiagram_joinCone
  , ``HigherToposTheory.isLimitDiagram_nerveJoin_iff
  , ``HigherToposTheory.nerveSimplicialObject
  , ``HigherToposTheory.faceSquareFunctor
  , ``HigherToposTheory.faceSquareFunctor_obj_left
  , ``HigherToposTheory.faceSquareFunctor_obj_left_face
  , ``HigherToposTheory.faceSquareFunctor_obj_right_face
  , ``HigherToposTheory.faceSquareFunctor_obj_vertex
  , ``HigherToposTheory.faceSquareDiagram_nerveSimplicialObject
  , ``HigherToposTheory.isLimitDiagram_faceSquareDiagram_nerveSimplicialObject_iff
  , ``HigherToposTheory.faceFanFunctor
  , ``HigherToposTheory.faceFanFunctor_obj_left
  , ``HigherToposTheory.faceFanFunctor_obj_left_face
  , ``HigherToposTheory.faceFanFunctor_obj_right_face
  , ``HigherToposTheory.faceProductDiagram_nerveSimplicialObject
  , ``HigherToposTheory.yonedaEquiv_degree_nerveSimplicialObject
  , ``HigherToposTheory.isGroupoidObject_nerveSimplicialObject_iff
  , ``HigherToposTheory.isGroupObject_nerveSimplicialObject_iff
  , ``HigherToposTheory.simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso
  , ``HigherToposTheory.mem_groupObjects_ordinarySimplicialObjectNerveIso_iff
  , ``HigherToposTheory.IsOrdinaryGroupObject
  , ``HigherToposTheory.isGroupObject_nerveSimplicialObject_iff_isOrdinaryGroupObject
  , ``HigherToposTheory.ordinarySimplicialObjectNerveIso_app_mem_groupObjects_iff
  , ``HigherToposTheory.groupObjectsNerveHom
  , ``HigherToposTheory.groupObjectsNerveHom_ι
  , ``HigherToposTheory.groupObjectsNerveIso
  , ``HigherToposTheory.groupObjectsNerveIso_hom
  , ``HigherToposTheory.faceInclusion
  , ``HigherToposTheory.faceBinaryFan
  , ``HigherToposTheory.isIso_faceInclusion_univ
  , ``HigherToposTheory.nonempty_isLimit_joinCone_faceFanFunctor_iff
  , ``HigherToposTheory.isCategoricalEquivalence_nerveMap_comp_groupObjectsNerveIso
  , ``HigherToposTheory.isCategoricalEquivalence_nerveMap_of_isEquivalence
  ]

-- Every simplicial object in the full subcategory gives a group object of `N(C)`.
example {C : Type u} [SmallCategory C] (V : (IsOrdinaryGroupObject (C := C)).FullSubcategory) :
    IsGroupObject (nerveSimplicialObject V.obj) :=
  (isGroupObject_nerveSimplicialObject_iff_isOrdinaryGroupObject V.obj).2 V.property

-- The degree-zero term of a group object given by an ordinary simplicial object is terminal.
example {C : Type u} [SmallCategory C] (V : SimplicialObject C)
    (h : (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌) (nerveEquiv.symm V) ∈
      (groupObjects (nerve C)).obj (op ⦋0⦌)) :
    Nonempty (IsTerminal (V.obj (op ⦋0⦌))) :=
  ((mem_groupObjects_ordinarySimplicialObjectNerveIso_iff V).1 h).1
