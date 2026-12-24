module

import HigherToposTheory.Chapter5.StronglySaturatedClasses

/-! The single module import exposes HTT Definition 5.5.4.5 and its comparison with
`LocalEquivalences.IsStronglySaturated`. -/

open HigherToposTheory.StronglySaturatedClasses

example : List Lean.Name :=
  [ ``squareTopEdge
  , ``squareBottomEdge
  , ``squareLeftEdge
  , ``squareRightEdge
  , ``IsStableUnderPushouts
  , ``arrowObjectProperty
  , ``arrowFullSubcategory
  , ``HasTwoOfThree
  , ``IsStronglySaturatedClass
  , ``arrowCoherentPushoutSquare_eq_horn20RightConeIsoSquare
  , ``isColimitDiagram_arrowCoherentPushoutSquare_iff
  , ``isPushoutSquare_braiding_iff
  , ``isStableUnderPushouts_iff_left_right
  , ``isStableUnderPushouts_iff_arrowCoherentPushoutSquare
  , ``mem_arrowFullSubcategory_obj_zero
  , ``isStableUnderSmallColimits_arrowObjectProperty_iff
  , ``isStronglySaturatedClass_iff_localEquivalences
  , ``isStronglySaturatedClass_univ
  , ``IsStronglySaturatedClass.mem_of_isEquivalenceEdge
  , ``IsStronglySaturatedClass.mem_iff_of_homMk_eq
  , ``IsStronglySaturatedClass.mem_of_isEdgeRetract
  , ``isStronglySaturatedClass_sInter
  , ``isLeast_stronglySaturatedClosure_class
  , ``isLeast_isStronglySaturatedClass_equivalences
  , ``isStronglySaturatedClass_isLocalEquivalence ]
