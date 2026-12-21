module

import HigherToposTheory.Chapter7.OrdinaryGroupObjects
import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
import HigherToposTheory.Chapter5.TruncatedObjects

/-!
Import regression test for `HigherToposTheory.Chapter7.OrdinaryGroupObjects` and
`HigherToposTheory.Chapter4.OrdinaryNerveJoinCones`: the public declarations resolve, and a
`module` consumer can see through `IsOrdinaryGroupObject`, read the cone point and legs of
`faceBinaryFan` via `faceBinaryFan_eq`, and unfold `faceInclusion` on vertices.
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
  , ``HigherToposTheory.faceBinaryFan_eq
  , ``HigherToposTheory.faceBinaryFan_pt
  , ``HigherToposTheory.faceBinaryFan_fst
  , ``HigherToposTheory.faceBinaryFan_snd
  , ``HigherToposTheory.isIso_faceInclusion_univ
  , ``HigherToposTheory.nonempty_isLimit_joinCone_faceFanFunctor_iff
  , ``HigherToposTheory.isCategoricalEquivalence_nerveMap_comp_groupObjectsNerveIso
  , ``HigherToposTheory.isCategoricalEquivalence_nerveMap_of_isEquivalence
  ]

-- `IsOrdinaryGroupObject` is exposed: it unfolds by `Iff.rfl` in a `module` consumer.
example {C : Type u} [SmallCategory C] (V : SimplicialObject C) :
    IsOrdinaryGroupObject V ↔ Nonempty (IsTerminal (V.obj (op ⦋0⦌))) ∧
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        ∀ h : S ∩ T = {s}, Nonempty (IsLimit (faceBinaryFan V S T s h)) :=
  Iff.rfl

-- After rewriting with `faceBinaryFan_eq`, the cone point and the legs of `faceBinaryFan` are
-- definitionally `V([n])` and the face maps along `faceInclusion`, so a `module` consumer can
-- supply its limit property from an explicit binary fan.
example {C : Type u} [SmallCategory C] (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) (hS : S.Nonempty)
    (hT : T.Nonempty)
    (l : IsLimit (BinaryFan.mk (P := V.obj (op ⦋n⦌)) (V.map (faceInclusion S hS).op)
      (V.map (faceInclusion T hT).op))) :
    Nonempty (IsLimit (faceBinaryFan V S T s h)) := by
  rw [faceBinaryFan_eq V S T s h hS hT]
  exact ⟨l⟩

example {C : Type u} [SmallCategory C] (V : SimplicialObject C) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) (hS : S.Nonempty)
    (hT : T.Nonempty) :
    (faceBinaryFan V S T s h).pt = V.obj (op ⦋n⦌) := by
  rw [faceBinaryFan_eq V S T s h hS hT]
  rfl

-- `faceInclusion` is exposed: on vertices it is the order-preserving enumeration of `D`.
example {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (i : Fin (D.card - 1 + 1)) :
    (faceInclusion D hD).toOrderHom i =
      D.orderEmbOfFin (by have := Finset.card_pos.2 hD; omega) i :=
  rfl
