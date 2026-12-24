module

import HigherToposTheory.Chapter6.LocalModelStructure.Stalks
import Mathlib.Topology.Sheaves.Points

/-!
Import and exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.Stalks` and
`HigherToposTheory.Chapter6.LocalModelStructure.SheafToposPoints`.
-/

open CategoryTheory Limits Opposite TopologicalSpace
open HigherToposTheory HigherToposTheory.LocalModelStructure

universe u

example : List Lean.Name := [
  ``SheafToposPoint.toSitePoint,
  ``SheafToposPoint.sheafFiberIsoInverseImage,
  ``SheafToposPoint.presheafFiberIsoSimplicialStalk,
  ``isConservativeFamilyOfPoints_toSitePoint,
  ``IsLocalEquivalence.presheafFiber_map,
  ``IsLocalEquivalence.simplicialStalk_map,
  ``isLocalEquivalence_iff_of_isConservativeFamilyOfPoints,
  ``isLocalEquivalence_iff_of_jointlyReflectIsomorphisms,
  ``isLocalEquivalence_iff_forall_presheafFiber]

-- The `n`-simplices of the stalk are the inverse image of the sheafification of `F_n`.
example {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (x : SheafToposPoint J)
    (F : Cᵒᵖ ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (x.simplicialStalk.obj F).obj n = x.inverseImage.obj
      ((presheafToSheaf J (Type u)).obj (F ⋙ (evaluation _ _).obj n)) := rfl

-- The hypothesis of the printed statement holds for the sheaves on a topological space.
example {X : Type u} [TopologicalSpace X] {F G : (Opens X)ᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    IsLocalEquivalence (Opens.grothendieckTopology X) f ↔
      ∀ x : SheafToposPoint (Opens.grothendieckTopology X),
        simplicialGeometricWeakEquivalences (x.simplicialStalk.map f) :=
  isLocalEquivalence_iff_forall_simplicialStalk f sheafToposHasEnoughPoints
