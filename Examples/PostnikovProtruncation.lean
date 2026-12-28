module

import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter6.SpacesZeroTruncation
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter7.ToposShape.PostnikovProtruncation

/-!
The zero-truncation of the classifying space of `ℤ/2` changes the space, while precomposition
with its actual components map is an equivalence when tested against the discrete two-point space.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PostnikovTowers (pretowerIndex)
open HigherToposTheory.ToposShape HigherToposTheory.SpacesVsSetSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.PostnikovProtruncation

private abbrev K := classifyingSpaceZMod2.{0}

example :
    ¬ IsIso (homMk (spacesComponentsEdge K)) ∧
      IsEquivalenceEdge
        (edgeOp (SSet.yonedaEquiv.symm (spacesComponentsEdge K).edge) ≫
          spacesCorepresentableFamily ≫ evalAtVertex (spaces.ofKan (discreteKan Bool)) spaces.{0}) := by
  constructor
  · intro h
    let : IsIso (homMk (spacesComponentsEdge K)) := h
    have hTrunc := (isTruncatedObject_iff_of_iso (asIso (homMk (spacesComponentsEdge K))) 0).2
      (isTruncatedObject_ofKan_discreteKan (π₀ K.obj))
    let : K.obj.KanComplex := K.property
    exact not_isHomotopyTruncated_zero_classifyingSpaceZMod2
      ((isTruncatedObject_spaces_iff 0 K.obj).1 hTrunc)
  · apply (isEquivalenceEdge_spacesCorepresentableFamily_eval_iff _ _).2
    exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
      (isLocalizationMorphism_spacesComponentsEdge K)).2 _
      (isTruncatedObject_ofKan_discreteKan Bool)


example :
    ∃ F : postnikovIndex.{1} ⟶ spaces.{0},
      F.app (op ⦋0⦌) (postnikovNatVertex 0) ≠ spaces.ofKan K ∧
      IsColimitDiagram
        (simplicialJoinBifunctor.map (nerveMap (natShiftFunctor.{1} 1) ×ₘ 𝟙 Δ[0]) ≫
          postnikovMappingCocone F ≫ evalAtVertex (spaces.ofKan (discreteKan Bool)) spaces.{0}) ∧
      IsLimitDiagram (towerCone F ≫ spacesToProSpaces ≫
        restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι) ∧
      (towerCone F ≫ spacesToProSpaces ≫
          restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι).app (op ⦋0⦌)
          (simplicialLeftConeVertex pretowerIndex.{1}) =
        (spacesToProSpaces ≫ restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι).app
          (op ⦋0⦌) (spaces.ofKan K) := by
  obtain ⟨F, hF, _, _, hApex, hLim⟩ := exists_postnikovProtruncation (spaces.ofKan K)
  refine ⟨F, ?_, isColimitDiagram_postnikovMappingCocone_tail hF
    ((isTruncatedObject_ofKan_discreteKan Bool).mono (by norm_num)), hLim, hApex⟩
  intro h
  have hZero := hF.isTruncatedObject 0
  rw [h] at hZero
  let : K.obj.KanComplex := K.property
  exact not_isHomotopyTruncated_zero_classifyingSpaceZMod2
    ((isTruncatedObject_spaces_iff 0 K.obj).1 hZero)

end HigherToposTheory.Examples.PostnikovProtruncation
