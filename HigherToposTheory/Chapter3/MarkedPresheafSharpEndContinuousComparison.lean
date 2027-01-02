module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
public import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Order SSet
open HigherToposTheory.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {D : SmallSimplicialCategory.{u}} {J : Type v} [LinearOrder J]
  [HasLimitsOfSize.{v, v} SSet.{u}] [HasColimitsOfSize.{v, v} MarkedSSet.{u}]

local notation "MD" => MarkedSimplicialPresheafDiagram D

private theorem isIso_matchingMap_sharpEnd_of_limit (F : J ⥤ MD) [F.IsWellOrderContinuous]
    (j : J) (hj : IsSuccLimit j) (Y : MD) :
    IsIso (matchingMap (F.op ⋙ markedSharpEndSourceFunctor Y) j) := by
  let T := markedSharpEndSourceFunctor Y
  let L := F.op ⋙ T
  let h := isLimit_markedSharpEndSourceFunctor_of_isColimit Y (F.isColimitOfIsWellOrderContinuous j hj)
  let e : L.obj (op j) ≅ matchingObject L j := h.conePointUniqueUpToIso (limit.isLimit _)
  have w : matchingMap L j = e.hom := by
    apply limit.hom_ext
    intro k
    rw [matchingMap_π]
    exact (IsLimit.conePointUniqueUpToIso_hom_comp h (limit.isLimit _) k).symm
  rw [w]
  infer_instance

/-- The original sharp mapping end on a continuous tower of cofibrant
marked diagrams has Kan fibrational matching maps. -/
theorem fibration_matchingMap_markedSharpEnd [HasInitial MD] [HasTerminal MD]
    (F : J ⥤ MD) [F.IsWellOrderContinuous]
    (hF : ∀ {i j : J} (h : i ⋖ j), projectiveCofibrations D (F.map (homOfLE h.lt.le)))
    (hc : ∀ j, projectiveCofibrations D (initial.to (F.obj j)))
    (Y : MD) (hY : projectiveFibrations D (terminal.from Y)) (j : J) :
    Fibration (matchingMap (F.op ⋙ markedSharpEndSourceFunctor Y) j) := by
  let L := F.op ⋙ markedSharpEndSourceFunctor Y
  change Fibration (matchingMap L j)
  apply fibration_matchingMap_of_cases L j
  · exact fun hj ↦ isIso_matchingMap_sharpEnd_of_limit F j hj Y
  · exact fun _ ↦ kanComplex_markedSharpDiagramEnd (hc j) Y hY
  · intro i hi
    exact fibration_markedSharpEndPrecomp _ (hF hi) Y hY

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
