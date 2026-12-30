module

public import HigherToposTheory.Chapter3.MarkedPresheafBarOriginalFatRelabelCofibration
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFiltered
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCofibrant
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCofibrant
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

public section

open CategoryTheory Limits Opposite Order SSet HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : SSet.{u}} (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

/-- The original marked fat resolutions over the coherent realization of
a fixed simplicial base, indexed by the original slice of simplicial labels. -/
def relativeRealizedMarkedFatDiagram :
    Over S ⥤ MarkedSimplicialPresheafDiagram (coherentRealization.obj S) :=
  Over.post coherentRealization ⋙ relativeExtendedFatLabelDiagram F

private theorem coherentRealization_over_preservesColimits {J : Type u} [SmallCategory J] :
    PreservesColimitsOfShape J (Over.post (X := S) coherentRealization) := by
  let R := Over.post (X := S) coherentRealization
  let Q := Over.forget (coherentRealization.obj S)
  let : PreservesColimitsOfShape J (R ⋙ Q) :=
    inferInstanceAs (PreservesColimitsOfShape J (Over.forget S ⋙ coherentRealization))
  exact preservesColimitsOfShape_of_reflects_of_preserves R Q

/-- The original marked fat resolutions preserve filtered colimits of
simplicial labels over the fixed base. -/
theorem relativeRealizedMarkedFatDiagram_preservesFilteredColimits {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (relativeRealizedMarkedFatDiagram F) := by
  let : PreservesColimitsOfShape J (Over.post (X := S) coherentRealization) :=
    coherentRealization_over_preservesColimits
  let : PreservesColimitsOfShape J (relativeExtendedFatLabelDiagram F) :=
    relativeExtendedFatLabelDiagram_preservesFilteredColimitsOfShape F
  change PreservesColimitsOfShape J (Over.post coherentRealization ⋙ relativeExtendedFatLabelDiagram F)
  infer_instance

private theorem isWellOrderContinuous_comp_of_filtered
    {C D : Type*} [Category* C] [Category* D] {J : Type u} [LinearOrder J]
    (K : J ⥤ C) [K.IsWellOrderContinuous] (R : C ⥤ D)
    (hR : ∀ {I : Type u} [SmallCategory I] [IsFiltered I], PreservesColimitsOfShape I R) :
    (K ⋙ R).IsWellOrderContinuous where
  nonempty_isColimit j hj := by
    obtain ⟨i, hi⟩ := not_isMin_iff.mp hj.not_isMin
    let : Nonempty (Set.Iio j) := ⟨⟨i, hi⟩⟩
    let : PreservesColimitsOfShape (Set.Iio j) R := hR
    exact ⟨isColimitOfPreserves R (K.isColimitOfIsWellOrderContinuous j hj)⟩

/-- The original marked fat resolutions in a well-ordered continuous
simplicial tower are themselves continuous at every limit stage. -/
theorem relativeRealizedMarkedFatDiagram_isWellOrderContinuous {J : Type u} [LinearOrder J]
    (K : J ⥤ Over S) [K.IsWellOrderContinuous] :
    (K ⋙ relativeRealizedMarkedFatDiagram F).IsWellOrderContinuous :=
  isWellOrderContinuous_comp_of_filtered K (relativeRealizedMarkedFatDiagram F)
    (fun {_} _ _ ↦ relativeRealizedMarkedFatDiagram_preservesFilteredColimits F)

/-- The original marked fat resolution sends a monomorphism of the
simplicial labels to its actual projective relabel cofibration. -/
theorem projectiveCofibrations_relativeRealizedMarkedFatDiagram_map
    {X Y : Over S} (p : X ⟶ Y) [Mono p.left] :
    projectiveCofibrations _ ((relativeRealizedMarkedFatDiagram F).map p) := by
  let K := Over.post (X := S) coherentRealization
  let a := coherentRealization.map X.hom
  let b := coherentRealization.map Y.hom
  have w : coherentRealization.map p.left ≫ b = a :=
    (coherentRealization.map_comp _ _).symm.trans (congrArg coherentRealization.map (Over.w p))
  let r : Over.mk a ⟶ Over.mk b := Over.homMk (coherentRealization.map p.left) w
  have w' : K.map p = r := Over.OverMorphism.ext rfl
  change projectiveCofibrations _ ((relativeExtendedFatLabelDiagram F).map (K.map p))
  rw [w']
  exact projectiveCofibrations_relativeExtendedFatLabelDiagram_realization F p.left b a w

/-- Every original relative fat resolution is projectively cofibrant. -/
theorem isCofibrant_relativeRealizedMarkedFatDiagram_obj
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveCofibrations _) (X : Over S) :
    IsCofibrant ((relativeRealizedMarkedFatDiagram F).obj X) := by
  let : HasInitial (MarkedSimplicialPresheafDiagram (coherentRealization.obj X.left)) :=
    hasColimitsOfShape_of_markedValues
  exact isCofibrant_relativeExtendedFatBar (coherentRealization.map X.hom) F hPC

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
