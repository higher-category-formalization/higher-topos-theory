module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentEdgeCoherence
public import HigherToposTheory.Chapter3.MarkedSharpOverLabelRelabel
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentEdgeCoherence
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) (u : A ⟶ D)
  (h : j ≫ i = u) (F G : Dg D)
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory MarkedSSet.{u}]

private abbrev sideDiagram {A₀ D₀ : SmallSimplicialCategory.{u}} (a : A₀ ⟶ D₀) (F : Dg D₀) :=
  (restrict a).obj F

private abbrev refinedEndRoof {A₀ D₀ : SmallSimplicialCategory.{u}} (a : A₀ ⟶ D₀) (F G : Dg D₀)
    [ModelCategory (Dg A₀)] (q : MarkedFatFibrantResolution (sideDiagram a F)) :
    markedSharpDiagramEnd q.obj (sideDiagram a G) ⟶ markedRestrictedFatSharpEnd a F G :=
  markedSharpEndPrecomp q.fromFat (sideDiagram a G)

private def sharpLabelTargetIso :
    (restrict j).obj (sideDiagram i G) ≅ sideDiagram u G :=
  ((markedRestrictionCompositionIso i j).app G).symm ≪≫
    eqToIso (congrArg (fun k ↦ (restrict k).obj G) h)

private def sharpLabelEdgeMap
    {P : Dg A} {Q : Dg B} (c : P ⟶ (restrict j).obj Q) :
    markedSharpDiagramEnd Q (sideDiagram i G) ⟶ markedSharpDiagramEnd P (sideDiagram u G) :=
  markedSharpDiagramEndRestriction j Q (sideDiagram i G) ≫
    markedSharpEndPrecomp c ((restrict j).obj (sideDiagram i G)) ≫
      markedSharpEndPostcomp P (sharpLabelTargetIso i j u h G).hom

/-- A refined marked arrow over exact original label maps carries the
actual fat-bar restriction and agrees with the direct sharp map from
the ambient original diagram. -/
private structure RefinedSharpLabelEdge
    (a : MarkedFatFibrantResolution (sideDiagram u F))
    (b : MarkedFatFibrantResolution (sideDiagram i F)) where
  connector : a.obj ⟶ (restrict j).obj b.obj
  projection_natural :
    connector ≫ (restrict j).map b.projection = a.projection ≫ (sharpLabelTargetIso i j u h F).inv
  fat_natural :
    refinedEndRoof i F G b ≫ markedRestrictedFatSharpEndLabelMap F G (Over.homMk j h : Over.mk u ⟶ Over.mk i) =
      sharpLabelEdgeMap i j u h G connector ≫ refinedEndRoof u F G a
  source_natural :
    sharpEndDirectRefinement i G b.projection ≫ sharpLabelEdgeMap i j u h G connector = sharpEndDirectRefinement u G a.projection

/-- The original map over the ambient label category admits a
compatible local resolution lifting both sharp restriction maps. -/
private def refineSharpLabelEdge
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hCA : cofibrations (Dg A) = projectiveCofibrations A)
    (hCB : cofibrations (Dg B) = projectiveCofibrations B)
    (hFA : fibrations (Dg A) = projectiveFibrations A)
    (hFB : fibrations (Dg B) = projectiveFibrations B)
    (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
    (a : MarkedFatFibrantResolution (sideDiagram u F)) [IsFibrant (sideDiagram i F)] :
    Σ b : MarkedFatFibrantResolution (sideDiagram i F), RefinedSharpLabelEdge i j u h F G a b := by
  subst u
  let d := resolveMarkedFatBarAlongEdge i j F hMW hCA hCB hFA hFB hWB a
  let b := d.1
  let m := refinedSharpRelabel i j G d.2.map
  have hm : sharpLabelEdgeMap i j (j ≫ i) rfl G d.2.map = m := by
    have hi : (sharpLabelTargetIso i j (j ≫ i) rfl G).hom =
        (markedRestrictionCompositionIso i j).inv.app G := by
      unfold sharpLabelTargetIso
      change (markedRestrictionCompositionIso i j).inv.app G ≫ 𝟙 _ = _
      exact Category.comp_id _
    unfold sharpLabelEdgeMap m refinedSharpRelabel
    rw [hi]
  have hf : refinedEndRoof i F G b ≫
      markedRestrictedFatSharpEndLabelMap F G (Over.homMk j rfl : Over.mk (j ≫ i) ⟶ Over.mk i) =
        m ≫ refinedEndRoof (j ≫ i) F G a := by
    rw [markedRestrictedFatSharpEndLabelMap_homMk]
    exact refinedSharpEdge_fatNaturality i j F G d.2
  have hi : (sharpLabelTargetIso i j (j ≫ i) rfl F).inv =
      (markedRestrictionCompositionIso i j).hom.app F := by
    unfold sharpLabelTargetIso
    change 𝟙 _ ≫ (markedRestrictionCompositionIso i j).hom.app F = _
    exact Category.id_comp _
  refine ⟨b, ⟨d.2.map, ?_, ?_, ?_⟩⟩
  · rw [hi]
    exact d.2.projection_triangle
  · rw [hm]
    exact hf
  · rw [hm]
    exact refinedSharpEdge_fromOriginal i j F G d.2

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
