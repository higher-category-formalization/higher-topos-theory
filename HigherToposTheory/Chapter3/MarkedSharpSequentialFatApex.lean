module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalSquare
public import HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalApex
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentApexEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {D : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram D)

private def originalFatApexMap (b : D ⟶ D) (hb : b = 𝟙 D) :
    markedSharpDiagramEnd F G ⟶ markedRestrictedFatSharpEnd b F G := by
  subst b
  exact originalApexRestriction F G ≫
    markedSharpEndPrecomp (markedFatBarAugmentation (sideDiagram (𝟙 D) F)) (sideDiagram (𝟙 D) G)

/-- Augmenting after the exact identity restriction commutes with the
original fat relabel to each refined stage. -/
private theorem originalFatApexMap_natural {E : SmallSimplicialCategory.{u}}
    (a : E ⟶ D) (b : D ⟶ D) (hb : b = 𝟙 D) (h : a ≫ b = a)
    [ModelCategory (MarkedSimplicialPresheafDiagram E)]
    (q : MarkedFatFibrantResolution (sideDiagram a F)) :
    originalFatApexMap F G b hb ≫
      markedRestrictedFatSharpEndLabelMap F G (Over.homMk a h : Over.mk a ⟶ Over.mk b) =
    sharpEndDirectRefinement a G q.projection ≫ refinedEndRoof a F G q := by
  subst b
  let α := originalApexRestriction F G
  let β := markedSharpEndPrecomp (markedFatBarAugmentation (sideDiagram (𝟙 D) F)) (sideDiagram (𝟙 D) G)
  let γ := markedRestrictedFatSharpEndLabelMap F G (Over.homMk a h : Over.mk a ⟶ Over.mk (𝟙 D))
  let d := sharpApexEdgeMap (𝟙 D) a a (Category.comp_id a) F G q
  let e := refinedEndRoof a F G q
  have hw : β ≫ γ = d ≫ e := refinedSharpApexEdge_fatNaturality (𝟙 D) a a (Category.comp_id a) F G q
  change (α ≫ β) ≫ γ = _
  calc
    _ = α ≫ (β ≫ γ) := Category.assoc _ _ _
    _ = α ≫ (d ≫ e) := congrArg (α ≫ ·) hw
    _ = (α ≫ d) ≫ e := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ e) (sharpApexEdge_fromOriginal a F G q)

private theorem originalFatApexMap_geometric (b : D ⟶ D) (hb : b = 𝟙 D)
    [ModelCategory MarkedSSet.{u}] [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D)
    [IsCofibrant F] [IsFibrant G] :
    simplicialGeometricWeakEquivalences (originalFatApexMap F G b hb) := by
  subst b
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let F' := sideDiagram (𝟙 D) F
  let G' := sideDiagram (𝟙 D) G
  have hF : F' = F := restrict_obj_id_eq F
  have hG : G' = G := restrict_obj_id_eq G
  let : IsCofibrant F' := (congrArg (fun X : MarkedSimplicialPresheafDiagram D ↦ IsCofibrant X) hF).mpr inferInstance
  let : IsFibrant G' := (congrArg (fun X : MarkedSimplicialPresheafDiagram D ↦ IsFibrant X) hG).mpr inferInstance
  let : IsCofibrant (markedFatBar F') := (cofibration_iff _).2
    (hPC.symm ▸ projectiveCofibrations_markedFatBar F' _ initialIsInitial)
  let : WeakEquivalence (markedFatBarAugmentation F') := (weakEquivalence_iff _).2
    (hPW.symm ▸ projectiveWeakEquivalences_markedFatBarAugmentation F' hMW)
  let : IsIso (originalApexRestriction F G) := originalApexRestriction_isIso F G
  change W (originalApexRestriction F G ≫ markedSharpEndPrecomp (markedFatBarAugmentation F') G')
  exact W.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (hasSimplicialHomotopyInverse_of_isIso _))
    (geometricWeakEquivalence_markedSharpEndPrecomp hPC hPF G' (markedFatBarAugmentation F'))

end
end HigherToposTheory
