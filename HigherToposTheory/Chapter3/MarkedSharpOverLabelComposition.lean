module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentApexEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentApexEdge

public section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) (u : A ⟶ D)
  (h : j ≫ i = u) (G : Dg D)
  {P : Dg A} {Q : Dg B} {R : Dg D}

/-- The exact over-label comparison commutes with the composition of
the actual marked refinement connectors. -/
private theorem sharpLabelEdgeMap_comp
    (a : P ⟶ (restrict j).obj Q) (b : Q ⟶ sideDiagram i R) :
    sharpEndDirectRefinement i G b ≫ sharpLabelEdgeMap i j u h G a =
      sharpEndDirectRefinement u G (a ≫ (restrict j).map b ≫ (sharpLabelTargetIso i j u h R).hom) := by
  subst u
  let θ := markedRestrictionCompositionIso i j
  have h₁ : (sharpLabelTargetIso i j (j ≫ i) rfl G).hom = θ.inv.app G := by
    change θ.inv.app G ≫ 𝟙 _ = _
    exact Category.comp_id _
  have h₃ : (sharpLabelTargetIso i j (j ≫ i) rfl R).hom = θ.inv.app R := by
    change θ.inv.app R ≫ 𝟙 _ = _
    exact Category.comp_id _
  unfold sharpLabelEdgeMap
  rw [h₁, h₃]
  exact sharpEndDirectRefinement_comp i j G a b

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
