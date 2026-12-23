module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegreeRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegreeRelabel

public section

open CategoryTheory Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3072

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

/-- Relabel a horizontal degree by composing the two original
extensions and then using the original marked free extension relabel. -/
def markedBarComposedDegreeRelabel (q : SimplexCategoryᵒᵖ) :
    (extend (j ≫ i)).obj ((markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F)).obj q) ⟶
      (extend i).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj q) :=
  (markedExtensionCompositionIso i j).hom.app _ ≫
    (extend i).map (markedBarFreeExtensionRelabel j ((markedRestrictionCompositionIso i j).hom.app F) q)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
