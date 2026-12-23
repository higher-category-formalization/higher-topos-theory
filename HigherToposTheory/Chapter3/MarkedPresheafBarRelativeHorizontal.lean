module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarRelativeChain

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} {i : B ⟶ D} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {n m : ℕ}

/-- Apply the exact horizontal nerve operator to the original relative
chain and read the resulting connector and coefficient. -/
def restrictHorizontal (a : MarkedBarRelativeChain i F x d n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    MarkedBarRelativeChain i F x d m :=
  markedBarRelativeChainEquiv ((SimplexCategory.toCat.map k).toFunctor ⋙ a.toRelativeCategory)

/-- The original horizontal restriction takes the prescribed vertices of
the smaller label word. -/
theorem restrictHorizontal_labels (a : MarkedBarRelativeChain i F x d n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (a.restrictHorizontal k).1 = (SimplexCategory.toCat.map k).toFunctor ⋙ a.1 := by
  change (SimplexCategory.toCat.map k).toFunctor ⋙
    (a.toRelativeCategory ⋙ markedBarRelativeLabels i F x d) =
    (SimplexCategory.toCat.map k).toFunctor ⋙ a.1
  rw [toRelativeCategory_labels]

/-- The restricted connector is the unrestricted original connector
composed with the original prefix in the full label. -/
theorem restrictHorizontal_connector (a : MarkedBarRelativeChain i F x d n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    HEq (a.restrictHorizontal k).2.1
      (barLabelComp a.2.1 ((degreeFunctor i d).map (a.1.map (homOfLE (Fin.zero_le (k.toOrderHom 0)))))) := by
  rfl

/-- The restricted final coefficient is acted on by the actual suffix
from the last new label to the original final label. -/
theorem restrictHorizontal_coefficient (a : MarkedBarRelativeChain i F x d n) (k : ⦋m⦌ ⟶ ⦋n⦌) :
    HEq (a.restrictHorizontal k).2.2
      (barValueAct F ((degreeFunctor i d).map (a.1.map (homOfLE (Fin.le_last (k.toOrderHom (Fin.last m)))))) a.2.2) := by
  rfl

/-- The horizontal and vertical operations on the exact relative
factorization nerve commute. -/
theorem restrictHorizontal_toRelativeCategory (a : MarkedBarRelativeChain i F x d n)
    (k : ⦋m⦌ ⟶ ⦋n⦌) :
    (a.restrictHorizontal k).toRelativeCategory = (SimplexCategory.toCat.map k).toFunctor ⋙ a.toRelativeCategory :=
  markedBarRelativeChainEquiv.symm_apply_apply _

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarRelativeChain
