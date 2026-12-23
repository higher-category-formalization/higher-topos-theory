module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentLocalVertex
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLocalVertex
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev AttDiagram (S : SSet.{u}) :=
  MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

private structure MarkedOriginalSharpModels (S : SSet.{u}) where
  slice : ModelCategory (MarkedSSetOver S)
  projective : ModelCategory (AttDiagram S)
  adjunction : letI := slice; letI := projective; IsQuillenAdjunction (markedAdj (S := S))
  slice_cofibrations : letI := slice; cofibrations (MarkedSSetOver S) = cofibrationsOver S
  slice_weak : letI := slice; weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S
  projective_cofibrations : letI := projective; cofibrations (AttDiagram S) = projectiveCofibrations (coherentRealization.obj S)
  projective_weak : letI := projective; weakEquivalences (AttDiagram S) = projectiveWeakEquivalences (coherentRealization.obj S)
  projective_fibrations : letI := projective; fibrations (AttDiagram S) = projectiveFibrations (coherentRealization.obj S)
  slice_allCofibrant : letI := slice; ∀ X : MarkedSSetOver S, IsCofibrant X

private theorem MarkedOriginalSharpModels.localVertex {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S)
    (h : letI : ModelCategory (MarkedSSetOver S) := M.slice;
         letI : ModelCategory (AttDiagram S) := M.projective; M.adjunction.WeakEquivalenceCriterion)
    (F G : AttDiagram S)
    (r : letI := M.projective; MarkedFatFibrantResolution F)
    (hG : letI := M.projective; IsFibrant G)
    (hF : letI := M.projective; IsCofibrant (markedFatBar F))
    (hU : markedAnodyne.rlp ((markedUn (S := S)).obj G).hom) :
    letI : ModelCategory (AttDiagram S) := M.projective
    simplicialGeometricWeakEquivalences (markedSharpEndPrecomp r.fromFat G) ∧
      simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd r.obj G) ∧
      simplicialGeometricWeakEquivalences
        (sharpMapOverPrecomp ((markedUn (S := S)).map r.projection) ((markedUn (S := S)).obj G)) := by
  let : ModelCategory (MarkedSSetOver S) := M.slice
  let : ModelCategory (AttDiagram S) := M.projective
  let : IsFibrant G := hG
  let : IsCofibrant (markedFatBar F) := hF
  exact markedSharpLocalVertex_of_originalCriterion M.adjunction M.slice_cofibrations M.slice_weak
    M.projective_cofibrations M.projective_weak M.projective_fibrations M.slice_allCofibrant h F G r hU

end
end HigherToposTheory
