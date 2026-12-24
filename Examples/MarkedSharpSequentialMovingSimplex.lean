module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialLimitDescent
public import HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpSequentialLimitDescent
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases

section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev movingSimplex := (Δ[1] : SSet.{u})
private abbrev movingStages := markedStraighteningSkeletalBases movingSimplex.{u}

variable (F G : AmbientDg movingSimplex.{u})

/-- The successor from the vertex skeleton to the edge skeleton of the
walking simplex uses the literal marked sharp relabel for that edge. -/
private theorem movingSimplex_originalFatTransition :
    sequentialPredecessorMap (sequentialOriginalSharpTower movingStages F G) 1 =
    markedRestrictedFatSharpEndLabelMap F G
      (Over.homMk (coherentRealization.map
        (SSet.relativeCellComplexOfMono.r (Subcomplex.ι (⊥ : movingSimplex.{u}.Subcomplex)) 1))
        (stageStepRealized movingStages 1) :
        Over.mk (coherentRealization.map (sharpStageLabel movingStages 1)) ⟶
          Over.mk (coherentRealization.map (sharpStageLabel movingStages 2))) :=
  sequentialOriginalSharpTransition_eq movingStages F G 1

private theorem movingSimplex_skeletalLimit
    [ModelCategory MarkedSSet.{u}] [ModelCategory (AmbientDg movingSimplex.{u})]
    [IsFibrant F] [IsCofibrant F] [IsFibrant G]
    (hMW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} =
      (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hPC : cofibrations (AmbientDg movingSimplex.{u}) = projectiveCofibrations (coherentRealization.obj movingSimplex))
    (hPW : weakEquivalences (AmbientDg movingSimplex.{u}) = projectiveWeakEquivalences (coherentRealization.obj movingSimplex))
    (hPF : fibrations (AmbientDg movingSimplex.{u}) = projectiveFibrations (coherentRealization.obj movingSimplex))
    (hG : MarkedSSet.markedAnodyne.rlp
      ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj movingSimplex))).obj G).hom)
    (M : ∀ n, MarkedOriginalSharpModels.{u} (sharpStageBase movingStages.{u} n))
    (hM : ∀ n, (M n).Criterion) :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) :=
  geometricWeakEquivalence_originalSharpEnd_of_sequentialAttachment movingStages
    (markedStraighteningSkeletalLegs movingSimplex) F G
    (isColimit_markedStraighteningSkeletalBases movingSimplex) (mono_markedStraighteningSkeletalSuccessor movingSimplex)
    hMW hMF hPC hPW hPF hG M hM

end
end HigherToposTheory
