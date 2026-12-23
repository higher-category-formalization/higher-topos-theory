module

public import HigherToposTheory.Chapter3.MarkedSequentialEssentialImageTower
public import HigherToposTheory.Chapter3.MarkedSequentialEssentialImageLift
public import HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
public import HigherToposTheory.Chapter3.MarkedOriginalSequentialProjectionImage
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialProjectionImage
import all HigherToposTheory.Chapter3.MarkedSequentialEssentialImageTower
import all HigherToposTheory.Chapter3.MarkedSequentialEssentialImageLift
import all HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialSliceProjections
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialDiagramProjections
import all HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluingExact
import all HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluingExact
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- Essential image of original marked unstraightening on a countable
monomorphic simplicial colimit. The local Quillen criteria give an
actual Cartesian weak equivalence from each fibrant marked slice
object to an original unstraightening of a projectively fibrant diagram. -/
private theorem exists_cartesianEquivalence_originalImage_of_sequential
    (M : MarkedOriginalObjectModelData.{u})
    [ModelCategory SmallSimplicialCategory.{u}] [ModelCategory MarkedSSet.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    {E : ℕ ⥤ SSet.{u}} (c : Cocone E) (hc : IsColimit c)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (hStage : ∀ n, M.Criterion (E.obj n))
    (X : MarkedSSetOver c.pt) :
    letI := M.slice c.pt; letI := M.projective (coherentRealization.obj c.pt)
    IsFibrant X →
      ∃ (H : MarkedRealizedDiagram c.pt) (f : X ⟶ unstraightenedGlobal H),
        IsFibrant H ∧ IsCartesianEquivalence f := by
  let (S : SSet.{u}) : ModelCategory (MarkedSSetOver S) := M.slice S
  let (B : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram B) := M.projective B
  intro hX
  obtain ⟨F, p, hp, hComp⟩ := exists_sequentialEssentialImageStages c M X hBC hmono hStage hX
  obtain ⟨H, q, hH, hq, hExact⟩ := exists_originalSequentialDiagramProjections M hBC hMF c hc hmono
    (fun n ↦ (F n).diagram) (fun n ↦ (F n).fibrant) p hp
  obtain ⟨k, hk⟩ := exists_cartesianEquivalence_from_sequentialDiagramProjections M c hc hmono X hX
    F p hComp H hH q hq hExact
  exact ⟨H, k, hH, hk⟩

end
end HigherToposTheory
