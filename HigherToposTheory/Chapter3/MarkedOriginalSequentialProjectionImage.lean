module

public import HigherToposTheory.Chapter3.MarkedOriginalSequentialSliceProjections
public import HigherToposTheory.Chapter3.MarkedSequentialEssentialImageLift
public import HigherToposTheory.Chapter3.MarkedSequentialEssentialImageTower
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialSliceProjections
import all HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
import all HigherToposTheory.Chapter3.MarkedSequentialEssentialImageLift
import all HigherToposTheory.Chapter3.MarkedSequentialEssentialImageTower
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit

section
open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
universe u
namespace HigherToposTheory
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem exists_cartesianEquivalence_from_sequentialDiagramProjections
    (M : MarkedOriginalObjectModelData.{u})
    {E : ℕ ⥤ SSet.{u}} (c : Cocone E) (hc : IsColimit c)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (X : MarkedSSetOver c.pt) (hX : letI := M.slice c.pt; IsFibrant X)
    (F : ∀ n, SequentialEssentialImageStage c M X n)
    (p : ∀ n, realizedLocalDiagram (sequentialBaseStep (E := E) n) (F (n + 1)).diagram ⟶ (F n).diagram)
    (hp : ∀ n, (sequentialBaseStagePasting c X n).hom ≫
      sharpPullbackMap (F (n + 1)).map (sequentialBaseStep (E := E) n) ≫
      originalSliceImageTransition (sequentialBaseStep (E := E) n) (p n) = (F n).map)
    (H : MarkedRealizedDiagram c.pt) (hH : letI := M.projective (coherentRealization.obj c.pt); IsFibrant H)
    (q : ∀ n, realizedLocalDiagram (sequentialBaseLeg c n) H ⟶ (F n).diagram)
    (hq : ∀ n, projectiveTrivialFibrations (coherentRealization.obj (E.obj n)) (q n))
    (hExact : ∀ n, (originalDiagramPasting (sequentialBaseLeg c (n + 1)) (sequentialBaseStep (E := E) n)
          (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) H).hom ≫
        (realizedRestriction (sequentialBaseStep (E := E) n)).map (q (n + 1)) ≫ p n = q n) :
    ∃ k : X ⟶ unstraightenedGlobal H, IsCartesianEquivalence k := by
  let (S : SSet.{u}) : ModelCategory (MarkedSSetOver S) := M.slice S
  let Y := unstraightenedGlobal H
  let Z (n : ℕ) := unstraightenedGlobal (F n).diagram
  let f (n : ℕ) := (F n).map
  let d (n : ℕ) := originalSliceImageProjection (sequentialBaseLeg c n) H (q n)
  let t (n : ℕ) := originalSliceImageTransition (sequentialBaseStep (E := E) n) (p n)
  have hY : IsFibrant Y := M.unstraightenedGlobal_fibrant H hH
  have hZ (n : ℕ) : IsFibrant (Z n) := M.unstraightenedGlobal_fibrant (F n).diagram (F n).fibrant
  have hd (n : ℕ) : trivialFibrations (MarkedSSetOver (E.obj n)) (d n) :=
    originalSliceImageProjection_trivial M (sequentialBaseLeg c n) H (q n) (hq n)
  have hP (n : ℕ) : (sequentialBaseStagePasting c Y n).hom ≫
      sharpPullbackMap (d (n + 1)) (sequentialBaseStep (E := E) n) ≫ t n = d n :=
    originalSliceImageProjection_compatible (sequentialBaseLeg c (n + 1))
      (sequentialBaseStep (E := E) n) (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) H
      (q (n + 1)) (q n) (p n) (hExact n)
  exact exists_cartesianEquivalence_of_sequentialImageLifts c M Z f d hc t hX hY hZ hmono
    (fun n ↦ (F n).cartesianEquivalence) hd hp hP

end
end HigherToposTheory
