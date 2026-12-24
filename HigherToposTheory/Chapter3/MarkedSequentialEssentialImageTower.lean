module

public import HigherToposTheory.Chapter3.MarkedOriginalSuccessorEssentialImage
public import HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedOriginalSuccessorEssentialImage
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : ℕ ⥤ SSet.{u}} (c : Cocone E)
  (M : MarkedOriginalObjectModelData.{u}) (X : MarkedSSetOver c.pt)

private structure SequentialEssentialImageStage (n : ℕ) where
  diagram : MarkedRealizedDiagram (E.obj n)
  fibrant : letI := M.projective (coherentRealization.obj (E.obj n)); IsFibrant diagram
  map : sequentialBaseStagePull c X n ⟶ unstraightenedGlobal diagram
  cartesianEquivalence : IsCartesianEquivalence map

private structure SequentialEssentialImageStep (n : ℕ) (F : SequentialEssentialImageStage c M X n) where
  next : SequentialEssentialImageStage c M X (n + 1)
  projection : realizedLocalDiagram (sequentialBaseStep (E := E) n) next.diagram ⟶ F.diagram
  trivial : projectiveTrivialFibrations (coherentRealization.obj (E.obj n)) projection
  compatible :
    (sequentialBaseStagePasting c X n).hom ≫
      sharpPullbackMap next.map (sequentialBaseStep (E := E) n) ≫
        (canonicalUnstraighteningIso (sequentialBaseStep (E := E) n) next.diagram).hom ≫
          (markedUn (S := E.obj n)).map projection = F.map

/-- The original staged maps may be chosen strictly compatible under
the projective trivial-fibration successor maps. -/
private theorem exists_sequentialEssentialImageStages
    [ModelCategory SmallSimplicialCategory.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (hStage : ∀ n, M.Criterion (E.obj n))
    (hX : letI := M.slice c.pt; IsFibrant X) :
    ∃ (F : ∀ n, SequentialEssentialImageStage c M X n)
      (p : ∀ n, realizedLocalDiagram (sequentialBaseStep (E := E) n) (F (n + 1)).diagram ⟶ (F n).diagram),
      (∀ n, projectiveTrivialFibrations (coherentRealization.obj (E.obj n)) (p n)) ∧
      ∀ n, (sequentialBaseStagePasting c X n).hom ≫
        sharpPullbackMap (F (n + 1)).map (sequentialBaseStep (E := E) n) ≫
          (canonicalUnstraighteningIso (sequentialBaseStep (E := E) n) (F (n + 1)).diagram).hom ≫
            (markedUn (S := E.obj n)).map (p n) = (F n).map := by
  let (S : SSet.{u}) : ModelCategory (MarkedSSetOver S) := M.slice S
  let (B : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram B) := M.projective B
  let X₀ := sequentialBaseStagePull c X 0
  let : IsCofibrant X₀ := M.slice_all_cofibrant (E.obj 0) X₀
  obtain ⟨Z, f, hZ, hf⟩ := exists_weakEquivalence_rightFibrantImage (M.quillen (E.obj 0)) (hStage 0) X₀
  have hf' : IsCartesianEquivalence f := by
    change cartesianEquivalences (E.obj 0) f
    exact M.slice_weak (E.obj 0) ▸ (weakEquivalence_iff f).1 hf
  let first : SequentialEssentialImageStage c M X 0 := ⟨Z, hZ, f, hf'⟩
  have step (n : ℕ) (F : SequentialEssentialImageStage c M X n) :
      Nonempty (SequentialEssentialImageStep c M X n F) := by
    let i := sequentialBaseStep (E := E) n
    let e := sequentialBaseStagePasting c X n
    let X' := sequentialBaseStagePull c X (n + 1)
    let : Mono i := hmono n
    let g := e.inv ≫ F.map
    have hg : IsCartesianEquivalence g := (cartesianEquivalences _).comp_mem _ _
      (isCartesianEquivalence_of_isIso e.inv) F.cartesianEquivalence
    obtain ⟨H, k, p, hH, hk, hp, h⟩ := exists_originalEssentialImage_compatibleSuccessor
      M hBC i (hStage n) (hStage (n + 1)) X' F.diagram
        (M.pull_fibrant (sequentialBaseLeg c (n + 1)) X hX) F.fibrant g hg
    let next : SequentialEssentialImageStage c M X (n + 1) := ⟨H, hH, k, hk⟩
    refine ⟨⟨next, p, hp, ?_⟩⟩
    exact (congrArg (e.hom ≫ ·) h).trans (e.hom_inv_id_assoc F.map)
  let F : ∀ n, SequentialEssentialImageStage c M X n :=
    Nat.rec first (fun n D ↦ (step n D).some.next)
  let p (n : ℕ) : realizedLocalDiagram (sequentialBaseStep (E := E) n) (F (n + 1)).diagram ⟶ (F n).diagram :=
    (step n (F n)).some.projection
  exact ⟨F, p, fun n ↦ (step n (F n)).some.trivial, fun n ↦ (step n (F n)).some.compatible⟩

end
end HigherToposTheory
