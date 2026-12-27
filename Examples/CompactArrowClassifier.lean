module

public import Examples.CompactArrowUniformRank
public import HigherToposTheory.Chapter7.CompactArrowClassifier

import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms

/-! The ambient coproduct of the four-point display over the point and the identity over the
empty space is again compact étale-locally constant. The two original targets are distinct. -/

public section

open CategoryTheory MonoidalClosed SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The two arrows over different targets have an actual ambient coproduct in the class. -/
theorem moving_targets_coproduct_etaleLocallyConstantCompact :
    ∃ c : simplicialRightCone (nerve (Discrete (ULift.{1} Bool))) ⟶
        (ihom (Δ[1] : SSet.{1})).obj Y,
      IsColimitDiagram c ∧ U ≠ V ∧
      arrowVertexEquiv Y (SSet.yonedaEquiv
        (discreteNerveVertex _ ⟨true⟩ ≫ simplicialRightConeDiagram.app _ ≫ c)) =
          SSet.yonedaEquiv.symm arrow.edge ∧
      arrowVertexEquiv Y (SSet.yonedaEquiv
        (discreteNerveVertex _ ⟨false⟩ ≫ simplicialRightConeDiagram.app _ ≫ c)) =
          (SSet.const (X := (Δ[1] : SSet.{1})) V) ∧
      arrowVertexEquiv Y (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c)) ∈ L := by
  let I := ULift.{1} Bool
  let K := nerve (Discrete I)
  let M := (ihom (Δ[1] : SSet.{1})).obj Y
  let f : I → ((Δ[1] : SSet.{1}) ⟶ Y) := fun i ↦
    if i.down then SSet.yonedaEquiv.symm arrow.edge else SSet.const V
  let X : I → M _⦋0⦌ := fun i ↦ (arrowVertexEquiv Y).symm (f i)
  let p : K ⟶ M := discreteDiagram X
  have : FunctorToTypes.Small.{0} K := LocalMorphismClasses.small_simplicialSet_discrete I
  obtain ⟨cone, hcone, hCol⟩ := exists_colimitDiagram_functorSimplicialSet
    (K := K) (S := (Δ[1] : SSet.{1})) (D := Y) p
    (fun _ ↦ isInfinityTopos_spaces.admitsSmallColimits _)
  let c : simplicialRightConeFunctor.obj K ⟶ M := cone
  have hc : simplicialRightConeDiagram.app K ≫ c = p := hcone
  have hLeg (i : I) : arrowVertexEquiv Y (SSet.yonedaEquiv
      (discreteNerveVertex I i ≫ simplicialRightConeDiagram.app K ≫ c)) = f i := by
    rw [hc]
    dsimp only [p]
    rw [discreteNerveVertex_comp_discreteDiagram, Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply _ _
  have hMembers (i : I) : f i ∈ L := by
    rcases i with ⟨b⟩
    cases b
    · exact const_mem_etaleLocallyConstantCompactArrows isInfinityTopos_spaces V
    · exact arrow_mem
  have hTargets : U ≠ V := by
    obtain ⟨_, _, _, h, _, _⟩ := moving_targets_common_relativeCompactRank 0
    exact h
  refine ⟨c, hCol, hTargets, hLeg ⟨true⟩, hLeg ⟨false⟩, ?_⟩
  exact isCoproductStableArrowClass_etaleLocallyConstantCompactArrows isInfinityTopos_spaces
    I c hCol (fun i ↦ (hLeg i).symm ▸ hMembers i)

/-- The actual class for spaces has a classifying object. -/
theorem exists_compactArrowClassifier_spaces :
    ∃ z : Y _⦋0⦌, IsClassifyingObject L z :=
  exists_classifyingObject_etaleLocallyConstantCompactArrows isInfinityTopos_spaces

end

end HigherToposTheory.Examples.CompactArrowPointComma
