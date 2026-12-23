module

public import HigherToposTheory.Chapter3.MarkedOriginalSequentialEssentialImage
public import HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialEssentialImage
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

/-- An original countable monomorphic attachment sequence supplies
essential surjectivity of the actual right derived marked unstraightening. -/
private theorem markedOriginalRightEssentiallySurjective_of_sequential
    (M : MarkedOriginalObjectModelData.{u})
    [ModelCategory SmallSimplicialCategory.{u}] [ModelCategory MarkedSSet.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    {E : ℕ ⥤ SSet.{u}} (c : Cocone E) (hc : IsColimit c)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    (hStage : ∀ n, M.Criterion (E.obj n)) :
    (M.sharpModels c.pt).RightEssentiallySurjective := by
  let := M.slice c.pt
  let := M.projective (coherentRealization.obj c.pt)
  let : CategoryWithWeakEquivalences (MarkedSSetOver c.pt) := (M.slice c.pt).categoryWithWeakEquivalences
  let q := M.quillen c.pt
  let Q := (weakEquivalences (MarkedSSetOver c.pt)).Q
  let P := (weakEquivalences (MarkedRealizedDiagram c.pt)).Q
  change q.rightDerived.EssSurj
  constructor
  intro Y
  let X₀ := Q.objPreimage Y
  let X := FibrantObject.HoCat.resolutionObj X₀
  let a := FibrantObject.HoCat.iResolutionObj X₀
  obtain ⟨H, f, hH, hf⟩ :=
    exists_cartesianEquivalence_originalImage_of_sequential M hBC hMF c hc hmono hStage X inferInstance
  let : IsFibrant H := hH
  have hfw : weakEquivalences (MarkedSSetOver c.pt) f := by
    rw [M.slice_weak c.pt]
    exact hf
  have : IsIso (Q.map f) := Localization.inverts Q _ f hfw
  have : IsIso (Q.map a) := Localization.inverts Q _ a (mem_weakEquivalences _)
  exact ⟨P.obj H, ⟨(asIso (q.rightComparison.app H)).symm ≪≫
    (asIso (Q.map f)).symm ≪≫ (asIso (Q.map a)).symm ≪≫ Q.objObjPreimageIso Y⟩⟩

/-- For the same original marked models, the local criteria on the
literal skeletal stages imply essential surjectivity over the entire
original simplicial base. -/
private theorem markedOriginalRightEssentiallySurjective_of_skeletal
    (M : MarkedOriginalObjectModelData.{u})
    [ModelCategory SmallSimplicialCategory.{u}] [ModelCategory MarkedSSet.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (S : SSet.{u}) (hStage : ∀ n, M.Criterion ((SSet.relativeCellComplex S).F.obj n)) :
    (M.sharpModels S).RightEssentiallySurjective :=
  markedOriginalRightEssentiallySurjective_of_sequential M hBC hMF _ (SSet.relativeCellComplex S).isColimit
    (mono_markedStraighteningSkeletalSuccessor S) hStage

/-- The actual original model choices provide both the local skeletal
criteria and the right-derived essential image at every simplicial base. -/
private theorem exists_markedOriginalSkeletalCriteria_and_RightEssentiallySurjective :
    ∃ M : MarkedOriginalObjectModelData.{u},
      (∀ (n : ℕ) (S : SSet.{u}), M.Criterion ((SSet.relativeCellComplex S).F.obj n)) ∧
      ∀ S : SSet.{u}, (M.sharpModels S).RightEssentiallySurjective := by
  obtain ⟨M, hM⟩ := exists_markedOriginalCriterion_allSkeletalStages.{u}
  obtain ⟨N, _, _, hNF, _, _, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  obtain ⟨K, _, hKC, _, _⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := K
  exact ⟨M, hM, fun S ↦ markedOriginalRightEssentiallySurjective_of_skeletal M hKC hNF S (fun n ↦ hM n S)⟩

/-- The essential-image comparison for the literal skeletal sequence
of the walking edge. -/
private theorem movingEdge_originalSkeletalEssentialSurjectivity :
    ∃ M : MarkedOriginalObjectModelData.{u},
      (M.sharpModels (Δ[1] : SSet.{u})).RightEssentiallySurjective := by
  obtain ⟨M, _, h⟩ := exists_markedOriginalSkeletalCriteria_and_RightEssentiallySurjective.{u}
  exact ⟨M, h _⟩

end
end HigherToposTheory
