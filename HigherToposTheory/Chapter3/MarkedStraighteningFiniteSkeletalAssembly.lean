module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MarkedStraighteningQuillenAdjunction
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import all HigherToposTheory.Chapter3.MarkedOriginalAttachmentEssentialImage
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedPresentability
import all HigherToposTheory.Chapter3.MarkedCartesianModel
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration

/-!
# Original marked straightening on finite skeletal stages

The localization of the actual unstraightening supplies essential surjectivity
at each monomorphic attachment. The local sharp criterion then closes under
the actual skeletal successors.
-/

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram JoyalBergner

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The local sharp comparison uses the slice and projective models from the
same family as the original essential-image theorem. -/
private def MarkedOriginalObjectModelData.sharpModels (M : MarkedOriginalObjectModelData.{u})
    (S : SSet.{u}) : MarkedOriginalSharpModels S :=
  ⟨M.slice S, M.projective (coherentRealization.obj S), M.quillen S,
    M.slice_cofibrations S, M.slice_weak S, M.projective_cofibrations _,
    M.projective_weak _, M.projective_fibrations _, M.slice_all_cofibrant S⟩

section Attachment

variable [ModelCategory MarkedSSet.{u}] [ModelCategory SmallSimplicialCategory.{u}]
  [IsLocallyPresentable.{u} MarkedSSet.{u}] [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]

/-- A Cartesian weak equivalence from a fibrant replacement to a fibrant
original unstraightening puts the localization object in the right derived
essential image of the same original adjunction. -/
private theorem markedOriginalRightEssentiallySurjective_of_attachment
    (M : MarkedOriginalObjectModelData.{u})
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hSC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hSW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S} [Mono i]
    (s : IsPushout i j l r) (hA : M.Criterion A) (hT : M.Criterion T) (hB : M.Criterion B) :
    (M.sharpModels S).RightEssentiallySurjective := by
  let := M.slice S
  let := M.projective (coherentRealization.obj S)
  let : CategoryWithWeakEquivalences (MarkedSSetOver S) := (M.slice S).categoryWithWeakEquivalences
  let q := M.quillen S
  let Q := (weakEquivalences (MarkedSSetOver S)).Q
  let P := (weakEquivalences (MarkedRealizedDiagram S)).Q
  change q.rightDerived.EssSurj
  constructor
  intro Y
  let X₀ := Q.objPreimage Y
  let X := FibrantObject.HoCat.resolutionObj X₀
  let a := FibrantObject.HoCat.iResolutionObj X₀
  obtain ⟨H, f, hH, hf⟩ :=
    exists_cartesianEquivalence_originalImage_of_attachment M hLP hSC hSW hMF I hI
      s hA hT hB X inferInstance
  let : IsFibrant H := hH
  have hfw : weakEquivalences (MarkedSSetOver S) f := by
    rw [M.slice_weak S]
    exact hf
  have : IsIso (Q.map f) := Localization.inverts Q _ f hfw
  have : IsIso (Q.map a) := Localization.inverts Q _ a (mem_weakEquivalences _)
  exact ⟨P.obj H, ⟨(asIso (q.rightComparison.app H)).symm ≪≫
    (asIso (Q.map f)).symm ≪≫ (asIso (Q.map a)).symm ≪≫ Q.objObjPreimageIso Y⟩⟩

/-- The three local criteria on the given pushout span imply the criterion
on its actual apex for the original unstraightening adjunction. -/
private theorem markedOriginalCriterion_at_attachment
    (M : MarkedOriginalObjectModelData.{u})
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hSC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hSW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S} [Mono i]
    (s : IsPushout i j l r) (hA : M.Criterion A) (hT : M.Criterion T) (hB : M.Criterion B) :
    M.Criterion S :=
  markedOriginalCriterion_of_attachment s hSC (M.sharpModels A) (M.sharpModels T)
    (M.sharpModels B) (M.sharpModels S) hA hT hB
    (markedOriginalRightEssentiallySurjective_of_attachment M hLP hSC hSW hMF I hI s hA hT hB)

open SSet.relativeCellComplexOfMono in
/-- The induction uses the empty stage and the original coproducts of
boundaries and standard simplices at every literal successor. -/
private theorem markedOriginalCriterion_allSkeletalStages
    (M : MarkedOriginalObjectModelData.{u})
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hSC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hSW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] (hI : I.rlp = MarkedSSet.cofibrations.rlp) :
    ∀ (n : ℕ) (S : SSet.{u}), M.Criterion ((markedStraighteningSkeletalBases S).obj n).left :=
  markedOriginalCriterion_skeletalStages hSC M.sharpModels fun S n hA hT hB ↦
    markedOriginalRightEssentiallySurjective_of_attachment M hLP hSC hSW hMF I hI
      (isPushout_markedStraighteningSkeletalSuccessor S n) hA hT hB

end Attachment

private theorem markedCofibrationGenerators_isSmall :
    IsSmall.{u} MarkedSSet.cofibrationGenerators.{u} := by
  have hb : flatBoundaryGenerators.{u} = ofHoms (fun n : ℕ ↦ flat.map (SSet.boundary n).ι) := by
    apply le_antisymm
    · rintro _ _ _ ⟨n⟩
      exact ofHoms.mk n
    · rintro _ _ _ ⟨n⟩
      exact flatBoundaryGenerators.mk n
  have he : edgeMarkingGenerator.{u} = ofHoms (fun _ : Unit ↦ flatToSharp.app (Δ[1] : SSet.{u})) := by
    apply le_antisymm
    · rintro _ _ _ ⟨⟩
      exact ofHoms.mk ()
    · rintro _ _ _ ⟨⟨⟩⟩
      exact edgeMarkingGenerator.mk
  have : IsSmall.{u} flatBoundaryGenerators.{u} := hb ▸ isSmall_ofHoms _
  have : IsSmall.{u} edgeMarkingGenerator.{u} := he ▸ isSmall_ofHoms _
  constructor
  change Small.{u} (flatBoundaryGenerators.{u}.toSet ∪ edgeMarkingGenerator.{u}.toSet : Set _)
  infer_instance

/-- Choose original slice models and enriched projective models simultaneously
so that every local criterion and every object comparison uses these choices. -/
private theorem nonempty_markedOriginalObjectModelData
    [ModelCategory MarkedSSet.{u}] [IsLocallyPresentable.{u} MarkedSSet.{u}]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (J : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} J] (hJ : J.rlp = fibrations MarkedSSet.{u}) :
    Nonempty MarkedOriginalObjectModelData.{u} := by
  have hSlice (S : SSet.{u}) : ∃ M : ModelCategory (MarkedSSetOver S),
      @cofibrations (MarkedSSetOver S) _ M.categoryWithCofibrations = cofibrationsOver S ∧
        @weakEquivalences (MarkedSSetOver S) _ M.categoryWithWeakEquivalences =
          cartesianEquivalences S := by
    obtain ⟨M, _, hMC, hMW, _⟩ := exists_cartesianModelCategory S
    exact ⟨M, hMC, hMW⟩
  choose slice sliceC sliceW using hSlice
  choose projective projectiveC projectiveW projectiveF using
    fun B ↦ exists_projectiveMarkedDiagramModelCategory_of_absolute (B := B) hC hW J hJ
  refine ⟨⟨slice, projective, sliceC, sliceW, fun S X ↦ ?_, projectiveC, projectiveW,
    projectiveF, fun B ↦ ?_, fun S ↦ ?_⟩⟩
  · let := slice S
    exact allCofibrant_of_originalSliceClasses (sliceC S) X
  · let := projective B
    ext _ _ f
    change (fibrations _ f ∧ weakEquivalences _ f) ↔ _
    rw [projectiveF B, projectiveW B]
    change ((∀ b, (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp (component f b)) ∧
      (∀ b, absoluteCartesianEquivalences (component f b))) ↔
      ∀ b, MarkedSSet.cofibrations.rlp (component f b)
    rw [← forall_and, ← hF, ← hW, ← hC, cofibrations_rlp]
    rfl
  · let := slice S
    let := projective (coherentRealization.obj S)
    exact coherentMarkedStraightening_isQuillenAdjunction (𝟙 _) (sliceC S) (sliceW S)
      (projectiveC _) (projectiveF _)

/-- For actual original model classes, all skeletal stages have the local
criterion, with the Bergner and absolute models given by their existence
theorems. -/
private theorem exists_markedOriginalCriterion_allSkeletalStages :
    ∃ M : MarkedOriginalObjectModelData.{u},
      ∀ (n : ℕ) (S : SSet.{u}), M.Criterion ((markedStraighteningSkeletalBases S).obj n).left := by
  obtain ⟨N, hNC, hNW, hNF, J, hJSmall, hJ⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := hJSmall
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  let : absoluteCartesianEquivalences.{u}.IsStableUnderRetracts := by
    rw [← hNW]
    infer_instance
  obtain ⟨M⟩ := nonempty_markedOriginalObjectModelData hNC hNW hNF J hJ
  obtain ⟨K, hLP, hKC, hKW, _⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := K
  let := markedCofibrationGenerators_isSmall.{u}
  have hI : MarkedSSet.cofibrationGenerators.{u}.rlp = MarkedSSet.cofibrations.rlp := by
    rw [← MarkedSSet.weakSaturation_cofibrationGenerators, rlp_weakSaturation]
  exact ⟨M, markedOriginalCriterion_allSkeletalStages M hLP hKC hKW hNF _ hI⟩

end
end HigherToposTheory

public section

open CategoryTheory HomotopicalAlgebra SSet

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

/-- The original marked straightening criterion holds at every literal stage
of the skeletal filtration and for every finite-dimensional simplicial set.
All stages and finite-dimensional bases use the same family of Cartesian
slice and enriched projective models. -/
theorem exists_originalMarkedStraighteningSkeletalCriteria :
    ∃ (slice : ∀ S : SSet.{u}, ModelCategory (MarkedSSetOver S))
      (projective : ∀ B : SmallSimplicialCategory.{u}, ModelCategory (MarkedSimplicialPresheafDiagram B))
      (quillen : ∀ S, letI := slice S; letI := projective (coherentRealization.obj S)
        IsQuillenAdjunction (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S)))),
      (∀ S, @cofibrations (MarkedSSetOver S) _ (slice S).categoryWithCofibrations = cofibrationsOver S) ∧
      (∀ S, @weakEquivalences (MarkedSSetOver S) _ (slice S).categoryWithWeakEquivalences =
        cartesianEquivalences S) ∧
      (∀ S (X : MarkedSSetOver S), letI := slice S; IsCofibrant X) ∧
      (∀ B, letI := projective B; cofibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveCofibrations B) ∧
      (∀ B, letI := projective B; weakEquivalences (MarkedSimplicialPresheafDiagram B) =
        projectiveWeakEquivalences B) ∧
      (∀ B, letI := projective B; fibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveFibrations B) ∧
      (∀ B, letI := projective B; trivialFibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveTrivialFibrations B) ∧
      (∀ (S : SSet.{u}) (n : ℕ),
        let T := (SSet.relativeCellComplex S).F.obj n
        letI := slice T; letI := projective (coherentRealization.obj T)
        (quillen T).WeakEquivalenceCriterion) ∧
      (∀ (S : SSet.{u}) (n : ℕ) [S.HasDimensionLT n],
        letI := slice S; letI := projective (coherentRealization.obj S)
        (quillen S).WeakEquivalenceCriterion) := by
  obtain ⟨M, h⟩ := exists_markedOriginalCriterion_allSkeletalStages.{u}
  refine ⟨M.slice, M.projective, M.quillen, M.slice_cofibrations, M.slice_weak,
    M.slice_all_cofibrant, M.projective_cofibrations, M.projective_weak, M.projective_fibrations,
    M.projective_trivialFibrations, fun S n ↦ h n S, ?_⟩
  intro S n _
  exact markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso S n)
    (M.sharpModels _) (M.sharpModels S) (h n S)

end HigherToposTheory
