module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentFatCartesian
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatCartesian
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftResolution
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFibrations
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private abbrev MarkedOriginalSharpModels.Criterion {S : SSet.{u}} (M : MarkedOriginalSharpModels S) :=
  letI : ModelCategory (MarkedSSetOver S) := M.slice
  letI : ModelCategory (Rdg S) := M.projective
  M.adjunction.WeakEquivalenceCriterion

variable {S : SSet.{u}} [ModelCategory MarkedSSet.{u}] [ModelCategory (Rdg S)]

private theorem markedLocalStage_geometric {T : SSet.{u}} (p : T ⟶ S)
    (M : MarkedOriginalSharpModels T) (hEq : M.Criterion)
    (F G : Rdg S) [IsFibrant G]
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hFP : fibrations (Rdg S) = projectiveFibrations (coherentRealization.obj S))
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom)
    (q : letI : ModelCategory (Rdg T) := M.projective; MarkedFatFibrantResolution (realizedLocalDiagram p F)) :
    letI : ModelCategory (Rdg T) := M.projective
    simplicialGeometricWeakEquivalences (refinedEndRoof (coherentRealization.map p) F G q) ∧
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd q.obj (realizedLocalDiagram p G)) ∧
    simplicialGeometricWeakEquivalences (sharpMapOverPrecomp ((markedUn (S := T)).map q.projection)
      (unstraightenedLocal p G)) := by
  let : ModelCategory (Rdg T) := M.projective
  have hf : IsFibrant (realizedLocalDiagram p G) :=
    isFibrant_restrict_of_originalClasses _ hMF M.projective_fibrations hFP G
  have hc : IsCofibrant (markedFatBar (realizedLocalDiagram p F)) := (cofibration_iff _).2
    (M.projective_cofibrations.symm ▸ projectiveCofibrations_markedFatBar (realizedLocalDiagram p F) _ initialIsInitial)
  have hU : markedAnodyne.rlp (unstraightenedLocal p G).hom :=
    markedAnodyne.rlp.of_isPullback (isPullback_originalUnstraighteningProjection p G) hG
  exact M.localVertex hEq (realizedLocalDiagram p F) (realizedLocalDiagram p G) q hf hc hU

private theorem markedLocalStage_endKan {T : SSet.{u}} (p : T ⟶ S)
    (M : MarkedOriginalSharpModels T) (F G : Rdg S) [IsFibrant G]
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hFP : fibrations (Rdg S) = projectiveFibrations (coherentRealization.obj S))
    (q : letI : ModelCategory (Rdg T) := M.projective; MarkedFatFibrantResolution (realizedLocalDiagram p F)) :
    letI : ModelCategory (Rdg T) := M.projective
    (markedSharpDiagramEnd q.obj (realizedLocalDiagram p G)).KanComplex := by
  let : ModelCategory (Rdg T) := M.projective
  let : IsFibrant (realizedLocalDiagram p G) :=
    isFibrant_restrict_of_originalClasses _ hMF M.projective_fibrations hFP G
  let : IsCofibrant q.obj := q.isCofibrant
  exact markedSharpDiagramEnd_kan_of_model M.projective_cofibrations M.projective_fibrations _ _

omit [ModelCategory MarkedSSet.{u}] [ModelCategory (Rdg S)] in
private theorem originalLocalSlice_kan {T : SSet.{u}} (p : T ⟶ S) (G : Rdg S)
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) (X : MarkedSSetOver T) :
    (sharpMapOver X (unstraightenedLocal p G) : SSet.{u}).KanComplex :=
  (isGreatest_kanSubcomplex_sharpMapOver X
    (markedAnodyne.rlp.of_isPullback (isPullback_originalUnstraighteningProjection p G) hG)).1

variable {A T B : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}

/-- The original sharp unstraightening comparison is a weak equivalence
under a monomorphic attachment when the original marked Quillen
criterion holds on the attached bases and their common attaching base. -/
private theorem geometricWeakEquivalence_originalSharpEnd_of_attachment
    [ModelCategory (SmallSimplicialCategory.{u})] (s : IsPushout i j l r) [Mono i]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hMC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hPC : cofibrations (Rdg S) = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences (Rdg S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations (Rdg S) = projectiveFibrations (coherentRealization.obj S))
    (MA : MarkedOriginalSharpModels A) (MT : MarkedOriginalSharpModels T) (MB : MarkedOriginalSharpModels B)
    (hA : MA.Criterion) (hT : MT.Criterion) (hB : MB.Criterion)
    (F G : Rdg S) [IsCofibrant F] [IsFibrant F] [IsFibrant G]
    (hG : markedAnodyne.rlp (unstraightenedGlobal G).hom) :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  let : ModelCategory (Rdg A) := MA.projective
  let : ModelCategory (Rdg T) := MT.projective
  let : ModelCategory (Rdg B) := MB.projective
  let a := coherentRealization.map (i ≫ l)
  let hl := leftRealizedBoundary (i := i) (l := l)
  let hr := rightRealizedBoundary s
  let d : RealizedSharpAttachmentRefinements s F G :=
    chooseSharpAttachmentRefinements a hl hr F G hMW hMF MA.projective_cofibrations MT.projective_cofibrations
      MB.projective_cofibrations MA.projective_fibrations MT.projective_fibrations MB.projective_fibrations hPF
      MA.projective_weak MT.projective_weak MB.projective_weak
  let hFat := originalSharpAttachmentFat_cartesian s F G hMC hMW hBC hPC hPW hPF
  let V := sharpFatAttachmentSquare a hl hr F G hFat
  let Q := refinedSharpAttachmentOriginalSquare a hl hr F G d
  let U := realizedSharpRefinedSliceSquare s F G hG d
  let X := originalSliceAttachmentSquare s F G hG
  let lf : Q.Comparison V := originalSharpAttachmentFatComparison a hl hr F G d hFat
  let rf : X.Comparison U := realizedSharpAttachmentSliceRoof s F G hG d
  let c : Q.Comparison U := realizedSharpAttachmentComparison s F G hG d
  have hLeft : lf.Equivalences := originalSharpAttachmentFatComparison_geometric a hl hr F G d hFat
    (refinedSharpAttachmentFatComparison_geometric a hl hr F G hMW hMF MA.projective_cofibrations
      MT.projective_cofibrations MB.projective_cofibrations hPC MA.projective_fibrations MT.projective_fibrations
      MB.projective_fibrations hPF hPW d hFat)
  obtain ⟨_, hlc, hlr⟩ := markedLocalStage_geometric l MT hT F G hMF hPF hG d.left
  obtain ⟨_, hrc, hrr⟩ := markedLocalStage_geometric r MB hB F G hMF hPF hG d.right
  obtain ⟨_, hac, har⟩ := markedLocalStage_geometric (i ≫ l) MA hA F G hMF hPF hG d.overlap
  have hMiddle : c.LocalEquivalences := ⟨hlc, hrc, hac⟩
  have hRight : rf.Equivalences := ⟨⟨hlr, hrr, har⟩,
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_isIso (𝟙 X.apex))⟩
  let : V.ObjectwiseKan := ⟨kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF,
    kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF, kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF,
    kanComplex_markedRestrictedFatSharpEnd F G _ hPC hPF⟩
  let : Q.ObjectwiseKan := ⟨markedSharpDiagramEnd_kan_of_model hPC hPF G F,
    markedLocalStage_endKan l MT F G hMF hPF d.left, markedLocalStage_endKan r MB F G hMF hPF d.right,
    markedLocalStage_endKan (i ≫ l) MA F G hMF hPF d.overlap⟩
  have hK := (isGreatest_kanSubcomplex_sharpMapOver (unstraightenedGlobal F) hG).1
  let : U.ObjectwiseKan := ⟨hK, originalLocalSlice_kan l G hG _, originalLocalSlice_kan r G hG _,
    originalLocalSlice_kan (i ≫ l) G hG _⟩
  let : X.ObjectwiseKan := ⟨hK, originalLocalSlice_kan l G hG _, originalLocalSlice_kan r G hG _,
    originalLocalSlice_kan (i ≫ l) G hG _⟩
  exact SharpMappingSquare.geometricWeakEquivalence_of_homotopyCartesian_roofs
    lf rf c hLeft hRight hMiddle hFat (originalSliceAttachment_cartesian s F G hG)

end
end HigherToposTheory
