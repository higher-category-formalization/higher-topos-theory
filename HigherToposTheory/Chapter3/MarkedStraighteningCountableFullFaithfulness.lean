module

public import HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialLimitDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedUnstraighteningSharpCounitDetection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Full faithfulness of original marked unstraightening

This is the fully faithful part of HTT Theorem 3.2.0.1 (pp. 169–170) over
the original realized base. The strict sharp comparison descends along
the literal skeletal colimit. Counit detection then gives full faithfulness
on the model localizations.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

local notation "Diagram" S => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

private theorem originalSharpEnd_geometric_of_skeletalCriteria {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S)
    (stage : ∀ n, MarkedOriginalSharpModels ((SSet.relativeCellComplex S).F.obj n))
    (hStage : ∀ n, (stage n).Criterion)
    (F G : Diagram S)
    (hF : letI := M.projective; IsCofibrant F ∧ IsFibrant F)
    (hG : letI := M.projective; IsFibrant G) :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  obtain ⟨N, _, hNW, hNF, _⟩ := exists_originalAbsoluteModel.{u}
  let := N
  let := M.projective
  let : IsCofibrant F := hF.1
  let : IsFibrant F := hF.2
  let : IsFibrant G := hG
  exact geometricWeakEquivalence_originalSharpEnd_of_sequentialAttachment
    (markedStraighteningSkeletalBases S) (markedStraighteningSkeletalLegs S) F G
    (isColimit_markedStraighteningSkeletalBases S) (mono_markedStraighteningSkeletalSuccessor S)
    hNW hNF M.projective_cofibrations M.projective_weak M.projective_fibrations
    (originalUnstraightening_markedAnodyne_rlp M G hG) stage hStage

/-- The sharp counit test makes the counit of the literal derived
adjunction invertible on the whole projective localization. -/
private theorem originalDerivedCounit_isIso_of_sharpEnd {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S)
    (hSharp : letI := M.projective
      ∀ (F G : Diagram S) [IsCofibrant F] [IsFibrant F] [IsFibrant G],
        simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G)) :
    letI := M.slice; letI := M.projective; IsIso M.adjunction.derivedAdjunction.counit := by
  let := M.slice
  let := M.projective
  let q := M.adjunction
  let E := markedAdj (S := S)
  let Q := (weakEquivalences (Diagram S)).Q
  have atBifibrant (F : Diagram S) [IsCofibrant F] [IsFibrant F] :
      IsIso (q.derivedAdjunction.counit.app (Q.obj F)) := by
    let X := (markedUn (S := S)).obj F
    let := M.slice_allCofibrant X
    have hWeak : WeakEquivalence (E.counit.app F) :=
      (originalSharpEnd_equivalences_iff_counit q M.slice_cofibrations M.slice_weak
        M.projective_cofibrations M.projective_weak M.projective_fibrations M.slice_allCofibrant F).1
        (fun G _ _ ↦ hSharp F G)
    have hTranspose : E.homEquiv X F (E.counit.app F) = 𝟙 X := by
      rw [Adjunction.homEquiv_unit, E.right_triangle_components]
    have h := q.derived_homEquiv (E.counit.app F)
    change (q.derivedAdjunction.homEquiv _ _)
        (q.leftComparison.app X ≫ Q.map (E.counit.app F)) =
      (weakEquivalences (MarkedSSetOver S)).Q.map (E.homEquiv X F (E.counit.app F)) ≫
        q.rightComparison.app F at h
    rw [hTranspose, CategoryTheory.Functor.map_id, Category.id_comp] at h
    have hCounit := congrArg (q.derivedAdjunction.homEquiv _ _).symm h
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at hCounit
    change _ = q.leftDerived.map (q.rightComparison.app F) ≫
      q.derivedAdjunction.counit.app (Q.obj F) at hCounit
    have : IsIso (Q.map (E.counit.app F)) := Localization.inverts Q _ _ (mem_weakEquivalences _)
    exact (isIso_comp_left_iff (q.leftDerived.map (q.rightComparison.app F)) _).1
      (by rw [← hCounit]; infer_instance)
  have atObject (Y : (weakEquivalences (Diagram S)).Localization) :
      IsIso (q.derivedAdjunction.counit.app Y) := by
    let F := Q.objPreimage Y
    let G := FibrantObject.HoCat.resolutionObj F
    let H := CofibrantObject.HoCat.resolutionObj G
    let i := FibrantObject.HoCat.iResolutionObj F
    let p := CofibrantObject.HoCat.pResolutionObj G
    let : IsFibrant H := isFibrant_of_fibration p
    have : IsIso (Q.map i) := Localization.inverts Q _ i (mem_weakEquivalences i)
    have : IsIso (Q.map p) := Localization.inverts Q _ p (mem_weakEquivalences p)
    let e := asIso (Q.map p) ≪≫ (asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y
    exact (NatTrans.isIso_app_iff_of_iso _ e).1 (atBifibrant H)
  exact NatIso.isIso_of_isIso_app _

private theorem originalRightFullyFaithful_of_skeletalCriteria {S : SSet.{u}}
    (M : MarkedOriginalSharpModels S)
    (stage : ∀ n, MarkedOriginalSharpModels ((SSet.relativeCellComplex S).F.obj n))
    (hStage : ∀ n, (stage n).Criterion) :
    letI := M.slice; letI := M.projective
    M.adjunction.rightDerived.Full ∧ M.adjunction.rightDerived.Faithful := by
  let := M.slice
  let := M.projective
  have := originalDerivedCounit_isIso_of_sharpEnd M fun F G _ _ _ ↦
    originalSharpEnd_geometric_of_skeletalCriteria M stage hStage F G
      ⟨inferInstance, inferInstance⟩ inferInstance
  let ff := M.adjunction.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  exact ⟨ff.full, ff.faithful⟩

/-- The original comparison uses the supplied model family at the ambient
base and at every literal skeletal stage. -/
private theorem markedOriginalRightFullyFaithful_of_skeletalStages
    (M : MarkedOriginalObjectModelData.{u}) (S : SSet.{u})
    (hStage : ∀ n, M.Criterion ((SSet.relativeCellComplex S).F.obj n)) :
    letI := M.slice S; letI := M.projective (coherentRealization.obj S)
    (M.quillen S).rightDerived.Full ∧ (M.quillen S).rightDerived.Faithful :=
  originalRightFullyFaithful_of_skeletalCriteria (M.sharpModels S)
    (fun n ↦ M.sharpModels ((SSet.relativeCellComplex S).F.obj n)) hStage

/-- The same-family endpoint for assembling the skeletal criterion with the
right-derived essential image at the ambient base. -/
private theorem markedOriginalCriterion_of_skeletalStages
    (M : MarkedOriginalObjectModelData.{u}) (S : SSet.{u})
    (hStage : ∀ n, M.Criterion ((SSet.relativeCellComplex S).F.obj n))
    (hEss : (M.sharpModels S).RightEssentiallySurjective) : M.Criterion S := by
  let := M.slice S
  let := M.projective (coherentRealization.obj S)
  obtain ⟨hFull, hFaithful⟩ := markedOriginalRightFullyFaithful_of_skeletalStages M S hStage
  exact (M.quillen S).right_isEquivalence_iff_criterion.1 ⟨hFaithful, hFull, hEss⟩

public section

/-- For the original Cartesian slice and enriched projective model classes,
the right-derived functor of the original marked adjunction is fully faithful
over every simplicial base. -/
theorem coherentMarkedUnstraightening_rightDerived_fullyFaithful {S : SSet.{u}}
    [slice : ModelCategory (MarkedSSetOver S)]
    [projective : ModelCategory (Diagram S)]
    (q : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations (Diagram S) = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences (Diagram S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations (Diagram S) = projectiveFibrations (coherentRealization.obj S)) :
    q.rightDerived.Full ∧ q.rightDerived.Faithful := by
  obtain ⟨M, hM⟩ := exists_markedOriginalCriterion_allSkeletalStages.{u}
  let A : MarkedOriginalSharpModels S :=
    ⟨slice, projective, q, hC, hW, hPC, hPW, hPF, allCofibrant_of_originalSliceClasses hC⟩
  exact originalRightFullyFaithful_of_skeletalCriteria A
    (fun n ↦ M.sharpModels ((SSet.relativeCellComplex S).F.obj n)) (fun n ↦ hM n S)

/-- Essential surjectivity of the same right-derived functor completes the
weak-equivalence criterion for the original marked adjunction. -/
theorem coherentMarkedStraightening_weakEquivalenceCriterion_of_rightDerivedEssSurj {S : SSet.{u}}
    [ModelCategory (MarkedSSetOver S)] [ModelCategory (Diagram S)]
    (q : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations (Diagram S) = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences (Diagram S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations (Diagram S) = projectiveFibrations (coherentRealization.obj S))
    (hEss : q.rightDerived.EssSurj) :
    q.WeakEquivalenceCriterion := by
  obtain ⟨hFull, hFaithful⟩ :=
    coherentMarkedUnstraightening_rightDerived_fullyFaithful q hC hW hPC hPW hPF
  exact q.right_isEquivalence_iff_criterion.1 ⟨hFaithful, hFull, hEss⟩

end
end HigherToposTheory
