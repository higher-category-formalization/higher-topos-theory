module

import all HigherToposTheory.Chapter7.BoundedConnectedAffineMappingCone
import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentCoefficientConeComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter5.AccessibleCompactRestriction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.HypercoverNativeCoconeLift
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization

/-! Restrict the original coherent comparison of coefficient cones to the literal
bounded connected affine étale stages. -/

open AlgebraicGeometry CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality SliceClassification
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (X : Scheme.{u})

private abbrev etaleTerminalChart : Site X := ⊤_ (Site X)

private abbrev jointUL := SSet.uliftFunctor.{u + 2, u + 1}

private abbrev liftedBoundedIndex :=
  jointUL.{u}.obj (BoundedMappingIndex (topology X) (etaleTerminalChart X))

private abbrev liftedJointIndex :=
  jointUL.{u}.obj (boundedConnectedAffineIndex X : SSet.{u + 1}).op

private abbrev jointLiftedInclusion : (liftedJointIndex X) ⟶ (liftedBoundedIndex X) :=
  jointUL.{u}.map (boundedConnectedAffineMappingInclusion X)

private theorem jointLiftedInclusion_cofinal [IsLocallyNoetherian X] :
    IsCofinal (jointLiftedInclusion X) :=
  (isCofinal_cofinalLift_iff.{u + 1, u + 2} _).2 (boundedConnectedAffineMappingInclusion_cofinal X)

private abbrev jointConeMap := simplicialRightConeFunctor.map (jointLiftedInclusion X)

private abbrev jointConePre := (MonoidalClosed.pre (jointConeMap X)).app spaces.{u + 1}
private abbrev jointBasePre := (MonoidalClosed.pre (jointLiftedInclusion X)).app spaces.{u + 1}
private abbrev coneProjection (K : SSet.{u + 2}) :=
  (MonoidalClosed.pre (simplicialRightConeDiagram.app K)).app spaces.{u + 1}

private theorem jointConePre_projection :
    jointConePre X ≫ coneProjection (liftedJointIndex X) = coneProjection (liftedBoundedIndex X) ≫ jointBasePre X := by
  rw [← AccessibleLocalization.pre_comp_app, ← AccessibleLocalization.pre_comp_app, ← simplicialRightConeDiagram.naturality, Functor.id_map]

private theorem jointEvaluatedClassifier_projection {B : SSet.{u + 2}} (k : B ⟶ jointUL.{u}.obj spaces.{u}) :
    ((k ≫ liftedEvaluationFamily (topology X) (etaleTerminalChart X)) ≫ jointConePre X) ≫
      coneProjection (liftedJointIndex X) =
        (k ≫ evaluationBaseClassifier (topology X) (X := etaleTerminalChart X)) ≫ jointBasePre X := by
  rw [Category.assoc (k ≫ _), jointConePre_projection, ← Category.assoc]
  rfl

private theorem jointConePre_vertex {B : SSet.{u + 2}}
    (F : B ⟶ (ihom (simplicialRightCone (liftedBoundedIndex X))).obj spaces.{u + 1}) (b : B _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm ((F ≫ jointConePre X).app (op ⦋0⦌) b) =
      jointConeMap X ≫ (functionSpaceVertexEquiv _ _).symm (F.app (op ⦋0⦌) b) := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  rfl

private theorem jointCone_leg (q : simplicialRightCone (liftedBoundedIndex X) ⟶ spaces.{u + 1}) (a : (liftedJointIndex X) _⦋0⦌) :
    (colimitConeLeg (jointConeMap X ≫ q) a).edge =
      (colimitConeLeg q ((jointLiftedInclusion X).app (op ⦋0⦌) a)).edge := by
  rw [colimitConeLeg_edge, colimitConeLeg_edge]
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialRightConeFunctor.map (SSet.const a) ≫ jointConeMap X ≫ q) =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const ((jointLiftedInclusion X).app (op ⦋0⦌) a)) ≫ q)
  rw [← Functor.map_comp_assoc, SSet.const_comp]

private theorem jointCone_apex (q : simplicialRightCone (liftedBoundedIndex X) ⟶ spaces.{u + 1}) :
    colimitConeApex (jointConeMap X ≫ q) = colimitConeApex q :=
  coneApex_restrict (jointLiftedInclusion X) q

/-- The native evaluated base reads the original mapping classifier at each test
after precomposition by the actual joint opposite inclusion. -/
private theorem jointNativeEvaluation_base (W : KanCat.{u}) :
    colimitConeDiagram (boundedConnectedAffineMappingCone X ≫ evalAtVertex (spaces.ofKan W) spaces.{u}) =
      (functionSpaceVertexEquiv _ _).symm
        ((boundedMappingDiagram (topology X) (etaleTerminalChart X) ≫ (MonoidalClosed.pre (boundedConnectedAffineMappingInclusion X)).app spaces.{u}).app
          (op ⦋0⦌) (spaces.ofKan W)) := by
  have h := boundedConnectedAffineMappingDiagram_eq X
  change transposeFamily (simplicialRightConeDiagram.app _ ≫ boundedConnectedAffineMappingCone X) = _ at h
  rw [← h, ← transposeFamily_apply, transposeFamily_twice]
  rfl

/-- The evaluated cone on the joint stages is the universe lift of the same
native restricted cocone. -/
private theorem jointLiftedEvaluationCone_eq (W : KanCat.{u}) :
    jointConeMap X ≫ liftedOriginalEvaluationCone (topology X) (etaleTerminalChart X) W =
      IndAmbient.liftCone.{u + 1, u + 2}
        (boundedConnectedAffineMappingCone X ≫ evalAtVertex (spaces.ofKan W) spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
  let i := boundedConnectedAffineMappingInclusion X
  let q := boundedMappingCone (topology X) (etaleTerminalChart X) ≫ evalAtVertex (spaces.ofKan W) spaces.{u}
  let l := uliftJoinStdIso.{u + 1, u + 2} (BoundedMappingIndex (topology X) (etaleTerminalChart X)) ⦋0⦌
  let m := uliftJoinStdIso.{u + 1, u + 2} (boundedConnectedAffineIndex X : SSet.{u + 1}).op ⦋0⦌
  have h : simplicialRightConeFunctor.map (jointUL.{u}.map i) ≫ l.inv =
      m.inv ≫ jointUL.{u}.map (simplicialRightConeFunctor.map i) := by
    apply (Iso.comp_inv_eq l).2
    rw [Category.assoc]
    apply (Iso.eq_inv_comp m).2
    exact (HoyoisFullDHI.joinLift_naturality.{u + 1, u + 2} i).symm
  unfold liftedOriginalEvaluationCone originalEvaluationCone IndAmbient.liftCone
    boundedConnectedAffineMappingCone
  change simplicialRightConeFunctor.map (jointUL.{u}.map i) ≫ (l.inv ≫ jointUL.{u}.map q) ≫ spacesValueUniverseLift.{u} =
    (m.inv ≫ jointUL.{u}.map ((simplicialRightConeFunctor.map i ≫ boundedMappingCone (topology X) (etaleTerminalChart X)) ≫
      evalAtVertex (spaces.ofKan W) spaces.{u})) ≫ spacesValueUniverseLift.{u}
  simp only [q, Category.assoc, Functor.map_comp]
  rw [← Category.assoc (simplicialRightConeFunctor.map (jointUL.{u}.map i)), h, Category.assoc]

private theorem jointLiftedEvaluationCone_isColimit [IsLocallyNoetherian X] (W : KanCat.{u}) :
    IsColimitDiagram (jointConeMap X ≫ liftedOriginalEvaluationCone (topology X) (etaleTerminalChart X) W) := by
  let : FunctorToTypes.Small.{u} (boundedConnectedAffineIndex X : SSet.{u + 1}).op :=
    fun n ↦ inferInstanceAs (Small.{u} ((boundedConnectedAffineIndex X : SSet.{u + 1}).obj n))
  let : FunctorToTypes.Small.{u} (liftedJointIndex X) := IndAmbient.small_lift _
  let k : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const (spaces.ofKan W)
  let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))
  have h := (isColimitDiagram_functorSpaces_iff _).1
    (isColimitDiagram_boundedConnectedAffineMappingCone_pre X k) z
  rw [Category.assoc, evalAtVertex_pre] at h
  have hz : k.app (op ⦋0⦌) z = spaces.ofKan W := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
  rw [hz] at h
  exact (jointLiftedEvaluationCone_eq X W).symm ▸
    preservesSmallColimits_spacesValueUniverseLift _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 h)

variable (I : ModelCategory ((Site X)ᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations ((Site X)ᵒᵖ ⥤ SSet.{u}) =
      injectiveCofibrations (Site X)ᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences ((Site X)ᵒᵖ ⥤ SSet.{u}) =
      diagramWeakEquivalences (Site X)ᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations ((Site X)ᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- The original family equivalence over the actual joint opposite index.
Both cone families retain the original chosen colimits at their coefficient
vertices. Its projected edge is the original classifier edge precomposed
by the same inclusion. -/
private theorem exists_jointCoefficientConeComparison [IsLocallyNoetherian X]
    {B : SSet.{u + 2}} (k : B ⟶ jointUL.{u}.obj spaces.{u}) :
    let hX := terminalIsTerminal (C := Site X)
    let q := (k ≫ liftedEvaluationFamily (topology X) (etaleTerminalChart X)) ≫ jointConePre X
    let E := homotopyPrecomp k (coefficientClassifierComparison (topology X) hX I hIcof hIw dI)
    ∃ r : B ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1},
      r ≫ coneProjection (liftedJointIndex X) = (k ≫ literalBoundedMappingClassifier (topology X) hX) ≫ jointBasePre X ∧
      (∀ (b : B _⦋0⦌) (W : KanCat.{u}), k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) →
        (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) b) =
          jointConeMap X ≫ liftedOriginalEvaluationCone (topology X) (etaleTerminalChart X) W ∧
        (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b) =
          jointConeMap X ≫ boundedSourceCone (topology X) (etaleTerminalChart X) W) ∧
      (∀ b : B _⦋0⦌,
        IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) b)) ∧
        IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b))) ∧
      ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
        IsIso (homMk t) ∧
          ((ihom B).map (coneProjection (liftedJointIndex X))).app (op ⦋1⦌) t.edge =
            ((ihom B).map (jointBasePre X)).app (op ⦋1⦌) (natTransEdge E).edge := by
  let hX := terminalIsTerminal (C := Site X)
  let q := k ≫ liftedEvaluationFamily (topology X) (etaleTerminalChart X)
  obtain ⟨r, hr, hv, t, ht, hb⟩ := exists_coherentCoefficientConeComparison (topology X) hX I hIcof hIw dI k
  have hqv (b) (W : KanCat.{u}) (h : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W)) :
      (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) b) =
        liftedOriginalEvaluationCone (topology X) (etaleTerminalChart X) W := by
    change (functionSpaceVertexEquiv _ _).symm ((liftedEvaluationFamily (topology X) (etaleTerminalChart X)).app (op ⦋0⦌)
      (k.app (op ⦋0⦌) b)) = _
    rw [h]
    exact liftedEvaluationFamily_vertex (topology X) (etaleTerminalChart X) (spaces.ofKan W)
  have hrv (b) (W : KanCat.{u}) (h : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W)) :
      (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b) = boundedSourceCone (topology X) (etaleTerminalChart X) W := by
    rw [hv b W h, Equiv.symm_apply_apply]
  have hcol (b : B _⦋0⦌) :
      IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm ((q ≫ jointConePre X).app (op ⦋0⦌) b)) ∧
        IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm ((r ≫ jointConePre X).app (op ⦋0⦌) b)) := by
    let W := spaces.vertexEquiv (k.app (op ⦋0⦌) b).down
    have hw : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) :=
      (congrArg ULift.up (spaces.vertexEquiv.symm_apply_apply _)).symm
    have eqQ := (jointConePre_vertex X q b).trans (congrArg (jointConeMap X ≫ ·) (hqv b W hw))
    have eqR := (jointConePre_vertex X r b).trans (congrArg (jointConeMap X ≫ ·) (hrv b W hw))
    exact ⟨eqQ.symm ▸ jointLiftedEvaluationCone_isColimit X W,
      eqR.symm ▸ (isColimitDiagram_restrict_iff (jointLiftedInclusion_cofinal X) _).1
        (boundedSourceCone_isColimit W)⟩
  let t' := t.map ((ihom B).map (jointConePre X))
  have ht' : IsIso (homMk t') := by
    rw [show homMk t' = (mapHomotopyCategory ((ihom B).map (jointConePre X))).map (homMk t) from
      (mapHomotopyCategory_map_homMk _ _).symm]
    exact (mapHomotopyCategory _).map_isIso _
  refine ⟨r ≫ jointConePre X, ?_, ?_, hcol, t'.ofEq
    (functionSpaceVertexEquiv_post _ _) (functionSpaceVertexEquiv_post _ _), ?_, ?_⟩
  · rw [Category.assoc, jointConePre_projection, ← Category.assoc, hr]
  · intro b W hw
    exact ⟨(jointConePre_vertex X q b).trans (congrArg (jointConeMap X ≫ ·) (hqv b W hw)),
      (jointConePre_vertex X r b).trans (congrArg (jointConeMap X ≫ ·) (hrv b W hw))⟩
  · exact isIso_homMk_of_edge_eq t' _ rfl ht'
  · change ((ihom B).map (coneProjection (liftedJointIndex X))).app (op ⦋1⦌)
      (((ihom B).map (jointConePre X)).app (op ⦋1⦌) t.edge) =
      ((ihom B).map (jointBasePre X)).app (op ⦋1⦌)
        (natTransEdge (homotopyPrecomp k (coefficientClassifierComparison (topology X) hX I hIcof hIw dI))).edge
    have hp := congrArg (fun f ↦ ((ihom B).map f).app (op ⦋1⦌) t.edge)
      (jointConePre_projection X)
    simp only [Functor.map_comp, NatTrans.comp_app, types_comp_apply, hb] at hp
    exact hp

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
