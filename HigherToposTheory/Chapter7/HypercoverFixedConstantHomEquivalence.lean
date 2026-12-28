module

public import HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomInvertibility
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.HypercoverIndex
import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import HigherToposTheory.Chapter7.SplitHypercoverProjectiveCofibrancy
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.StrictDiagramMappingSpaces
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# Equivalence at the original constant coefficient

The projective cofibrancy of the original split stages identifies the actual
completed Hom map at the strict constant test.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverExInfinity LocalModelStructure HypercompletePresentation HypercoverInitiality
  SliceClassification HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex StrictHypercoverMapping DerivedHypercoverColimit

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "N" => simplicialNerveFunctor

section CompletedPostcomp

variable {C : Type u} [SmallCategory C]

/-- In the completed presheaf enrichment, postcomposition by the stage-zero point
of a strict map is Ex∞ of postcomposition by the literal map. -/
private theorem completedStrictPostcomp (A : Cᵒᵖ ⥤ SSet.{u}) {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    eHomWhiskerLeft SSet.{u} (C := Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) A f =
      exInfinity.map (simplicialPresheafMappingPostcomp A f) := by
  rw [← HypercoverIndex.whiskerLeft_eq_postcomp]
  simp only [eHomWhiskerLeft, TransportEnrichment.eComp_eq]
  change (ρ_ (exInfinity.obj (A ⟶[SSet.{u}] P))).inv ≫
      exInfinity.obj (A ⟶[SSet.{u}] P) ◁ points _ (eHomEquiv SSet.{u} f) ≫
      Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (eComp SSet.{u} A P Q) =
    exInfinity.map ((ρ_ (A ⟶[SSet.{u}] P)).inv ≫
      (A ⟶[SSet.{u}] P) ◁ eHomEquiv SSet.{u} f ≫ eComp SSet.{u} A P Q)
  have hp := exInfinityUnit.naturality (eHomEquiv SSet.{u} f)
  rw [Functor.id_map, unitAtTerminal] at hp
  rw [points_apply, hp,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, Functor.map_comp, Functor.map_comp]

end CompletedPostcomp

variable {C : Type u} [SmallCategory C]
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

include hIw in
private theorem injectiveReplacement_diagramWeakEquivalence (A : Cᵒᵖ ⥤ SSet.{u}) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} ((letI := I; fibrantReplacementUnit dI).app A) := by
  let := I
  rw [← hIw, ← weakEquivalence_iff]
  exact fibrantReplacementUnit_weakEquivalence dI A

include hIcof hIw dI in
private theorem geometric_oppositeChart_of_injectiveCoefficient (P A : Cᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor I P) :
    simplicialGeometricWeakEquivalences (RM (oppositeChart C)
      (oppositePresheafVertex P) (oppositePresheafVertex A)) := by
  let B := (letI := I; fibrantReplacement dI).obj A
  let g : A ⟶ B := (letI := I; fibrantReplacementUnit dI).app A
  have hg : diagramWeakEquivalences Cᵒᵖ SSet.{u} g :=
    injectiveReplacement_diagramWeakEquivalence I hIw dI A
  let D := raisedOppositePresheaves C
  let hD (a b : D) := raisedCompletedPresheaves_kan C b.unop a.unop
  let : (oppositeChartSource C).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  let x := oppositePresheafVertex P
  let y := oppositePresheafVertex B
  let z := oppositePresheafVertex A
  have hx : coherentNerveVertexEquiv D x = op P := Equiv.apply_symm_apply _ _
  have hy : coherentNerveVertexEquiv D y = op B := Equiv.apply_symm_apply _ _
  have hz : coherentNerveVertexEquiv D z = op A := Equiv.apply_symm_apply _ _
  let p := raisedStageZeroPoint g ≫ homMap (𝟙 D) hy.symm hz.symm
  let e := coherentNerveSimplicialEdgeOfPoint p
  have heq : SSet.yonedaEquiv.symm e.edge = (completedPresheafEdge C g).op.val := by
    rw [completedPresheafEdge_op_eq]
    have transport (b c : D) (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        SSet.yonedaEquiv.symm (coherentNerveSimplicialEdgeOfPoint
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)).edge = (coherentNerveEdgeOfPoint (C := D) q).val := by
      subst b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact Equiv.symm_apply_apply _ _
    exact transport (op B) (op A) hy hz (raisedStageZeroPoint g)
  have hev : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ oppositeChart C) := by
    rw [heq, completedPresheafEdge_op_chart]
    exact isEquivalenceEdge_op_iff.2 (completedPresheafEdge_chart_isEquivalence g hg)
  have he : IsIso (homMk (e.map (oppositeChart C))) := by
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm e.edge ≫ oppositeChart C))) _ ?_ hev
    simp only [Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hgPre : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp P g) := by
    let := I
    let T := diagramSimplicialTensorCotensor Cᵒᵖ
    have hT : T.IsModelCompatible := isModelCompatible_injective I hIcof hIw
    have : IsFibrant P := hP.2
    let := isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof A
    let := isCofibrant_of_injectiveCofibrations Cᵒᵖ hIcof B
    have : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map g) :=
      Localization.inverts _ _ g (hIw.symm ▸ hg)
    rw [← whiskerRight_eq_precomp]
    exact (isIso_derivedMappingInto_map_iff T hT P g).1 inferInstance
  have hStrict : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv D x) (coherentNerveEdgePoint e)) := by
    rw [coherentNerveEdgePoint_ofPoint]
    have transport (a b c : D) (ha : coherentNerveVertexEquiv D x = a)
        (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose a q) →
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose (coherentNerveVertexEquiv D x)
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)) := by
      subst a b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact id
    apply transport (op P) (op B) (op A) hx hy hz (raisedStageZeroPoint g)
    rw [raisedCompleted_presheafPrecomp, simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
    exact completedWeakEquivalence _ hgPre
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D y).KanComplex := hD _ _
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D z).KanComplex := hD _ _
  exact geometric_rightMappingSpaceMap_of_postcompose (oppositeChart C) x e
    (isIso_coherentNerveRightMappingToHom x y) (isIso_coherentNerveRightMappingToHom x z)
    (geometric_oppositeChart_of_bifibrantPair I hIcof hIw P B hP
      (replacementBifibrant I hIcof dI A)) he hStrict

private abbrev positivePresheafVertex (P : Cᵒᵖ ⥤ SSet.{u}) :
    (N.obj (raisedCompletedPresheaves C)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).symm P

private theorem reversePresheafVertex (P : Cᵒᵖ ⥤ SSet.{u}) :
    (reversedNerveIso (raisedCompletedPresheaves C)).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (positivePresheafVertex P)) = oppositePresheafVertex P := by
  apply (coherentNerveVertexEquiv (raisedOppositePresheaves C)).injective
  rw [Equiv.apply_symm_apply]
  rw [coherentNerveVertexEquiv_eval]
  change op ((positivePresheafVertex P).obj ⟨⟨0⟩⟩) = op P
  rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]

private theorem geometric_oppositeChart_iff_positive (P A : Cᵒᵖ ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences (RM (oppositeChart C)
      (oppositePresheafVertex P) (oppositePresheafVertex A)) ↔
    simplicialGeometricWeakEquivalences (RM (raisedCompletedPresheafHomChart C)
      (positivePresheafVertex A) (positivePresheafVertex P)) := by
  let D := raisedCompletedPresheaves C
  let : (N.obj D).Quasicategory := nerve_quasicategory_of_locallyKan D (raisedCompletedPresheaves_kan C)
  let : (oppositeChartSource C).Quasicategory := nerve_quasicategory_of_locallyKan _
    (fun a b ↦ raisedCompletedPresheaves_kan C b.unop a.unop)
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  let F := raisedCompletedPresheafHomChart C
  let e := reversedNerveIso D
  have h : SSet.opFunctor.map F ≫ (Iso.refl _).hom = e.hom ≫ oppositeChart C := by
    change SSet.opFunctor.map F ≫ 𝟙 _ = e.hom ≫ e.inv ≫ SSet.opFunctor.map F
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  let x := positivePresheafVertex A
  let y := positivePresheafVertex P
  have hTransport := geometric_rightMappingSpaceMap_iff_iso_square _ _ e (Iso.refl _) h
    (opObjEquiv.symm y) (opObjEquiv.symm x)
  rw [reversePresheafVertex P, reversePresheafVertex A] at hTransport
  have hRev :
      simplicialGeometricWeakEquivalences
        (HigherToposTheory.rightMappingSpaceMap (SSet.opFunctor.map F) (opObjEquiv.symm y) (opObjEquiv.symm x)) ↔
      simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap F x y) :=
    ⟨geometric_rightMappingSpaceMap_of_op F _ _, rightMappingSpaceMap_op_geometric F _ _⟩
  exact (geometric_bookRightMappingSpaceMap_iff_shared _ _ _).symm.trans
    (hTransport.symm.trans (hRev.trans (geometric_bookRightMappingSpaceMap_iff_shared _ _ _)))

private theorem geometric_rightMappingSpaceMap_of_iso_postcompose {D : SmallSimplicialCategory.{u + 1}}
    {T : SSet.{u + 1}} [(N.obj D).Quasicategory] [T.Quasicategory]
    (F : N.obj D ⟶ T) {x y z : (N.obj D) _⦋0⦌} (e : Edge y z)
    (hy : IsIso (coherentNerveRightMappingToHom x y))
    (hz : IsIso (coherentNerveRightMappingToHom x z))
    (hEnd : simplicialGeometricWeakEquivalences (RM F x z))
    (he : IsIso (homMk (e.map F)))
    (hPost : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv D x) (coherentNerveEdgePoint e))) :
    simplicialGeometricWeakEquivalences (RM F x y) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u + 1}
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct (e.map F)).1 he
  have hNative : IsIso (Q.map (rightMappingSpacePostcompose (F.app (op ⦋0⦌) x) (e.map F))) :=
    isIso_geometric_rightMappingSpacePostcompose _ i
  have hStrict := Localization.inverts Q simplicialGeometricWeakEquivalences _ hPost
  have hIsoEnd := isIso_evaluatedEnrichedHom F x z hz hEnd
  have hIsoStart : IsIso (evaluatedEnrichedHom F x y hy) := by
    rw [← isIso_comp_right_iff _
        (Q.map (rightMappingSpacePostcompose (F.app (op ⦋0⦌) x) (e.map F))),
      evaluatedEnrichedHom_postcompose F x e hy hz]
    infer_instance
  let := hy
  have : IsIso (Q.map (RM F x y)) := by
    rw [← isIso_comp_left_iff (inv (coherentNerveRightMappingToHom x y))]
    exact hIsoStart
  exact geometric_of_isIso_localized _ this

include hIcof hIw dI in
private theorem geometric_chart_of_projectiveStage (A P : Cᵒᵖ ⥤ SSet.{u})
    (hA : StrictDiagram.IsCofDiagram A) (hP : ∀ c, (P.obj c).KanComplex) :
    simplicialGeometricWeakEquivalences (RM (oppositeChart C)
      (oppositePresheafVertex P) (oppositePresheafVertex A)) := by
  let B := (letI := I; fibrantReplacement dI).obj P
  let g : P ⟶ B := (letI := I; fibrantReplacementUnit dI).app P
  let hB := replacementBifibrant I hIcof dI P
  have hg : diagramWeakEquivalences Cᵒᵖ SSet.{u} g :=
    injectiveReplacement_diagramWeakEquivalence I hIw dI P
  let D := raisedCompletedPresheaves C
  let hD := raisedCompletedPresheaves_kan C
  let : (N.obj D).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let F := raisedCompletedPresheafHomChart C
  let x := positivePresheafVertex A
  let y := positivePresheafVertex P
  let z := positivePresheafVertex B
  have hx : coherentNerveVertexEquiv D x = A := Equiv.apply_symm_apply _ _
  have hy : coherentNerveVertexEquiv D y = P := Equiv.apply_symm_apply _ _
  have hz : coherentNerveVertexEquiv D z = B := Equiv.apply_symm_apply _ _
  let p := raisedStageZeroPoint g ≫ homMap (𝟙 D) hy.symm hz.symm
  let e := coherentNerveSimplicialEdgeOfPoint p
  have hEdge : SSet.yonedaEquiv.symm e.edge = (completedPresheafEdge C g).val := by
    have transport (b c : D) (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        SSet.yonedaEquiv.symm (coherentNerveSimplicialEdgeOfPoint
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)).edge = (coherentNerveEdgeOfPoint (C := D) q).val := by
      subst b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact Equiv.symm_apply_apply _ _
    rw [transport P B hy hz (raisedStageZeroPoint g), coherentNerveEdgeOfPoint_eq, completedPresheafEdge]
  have he : IsIso (homMk (e.map F)) := by
    let U := (completedPresheafEdge C g).val ≫ F
    refine isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv U)) _ ?_
      (completedPresheafEdge_chart_isEquivalence g hg)
    change SSet.yonedaEquiv ((completedPresheafEdge C g).val ≫ F) = (e.map F).edge
    rw [← hEdge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hw : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp A g) := by
    have hWeak := StrictDiagram.weakEquivalence_eHomWhiskerLeft hA g hP
      (pointwise_kanComplex_of_bifibrantFor I hIcof hIw hB) hg
    let a := WeakExponentialLimit.Dugger.projectivePresheafTensorHomAdj Cᵒᵖ A
    let b := diagramTensorHomAdj Cᵒᵖ A
    let e := Adjunction.rightAdjointUniq a b
    have h := e.hom.naturality g
    change _ ≫ e.hom.app B = e.hom.app P ≫ eHomWhiskerLeft SSet.{u} A g at h
    rw [HypercoverIndex.whiskerLeft_eq_postcomp] at h
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk (e.app P) (e.app B) h.symm)).1 hWeak
  have hStrict : simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv D x) (coherentNerveEdgePoint e)) := by
    rw [coherentNerveEdgePoint_ofPoint]
    have transport (a b c : D) (ha : coherentNerveVertexEquiv D x = a)
        (hb : coherentNerveVertexEquiv D y = b) (hc : coherentNerveVertexEquiv D z = c)
        (q : 𝟙_ SSet.{u + 1} ⟶ (b ⟶[SSet.{u + 1}] c)) :
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose a q) →
        simplicialGeometricWeakEquivalences (enrichedHomPostcompose (coherentNerveVertexEquiv D x)
          (q ≫ homMap (𝟙 D) hb.symm hc.symm)) := by
      subst a b c
      simp only [homMap, eqToHom_refl, Category.comp_id]
      exact id
    apply transport A P B hx hy hz (raisedStageZeroPoint g)
    have hPoint : eHomEquiv SSet.{u} (C := CompletedPresheaves C) g =
        eHomEquiv SSet.{u} g ≫ exInfinityUnit.app _ := points_apply _ _
    change simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (C := simplicialEnrichmentULift.{u, u + 1} (CompletedPresheaves C))
        A (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (eHomEquiv SSet.{u} g ≫ exInfinityUnit.app _)))
    rw [← hPoint, enrichedHomPostcompose_ulift (A := CompletedPresheaves C)]
    change simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{u + 1, u}).map
        (eHomWhiskerLeft SSet.{u} (C := CompletedPresheaves C) A g))
    rw [simplicialGeometricWeakEquivalences_uliftFunctor_map_iff, completedStrictPostcomp]
    exact completedWeakEquivalence _ hw
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D y).KanComplex := hD _ _
  let : (coherentNerveVertexEquiv D x ⟶[SSet.{u + 1}] coherentNerveVertexEquiv D z).KanComplex := hD _ _
  apply (geometric_oppositeChart_iff_positive P A).2
  exact geometric_rightMappingSpaceMap_of_iso_postcompose F e
    (isIso_coherentNerveRightMappingToHom x y) (isIso_coherentNerveRightMappingToHom x z)
    ((geometric_oppositeChart_iff_positive B A).1
      (geometric_oppositeChart_of_injectiveCoefficient I hIcof hIw dI B A hB)) he hStrict

variable (J : GrothendieckTopology C) (X : C)

private theorem boundedRaisedHomProjection_at (v : (BoundedMappingIndex J X) _⦋0⦌) :
    (boundedRaisedHomProjection C J X).app (op ⦋0⦌) v =
      oppositePresheafVertex (originalStage J X (opObjEquiv v)).obj.left := by
  let w := (smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) (opObjEquiv v)
  let p := enrichedFunctorTransport exInfinity (forgetAugmentation (A := ObjectClass.split J X))
  let e := raisedPresheafNerveIso C
  let z := e.inv.app (op ⦋0⦌) ((SimplicialNerve.map p).app (op ⦋0⦌) w)
  have hz : z = positivePresheafVertex (originalStage J X (opObjEquiv v)).obj.left := by
    apply (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
    rw [Equiv.apply_symm_apply, ← simplicialNerveEnrichmentULiftIso_vertex]
    change simplicialNerveVertexEquiv (CompletedPresheaves C) (e.hom.app (op ⦋0⦌) z) = _
    rw [show e.hom.app (op ⦋0⦌) z = (SimplicialNerve.map p).app (op ⦋0⦌) w from
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _]
    rfl
  rw [← reversePresheafVertex, ← hz]
  rfl

include hIcof hIw dI in
public theorem fixedCompletedHomMap_isIso_constant (K : KanCat.{u}) :
    IsIso (natTransHom (fixedCompletedHomMap C J X (constantCoefficient K.obj))) := by
  apply fixedCompletedHomMap_isIso_of_chartHom J X
  let P := constantCoefficient (C := C) K.obj
  let D := raisedOppositePresheaves C
  let : (oppositeChartSource C).Quasicategory := nerve_quasicategory_of_locallyKan D
    (fun a b ↦ raisedCompletedPresheaves_kan C b.unop a.unop)
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  intro k
  let w := (UL.map (fixedCompletedHomPair J X P)).app (op ⦋0⦌) k
  change simplicialGeometricWeakEquivalences ((realizationSingularFunctor (oppositeChart C)).map
    (nervePairObject (oppositeChartSource C) w).1.unop (nervePairObject (oppositeChartSource C) w).2)
  rw [nervePairObject_fst, nervePairObject_snd]
  have hFirst : opObjEquiv w.down.1 = oppositePresheafVertex P := by
    apply (coherentNerveVertexEquiv D).injective
    rw [oppositePresheafVertex, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    change op ((completedCoefficientVertex C P).obj ⟨⟨0⟩⟩) = op P
    rw [← coherentNerveVertexEquiv_eval, completedCoefficientVertex, Equiv.apply_symm_apply]
  have hSecond : w.down.2 = (boundedRaisedHomProjection C J X).app (op ⦋0⦌) k.down := rfl
  rw [hFirst, hSecond, boundedRaisedHomProjection_at]
  apply geometric_realizationSingularFunctor_at_pair
  let stage := originalStage J X (opObjEquiv k.down)
  obtain ⟨_, split, hs⟩ := stage.property
  have hStage := HypercoverFiniteRefinement.isProjectivelyCofibrant_of_splitting split hs
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  have hCof := (isProjectivelyCofibrant_iff_isCofibrant
    (projectiveKanQuillenModelCategory_cofibrations (J := Cᵒᵖ)) stage.obj.left).1 hStage
  exact geometric_chart_of_projectiveStage I hIcof hIw dI stage.obj.left P
    ((StrictDiagram.isCofDiagram_iff _).2 hCof) (fun _ ↦ K.property)

end
end HigherToposTheory.HoyoisTestSpaceNaturality
