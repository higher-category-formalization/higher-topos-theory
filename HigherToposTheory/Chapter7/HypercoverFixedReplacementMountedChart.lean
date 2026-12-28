module

public import HigherToposTheory.Chapter7.HypercoverJointFixedCospanReadback
import all HigherToposTheory.Chapter7.HypercoverJointFixedCospanReadback
public import HigherToposTheory.Chapter7.HypercoverFixedConstantHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafChartUnit
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter7.HypercoverFixedStrictSource
import all HigherToposTheory.Chapter7.HypercoverFixedTargetComparison
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# The mounted chart of the displayed fixed factor

The stage-zero unit at both ends is the unit of one homotopy on the injective
bifibrant nerve. Its naturality gives the mounted square for the actual factor.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping
  HoyoisLocalizedComparison HypercoverExInfinity SliceClassification HypercompletePresentation

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

section StageZero

variable {C : Type u} [SmallCategory C] (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))

/-- The stage-zero arrow used in the product comparison is the literal edge obtained by
including the mounted strict bifibrant arrow in the completed nerve. -/
private theorem completedPresheafEdge_eq_bifibrant {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (hP : BifibrantFor I P) (hQ : BifibrantFor I Q) (f : P ⟶ Q) :
    (completedPresheafEdge C f).val ≫ (raisedPresheafNerveIso C).hom =
      strictBifibrantArrow I hP hQ f ≫ completedBifibrantPresheaf I := by
  let D := Completed.{u} (Cᵒᵖ ⥤ SSet.{u})
  let E := ForgetEnrichment SSet.{u} D
  let k : (⟨0⟩ : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ := homOfLE (by decide)
  let c := ComposableArrows.mk₁ k
  let F := arrPresheafFunctor f ⋙ toCompletedPresheaves C
  let G := (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} D).functor
  have hc : c ⋙ (F ⋙ G) = ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  let bMap := ForgetEnrichment.homOf SSet.{u} (C := BifibrantSubcategory I)
    (X := ⟨P, hP⟩) (Y := ⟨Q, hQ⟩) (eHomEquiv SSet.{u} f)
  have hs : SSet.yonedaEquiv (strictBifibrantArrow I hP hQ f) =
      ordinaryChainSimplex (ComposableArrows.mk₁ bMap) := by
    change ordinaryChainSimplex _ = ordinaryChainSimplex _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hlow : SSet.yonedaEquiv (strictBifibrantArrow I hP hQ f ≫ completedBifibrantPresheaf I) =
      ordinaryChainSimplex (c ⋙ F) := by
    rw [SSet.yonedaEquiv_comp, hs]
    let i : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (BifibrantSubcategory I)) E :=
      (forgetBifibrantPresheaf I).comp SSet.{u} HypercoverExInfinity.unit
    change (ordinaryChainSimplex (ComposableArrows.mk₁ bMap)).comp SSet.{u} i = _
    rw [ordinaryChainSimplex_comp]
    have h : (ComposableArrows.mk₁ bMap ⋙ underlyingFunctor i : ComposableArrows E 1) = c ⋙ F := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      change (underlyingFunctor i).map bMap = eqToHom rfl ≫ F.map k ≫ eqToHom rfl
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      apply (eHomEquiv SSet.{u} (C := E)).injective
      rw [eHomEquiv_underlyingFunctor_map]
      change ForgetEnrichment.homTo SSet.{u} bMap ≫ i.map _ _ = _
      simp only [bMap, F, i, toCompletedPresheaves, CategoryTheory.Functor.comp_map,
        ForgetEnrichment.equivInverse, EnrichedFunctor.comp_map, EnrichedFunctor.forget,
        ForgetEnrichment.homTo_homOf, forgetBifibrantPresheaf, Category.id_comp]
      rfl
    exact congrArg (fun (t : ComposableArrows E 1) ↦ ordinaryChainSimplex t) h
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, completedPresheafEdge_yoneda]
  refine Eq.trans ?_ hlow.symm
  change nerveSimplexEquiv E (op ⦋1⦌)
    (ordinaryChainSimplex (ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f))) = _
  apply (enrichedFunctorTransportEquiv liftHom.{u} fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport liftHom.{u} (nerveSimplexEquiv E (op ⦋1⦌)
      (ordinaryChainSimplex (ComposableArrows.mk₁ ((toRaisedCompletedPresheaves C).map f)))) =
    enrichedFunctorTransport liftHom.{u} (ordinaryChainSimplex (c ⋙ F))
  rw [← hc, nerveSimplexEquiv_transport]
  exact (OriginalOrdinaryStrictModelComparison.transport_chain F c).symm

variable
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

private theorem chartedCoefficientVertex_eq_injective (P : Cᵒᵖ ⥤ SSet.{u})
    (hP : BifibrantFor I P) :
    chartedCoefficientVertex C P =
      (injectiveCompletedChart C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I P hP) := by
  rw [← completedBifibrantPresheaf_chart I hIcof hIw]
  let w := completedCoefficientVertex C P
  let e := raisedPresheafNerveIso C
  have h : e.hom.app (op ⦋0⦌) w =
      (completedBifibrantPresheaf I).app (op ⦋0⦌) (strictBifibrantVertex I P hP) := by
    apply (simplicialNerveVertexEquiv _).injective
    rw [simplicialNerveEnrichmentULiftIso_vertex]
    change (coherentNerveVertexEquiv (raisedCompletedPresheaves C))
      ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).symm P) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change (completedPresheafHomChart C).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) w) =
    (completedPresheafHomChart C).app (op ⦋0⦌)
      ((completedBifibrantPresheaf I).app (op ⦋0⦌) (strictBifibrantVertex I P hP))
  rw [h]

end StageZero

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)

local notation "G" => mapHomotopyCategory (boundedNativeCoefficientFunctor J X)
local notation "U" => fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f
local notation "R" => injectiveFixedTest I dI K
local notation "T" => localCoefficient M dM K.obj
local notation "sourceChart" => CategoryTheory.Functor.obj G (HomotopyCategory.mk (chartedCoefficientVertex C R))
local notation "targetChart" => functorHomotopyObj (fixedChartNativeDiagram C J X T)
local notation "P" =>
  functorHomotopyObj (boundedInclusionOp J X ≫ strictDiagram (J := J) (X := X) K)
local notation "Q" =>
  functorHomotopyObj (boundedInclusionOp J X ≫ localDiagram (J := J) (X := X) M dM K)
local notation "bridge" => fixedReplacementSourceChartBridge J X I dI K rfl
local notation "compare" => natTransHom (fixedCompletedHomMap C J X T)

private abbrev bifibrantFactor :=
  strictBifibrantArrow I (injectiveTestBifibrant I hIcof dI K)
    (strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K) f

local notation "b" => bifibrantFactor J M I hMcof hMw hIcof hIw dM dI K f
local notation "θ" => injectivePresheafComparison C I hIcof hIw
local notation "ψ" => injectiveCompletedChart C I hIcof hIw
local notation "H" => injectiveCompletedChartUnit C I hIcof hIw
local notation "V" => Subtype.val (completedPresheafEdge C f) ≫ raisedCompletedPresheafHomChart C

private theorem fixedReplacement_completedFactor :
    V = b ≫ ψ := by
  rw [raisedCompletedPresheafHomChart, ← Category.assoc, completedPresheafEdge_eq_bifibrant,
    Category.assoc, completedBifibrantPresheaf_chart]

private theorem fixedReplacement_sourceChartVertex :
    (ψ).app (op ⦋0⦌) (edgeSource b) = chartedCoefficientVertex C R := by
  rw [strictBifibrantArrow_source]
  exact (chartedCoefficientVertex_eq_injective I hIcof hIw _ _).symm

private theorem fixedReplacement_targetChartVertex :
    (ψ).app (op ⦋0⦌) (edgeTarget b) = chartedCoefficientVertex C T := by
  rw [strictBifibrantArrow_target]
  exact (chartedCoefficientVertex_eq_injective I hIcof hIw _ _).symm

local notation "W" => boundedNativeCoefficientFunctor J X
local notation "chartFactor" => fixedReplacementChartFactor J X M I dM dI K f
local notation "mounted" => CategoryTheory.Functor.map G (homMk (vertexEdge U))

private abbrev sourceChartEq :
    (G).obj (HomotopyCategory.mk ((ψ).app (op ⦋0⦌) (edgeSource b))) = sourceChart :=
  congrArg (fun z ↦ (G).obj (HomotopyCategory.mk z))
    (fixedReplacement_sourceChartVertex J M I hMcof hMw hIcof hIw dM dI K f)

private abbrev targetChartEq :
    (G).obj (HomotopyCategory.mk ((ψ).app (op ⦋0⦌) (edgeTarget b))) = targetChart :=
  (congrArg (fun z ↦ (G).obj (HomotopyCategory.mk z))
    (fixedReplacement_targetChartVertex J M I hMcof hMw hIcof hIw dM dI K f)).trans
      (fixedChartNativeDiagramObj J X M dM K).symm

/-- The same stage-zero unit, applied at the displayed source. -/
def jointFixedSourceChartUnit :
    (G).obj (HomotopyCategory.mk (edgeSource U)) ≅ sourceChart := by
  let := injectiveCompletedChartUnit_isIso C I hIcof hIw (edgeSource b)
  exact (G).mapIso (asIso (homMk (homEdge H (edgeSource b)))) ≪≫
    eqToIso (sourceChartEq J X M I hMcof hMw hIcof hIw dM dI K f)

/-- The same stage-zero unit, applied at the displayed target. -/
def jointFixedTargetChartUnit :
    (G).obj (HomotopyCategory.mk (edgeTarget U)) ≅ targetChart := by
  let := injectiveCompletedChartUnit_isIso C I hIcof hIw (edgeTarget b)
  exact (G).mapIso (asIso (homMk (homEdge H (edgeTarget b)))) ≪≫
    eqToIso (targetChartEq J X M I hMcof hMw hIcof hIw dM dI K f)

private theorem mapChartEdge_transport {Y Z : SSet.{u + 1}}
    (F : Y ⟶ Z) {E E' : (Δ[1] : SSet.{u + 1}) ⟶ Y} (h : E = E')
    {p q : Z.HomotopyCategory}
    (hp : p = (mapHomotopyCategory F).obj (HomotopyCategory.mk (edgeSource E')))
    (hq : (mapHomotopyCategory F).obj (HomotopyCategory.mk (edgeTarget E')) = q) :
    eqToHom (hp.trans (congrArg (fun e ↦
      (mapHomotopyCategory F).obj (HomotopyCategory.mk (edgeSource e))) h.symm)) ≫
      (mapHomotopyCategory F).map (homMk (vertexEdge E)) ≫
        eqToHom ((congrArg (fun e ↦
          (mapHomotopyCategory F).obj (HomotopyCategory.mk (edgeTarget e))) h).trans hq) =
    eqToHom hp ≫ (mapHomotopyCategory F).map (homMk (vertexEdge E')) ≫ eqToHom hq := by
  subst E'
  rfl

private theorem mountedChart_paste {D : Type*} [Category* D] {A B S E S' E' : D}
    (e : A ⟶ B) (t : B ⟶ E) (s : A ⟶ S) (g : S ⟶ E)
    (hs : S = S') (ht : E = E') (h : e ≫ t = s ≫ g) :
    e ≫ (t ≫ eqToHom ht) =
      (s ≫ eqToHom hs) ≫ (eqToHom hs.symm ≫ g ≫ eqToHom ht) := by
  subst S'
  subst E'
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

private theorem chartFactor_eq_mounted :
    chartFactor =
      eqToHom (sourceChartEq J X M I hMcof hMw hIcof hIw dM dI K f).symm ≫
        (G).map (homMk ((vertexEdge b).map ψ)) ≫
        eqToHom (targetChartEq J X M I hMcof hMw hIcof hIw dM dI K f) := by
  have hv := fixedReplacement_completedFactor J M I hMcof hMw hIcof hIw dM dI K f
  have he : vertexEdge (b ≫ ψ) = (vertexEdge b).map ψ :=
    Edge.ext (SSet.yonedaEquiv_comp _ _)
  rw [← he]
  unfold fixedReplacementChartFactor
  exact mapChartEdge_transport W hv
    (sourceChartEq J X M I hMcof hMw hIcof hIw dM dI K f).symm
    (targetChartEq J X M I hMcof hMw hIcof hIw dM dI K f)

/-- The actual naturality square on the literal mounted arrow, in the fixed coefficient chart. -/
theorem jointFixedMountedChart_comm :
    mounted ≫ (jointFixedTargetChartUnit J X M I hMcof hMw hIcof hIw dM dI K f).hom =
      (jointFixedSourceChartUnit J X M I hMcof hMw hIcof hIw dM dI K f).hom ≫ chartFactor := by
  have he : vertexEdge (b ≫ θ) = (vertexEdge b).map θ :=
    Edge.ext (SSet.yonedaEquiv_comp _ _)
  change (G).map (homMk (vertexEdge (b ≫ θ))) ≫
      ((G).map (homMk (homEdge H (edgeTarget b))) ≫
        eqToHom (targetChartEq J X M I hMcof hMw hIcof hIw dM dI K f)) =
    ((G).map (homMk (homEdge H (edgeSource b))) ≫
      eqToHom (sourceChartEq J X M I hMcof hMw hIcof hIw dM dI K f)) ≫ chartFactor
  rw [chartFactor_eq_mounted]
  apply mountedChart_paste
  rw [he, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    homEdge_naturality H (vertexEdge b)]

private theorem vertexEdge_iso_of_equivalence {Y : SSet.{u + 1}} [Y.Quasicategory]
    (e : (Δ[1] : SSet.{u + 1}) ⟶ Y) (he : IsEquivalenceEdge e) :
    IsIso (homMk (vertexEdge e)) :=
  isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv e)) (vertexEdge e) rfl he

include hIw in
private theorem fixedInjectiveChartUnit_isIso :
    IsIso (homMk (vertexEdge (fixedInjectiveUnitInChart I dI K))) := by
  apply vertexEdge_iso_of_equivalence
  have hUnit : diagramWeakEquivalences Cᵒᵖ SSet.{u} (fixedInjectiveUnit I dI K) := by
    let := I
    rw [← hIw, ← weakEquivalence_iff]
    exact fibrantReplacementUnit_weakEquivalence dI _
  exact completedPresheafEdge_chart_isEquivalence (fixedInjectiveUnit I dI K) hUnit

include hIcof hIw in
/-- The completed Hom map and the literal injective unit are invertible at the source. -/
theorem jointFixedSourceChartBridge_isIso : IsIso bridge := by
  let := fixedInjectiveChartUnit_isIso I hIw dI K
  let := fixedCompletedHomMap_isIso_constant I hIcof hIw dI J X K
  unfold fixedReplacementSourceChartBridge
  dsimp only
  infer_instance

/-- Assemble the fixed endpoints using the canonical units at the two ends of the factor. -/
def jointFixedReplacementChartOfCoefficientSquare
    (sourceChange : P ≅ P) (targetChange : Q ≅ Q)
    (hChart : natTransHom (originalCoefficientAt J X M dM K) ≫ targetChange.hom ≫ compare =
      sourceChange.hom ≫ bridge ≫ chartFactor) :
    JointFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K f where
  sourceUnit := jointFixedSourceChartUnit J X M I hMcof hMw hIcof hIw dM dI K f
  targetUnit := jointFixedTargetChartUnit J X M I hMcof hMw hIcof hIw dM dI K f
  sourceChange := sourceChange
  targetChange := targetChange
  sourceBridgeIsIso := jointFixedSourceChartBridge_isIso J X I hIcof hIw dI K
  mount_comm := jointFixedMountedChart_comm J X M I hMcof hMw hIcof hIw dM dI K f
  chart_comm := hChart

end
end HigherToposTheory.HoyoisTestSpaceNaturality
