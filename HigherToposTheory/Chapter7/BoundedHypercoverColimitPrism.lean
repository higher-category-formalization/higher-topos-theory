module

public import HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all HigherToposTheory.Chapter7.HypercoverRightCoconeChart
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Readback of the completed colimit prism

At every bounded vertex the actual completed cylinder and the strict
Kan cocone agree on the entire site prism. The two endpoint inclusions
and the image of the mixed bridge coincide as enriched maps, so the
comparison preserves the original Ex∞ colimit leg in each degree.
-/

section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex HypercoverInitiality SliceClassification

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev liftedOppositeSite (C : Type u) [SmallCategory C] :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)

public def sitePrism (x : boundedNerve J X _⦋0⦌) :
    siteOp (C := C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  let K := liftedOppositeSite C
  let v := (smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x
  (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv ▷ (Δ[1] : SSet.{u + 1}) ≫
    K ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (α_ K _ (Δ[1] : SSet.{u + 1})).inv ≫ completedColimitEvaluationCylinder

/-- The remaining comparison as a map on the whole site prism. The left side
is the completed enriched evaluation, and the right side is restriction of
the literal ordinary right-cone nerve. -/
public def BoundedStrictCoconePrismReadback : Prop :=
  ∀ x : boundedNerve J X _⦋0⦌,
    sitePrism J X x = coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x

private theorem boundedCompletedColimitHomotopy_uncurry (x : boundedNerve J X _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm (homEdge (boundedCompletedColimitHomotopy J X) x).edge) =
      sitePrism J X x := by
  rw [homEdge_yoneda]
  change uncurry
    (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (smallInclusion (ObjectClass.split J X)) ▷ (Δ[1] : SSet.{u + 1}) ≫
        (curry ((α_ _ _ _).inv ≫
          completedColimitEvaluationCylinder (J := J) (X := X)) ≫
          (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv)).app spaces.{u})) = _
  simp only [← Category.assoc]
  rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, uncurry_pre_app,
    uncurry_natural_left, uncurry_curry]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
open HypercoverInitiality LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] diagramSimplicialEnrichment prodEnrichment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev discreteSite (C : Type u) [SmallCategory C] := discreteSimplicialCategory (Cat.of Cᵒᵖ)

private def fixedConeParameter (a : Index (ObjectClass.split J X)) :
    EnrichedFunctor SSet.{u} (discreteSite C) (Completed.{u} (ConeInput J X)) :=
  pairCompleted
    (EnrichedOver.constant SSet.{u} (discreteSite C) (complete a))
    (HypercoverExInfinity.unit :
      EnrichedFunctor SSet.{u} (discreteSite C) (Completed.{u} (presheafIndex C)))

private theorem pairConeInput_fixed (a : Index (ObjectClass.split J X)) :
    lift (𝟙 (siteNerve C)) (SSet.const ((simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a))) ≫
      pairConeInput =
    (SSet.uliftFunctor.{u + 1, u}).map (nerveToDiscreteSimplicialNerve Cᵒᵖ) ≫
      liftedSimplicialNerveMap (D := ForgetEnrichment SSet.{u} (Completed.{u} (ConeInput J X)))
        (fixedConeParameter a) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro τ
  let β := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n τ.down
  let v := (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a)
  with_unfolding_all
    change pairCompleted ((SimplicialNerve (KanIndex (ObjectClass.split J X))).map (strictCmpToZero n) v)
        (β.comp _ HypercoverExInfinity.unit) = β.comp _ (fixedConeParameter a)
  have ha : (SimplicialNerve (KanIndex (ObjectClass.split J X))).map (strictCmpToZero n) v =
      EnrichedOver.constant SSet.{u} _ (complete a) := by
    change (SimplicialThickening.functor _).comp SSet.{u}
      (EnrichedOver.constant SSet.{u} _ (complete a)) = _
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp only [EnrichedFunctor.comp, EnrichedOver.constant, eqToHom_refl, Category.comp_id,
      CartesianMonoidalCategory.comp_toUnit_assoc]
  rw [ha]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [EnrichedFunctor.comp, fixedConeParameter, pairCompleted, mergeMaps,
    EnrichedOver.constant, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, prod.comp_lift, CartesianMonoidalCategory.comp_toUnit_assoc]

/-- The actual completed evaluation prism at a fixed original hypercover
parameter is the prism of the enriched functor on the discrete site. -/
theorem sitePrism_fixed (x : boundedNerve J X _⦋0⦌) :
    sitePrism J X x =
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveToDiscreteSimplicialNerve Cᵒᵖ) ≫
          liftedSimplicialNerveMap (D := ForgetEnrichment SSet.{u} (Completed.{u} (ConeInput J X)))
            (fixedConeParameter (originalStage J X x))) ▷ (Δ[1] : SSet.{u + 1}) ≫
      HoyoisLocalizedComparison.coherentTransformation completedConeLegs := by
  let a := originalStage J X x
  let v := (smallInclusion (ObjectClass.split J X)).app (op ⦋0⦌) x
  let I := indexNerve (J := J) (X := X)
  let e := (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv
  have hv : (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a) = v :=
    (simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm_apply_apply _
  have h : siteNerve C ◁ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (α_ (siteNerve C) I (Δ[1] : SSet.{u + 1})).inv =
      lift (𝟙 (siteNerve C)) (SSet.const v) ▷ (Δ[1] : SSet.{u + 1}) := rfl
  change e ▷ (Δ[1] : SSet.{u + 1}) ≫ _ ≫ _ ≫ completedColimitEvaluationCylinder (J := J) (X := X) = _
  rw [← Category.assoc (siteNerve C ◁ _), h, completedColimitEvaluationCylinder,
    ← MonoidalCategory.comp_whiskerRight_assoc (lift (𝟙 (siteNerve C)) (SSet.const v)) pairConeInput,
    ← hv, pairConeInput_fixed, ← MonoidalCategory.comp_whiskerRight_assoc]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
open HypercoverInitiality LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence
open HoyoisLocalizedComparison (coherentTransformation cylinderDesc nerveIso A)

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] diagramSimplicialEnrichment prodEnrichment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "N" => simplicialNerveFunctor

private abbrev raisedSiteParameter (a : Index (ObjectClass.split J X)) : discreteRaised Cᵒᵖ ⟶ HoyoisLocalizedComparison.A ((Completed.{u} (ConeInput J X)) : Type (u+1)) :=
  raisedEnrichedFunctor (DiscreteIndex.forget (fixedConeParameter a))

private theorem raisedSiteParameter_nerve (a : Index (ObjectClass.split J X)) :
    (DiscreteIndex.indexNerveIso.{u,u+1} Cᵒᵖ).hom ≫ (N).map (raisedSiteParameter a) ≫ (nerveIso (Completed.{u} (ConeInput J X))).hom =
      (SSet.uliftFunctor.{u+1,u}).map (nerveToDiscreteSimplicialNerve Cᵒᵖ) ≫
        liftedSimplicialNerveMap (D := ForgetEnrichment SSet.{u} (Completed.{u} (ConeInput J X))) (fixedConeParameter a) := by
  let F : EnrichedFunctor SSet.{u} (discreteSite C) (ForgetEnrichment SSet.{u} (Completed.{u} (ConeInput J X))) :=
    fixedConeParameter a
  have h : ordinaryFunctorEnriched (DiscreteIndex.forget F) = F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    rw [eqToHom_refl, Category.comp_id]
    apply DiscreteIndex.point_ext
    intro f
    change DiscreteIndex.point f ≫ (DiscreteIndex.enrich (DiscreteIndex.forget F)).map x y = _
    rw [DiscreteIndex.point_enrich]
    exact Equiv.apply_symm_apply _ _
  change _ ≫ (N).map (raisedEnrichedFunctor (DiscreteIndex.forget F)) ≫ _ = _
  rw [raisedEnrichedFunctor_nerve, h]

private abbrev toRaisedSite (C : Type u) [SmallCategory C] :=
  (SSet.uliftFunctor.{u+1,u}).map (nerveOpIso C).inv ≫ (DiscreteIndex.indexNerveIso.{u,u+1} Cᵒᵖ).hom

private abbrev raisedSiteDesc (a : Index (ObjectClass.split J X)) :
    simplicialCollage (𝟙 (discreteRaised Cᵒᵖ)) ⟶ HoyoisLocalizedComparison.A.{u} KanCat.{u} :=
  identityCollageRestriction (raisedSiteParameter a) ≫ cylinderDesc completedConeLegs

private theorem coherentCollageCylinder_id (B : SmallSimplicialCategory.{u+1}) :
    coherentCollageCylinder (𝟙 B) = (coherentIdentityCollageIso B).inv := by
  have h : (SimplicialEnrichedCollage.identityCollageMap (𝟙 B) :
      simplicialCollage (𝟙 B) ⟶ simplicialCollage (𝟙 B)) = 𝟙 (simplicialCollage (𝟙 B)) := by
    refine EnrichedFunctor.ext _ (fun x ↦ by cases x <;> rfl) ?_
    rintro (x | x) (y | y) <;> exact Category.comp_id _
  rw [coherentCollageCylinder, show HigherToposTheory.collageMap (𝟙 B) = _ from h,
    (N).map_id, Category.comp_id]

private theorem sitePrism_raised (x : boundedNerve J X _⦋0⦌) :
    sitePrism J X x =
      toRaisedSite C ▷ (Δ[1] : SSet.{u+1}) ≫
        (coherentIdentityCollageIso (discreteRaised Cᵒᵖ)).inv ≫
          (N).map (raisedSiteDesc (originalStage J X x)) ≫ (nerveIso.{u} KanCat.{u}).hom := by
  rw [sitePrism_fixed, ← raisedSiteParameter_nerve, coherentTransformation,
    coherentCollageCylinder_id]
  simp only [← Category.assoc, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc (nerveIso (Completed.{u} (ConeInput J X))).hom (nerveIso (Completed.{u} (ConeInput J X))).inv,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← Category.assoc ((N).map (raisedSiteParameter (originalStage J X x)) ▷ _),
    coherentIdentityCollageIso_restrict]
  simp only [raisedSiteDesc, Category.assoc, Functor.map_comp]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification HigherToposTheory.FilteredDiagonalBaseChange
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

set_option backward.isDefEq.respectTransparency false

private theorem sitePrism_curry (x : boundedNerve J X _⦋0⦌) :
    curry (sitePrism J X x) =
      SSet.yonedaEquiv.symm (homEdge (boundedCompletedColimitHomotopy J X) x).edge := by
  rw [← boundedCompletedColimitHomotopy_uncurry J X x, curry_uncurry]
  rfl

private theorem strictConePrism_curry (x : boundedNerve J X _⦋0⦌) :
    curry (coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x) =
      SSet.yonedaEquiv.symm (colimitConeNatTransEdge (strictConeAt J X x)).edge := by
  change colimitConeNaturalTransformation _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
  exact (Equiv.symm_apply_apply _ _).symm

private theorem sitePrism_source (x : boundedNerve J X _⦋0⦌) :
    SSet.ι₀ ≫ sitePrism J X x =
      SSet.ι₀ ≫ coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x := by
  let e := homEdge (boundedCompletedColimitHomotopy J X) x
  let q := colimitConeNatTransEdge (strictConeAt J X x)
  have h : stdSimplex.δ (1 : Fin 2) ≫ curry (sitePrism J X x) =
      stdSimplex.δ (1 : Fin 2) ≫ curry (coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x) := by
    apply SSet.yonedaEquiv.injective
    erw [sitePrism_curry, strictConePrism_curry, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.src_eq.trans ((strictConeAt_base J X x).symm.trans q.src_eq.symm)
  have hu := congrArg uncurry h
  simp only [uncurry_natural_left, uncurry_curry, Category.assoc,
    whiskerLeft_δ_source] at hu
  let ins := lift (𝟙 (siteOp (C := C))) (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    siteOp (C := C) ⟶ (Δ[0] : SSet.{u+1}))
  have hIns : ins ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 (siteOp (C := C)) :=
    CartesianMonoidalCategory.lift_fst _ _
  simpa only [← Category.assoc ins, hIns, Category.id_comp]
    using congrArg (ins ≫ ·) hu

private theorem sitePrism_target (x : boundedNerve J X _⦋0⦌) :
    SSet.ι₁ ≫ sitePrism J X x =
      SSet.ι₁ ≫ coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x := by
  let e := homEdge (boundedCompletedColimitHomotopy J X) x
  let q := colimitConeNatTransEdge (strictConeAt J X x)
  have h : stdSimplex.δ (0 : Fin 2) ≫ curry (sitePrism J X x) =
      stdSimplex.δ (0 : Fin 2) ≫ curry (coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x) := by
    apply SSet.yonedaEquiv.injective
    erw [sitePrism_curry, strictConePrism_curry, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.tgt_eq.trans ((congrArg ((testPresheaf C).app (op ⦋0⦌))
      (strictConeAt_apex J X x).symm).trans q.tgt_eq.symm)
  have hu := congrArg uncurry h
  simp only [uncurry_natural_left, uncurry_curry, Category.assoc,
    whiskerLeft_δ_target] at hu
  let ins := lift (𝟙 (siteOp (C := C))) (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    siteOp (C := C) ⟶ (Δ[0] : SSet.{u+1}))
  have hIns : ins ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 (siteOp (C := C)) :=
    CartesianMonoidalCategory.lift_fst _ _
  simpa only [← Category.assoc ins, hIns, Category.id_comp]
    using congrArg (ins ≫ ·) hu

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
open HypercoverInitiality LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence
open MonoidalClosed FilteredDiagonalBaseChange
open HoyoisLocalizedComparison (cylinderDesc nerveIso liftedComponent)

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] diagramSimplicialEnrichment prodEnrichment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "N" => simplicialNerveFunctor
local notation "S" => discreteRaised Cᵒᵖ

private abbrev strictRaisedCocone (a : Index (ObjectClass.split J X)) :=
  let U := a.obj.left
  DiscreteIndex.raisedCocone.{u,u+1}
    (raiseKan.mapCocone (kanCocone (completedStrictCocone U)
      (fun i ↦ kanComplex_exInfinity (U.obj i)) (kanComplex_exInfinity (colimit U))))

private abbrev strictRaisedDesc (a : Index (ObjectClass.split J X)) :
    simplicialCollage (𝟙 S) ⟶ liftedKan.{u} :=
  rightCollageExtension (strictRaisedCocone a)

private theorem strictPrism_raised (x : boundedNerve J X _⦋0⦌) :
    coneEdgeShape (siteOp (C := C)) ≫ strictConeAt J X x =
      toRaisedSite C ▷ (Δ[1] : SSet.{u+1}) ≫
        (coherentIdentityCollageIso S).inv ≫
          (N).map (strictRaisedDesc (originalStage J X x)) ≫ (nerveIso.{u} KanCat.{u}).hom := by
  let a := originalStage J X x
  have h : (coherentIdentityCollageIso S).inv ≫ (N).map (strictRaisedDesc a) =
      coneEdgeShape ((N).obj S) ≫ (strictRaisedCocone a).nerve :=
    rightCollageExtension_prism (strictRaisedCocone a)
  rw [← Category.assoc ((coherentIdentityCollageIso S).inv), h, Category.assoc,
    ← Category.assoc (toRaisedSite C ▷ _), coneEdgeShape_naturality, Category.assoc]
  apply congrArg (coneEdgeShape (siteOp (C := C)) ≫ ·)
  let f := (SSet.uliftFunctor.{u+1,u}).map (nerveOpIso C).inv
  let g := (DiscreteIndex.indexNerveIso.{u,u+1} Cᵒᵖ).hom
  have hp : ((f ≫ g) ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) =
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ (g ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) := by
    rw [prod_comp, Category.comp_id]
  change _ = simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 _) ≫ _
  rw [hp, Functor.map_comp, Category.assoc]
  have hn : simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫
      (strictRaisedCocone a).nerve ≫ (nerveIso.{u} KanCat.{u}).hom =
      strictKanCoconeNerve (completedStrictCocone a.obj.left) _ _ :=
    raisedKanCocone_nerve (completedStrictCocone a.obj.left)
      (fun i ↦ kanComplex_exInfinity (a.obj.left.obj i)) (kanComplex_exInfinity (colimit a.obj.left))
  rw [hn]
  rfl

private theorem raisedSiteDesc_bridge (a : Index (ObjectClass.split J X)) (i : S) :
    HEq ((SimplicialEnrichedCollage.bridgeTransform (𝟙 S) (raisedSiteDesc a)).app i)
      ((SimplicialEnrichedCollage.bridgeTransform (𝟙 S) (strictRaisedDesc a)).app i) := by
  let R := raisedSiteParameter a
  let B := HoyoisLocalizedComparison.A (Completed.{u} (ConeInput J X))
  let i₀ := AsSmall.down.{u,u,u+1}.obj (show AsSmall.{u+1} Cᵒᵖ from i)
  apply heq_of_eq
  change eId SSet.{u+1} i ≫ (R.map i i ≫
      (cylinderDesc completedConeLegs).map (.inl (R.obj i)) (.inr (R.obj i))) =
    eId SSet.{u+1} i ≫
      (CartesianMonoidalCategory.toUnit _ ≫ (strictRaisedCocone a).leg i)
  rw [← Category.assoc, R.map_id, ← Category.assoc (eId SSet.{u+1} i)]
  have hu : eId SSet.{u+1} i ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u+1}) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [hu, Category.id_comp]
  change SimplicialEnrichedCollage.mixedEdge (𝟙 B) (R.obj i) ≫ _ = _
  refine (liftedComponent completedConeLegs (R.obj i)).trans ?_
  have hleg := SplitUniverseQuillen.ordinaryEquiv_homTo.{u,u+1} KanCat.{u}
    (lowerKan.map ((kanCocone (completedStrictCocone a.obj.left)
      (fun j ↦ kanComplex_exInfinity (a.obj.left.obj j))
      (kanComplex_exInfinity (colimit a.obj.left))).ι.app i₀))
  exact hleg.symm

private theorem raisedSiteDesc_source (x : boundedNerve J X _⦋0⦌) :
    SimplicialEnrichedCollage.sourceInclusion (𝟙 S) ≫ raisedSiteDesc (originalStage J X x) =
      SimplicialEnrichedCollage.sourceInclusion (𝟙 S) ≫ strictRaisedDesc (originalStage J X x) := by
  let : IsIso (toRaisedSite C) := inferInstanceAs
    (IsIso ((SSet.uliftFunctor.{u+1,u}).map (nerveOpIso C).inv ≫ (DiscreteIndex.indexNerveIso.{u,u+1} Cᵒᵖ).hom))
  refine discreteNerveMap_ext
    (SimplicialEnrichedCollage.sourceInclusion (𝟙 S) ≫ raisedSiteDesc (originalStage J X x))
    (SimplicialEnrichedCollage.sourceInclusion (𝟙 S) ≫ strictRaisedDesc (originalStage J X x))
    (fun _ ↦ rfl) ?_
  apply (cancel_epi (toRaisedSite C)).1
  apply (cancel_mono (nerveIso.{u} KanCat.{u}).hom).1
  have h := sitePrism_source J X x
  rw [sitePrism_raised, strictPrism_raised, SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc] at h
  have hι : SSet.ι₀ ≫ (coherentIdentityCollageIso S).inv =
      (N).map (SimplicialEnrichedCollage.sourceInclusion (𝟙 S)) := by
    change coherentCylinderEndpoint _ 0 ≫ _ = _
    rw [← coherentSourceInclusion_comp_product, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [← Category.assoc SSet.ι₀, hι, ← Functor.map_comp_assoc] at h
  simpa only [Category.assoc] using h

private theorem raisedSiteDesc_target (x : boundedNerve J X _⦋0⦌) :
    SimplicialEnrichedCollage.targetInclusion (𝟙 S) ≫ raisedSiteDesc (originalStage J X x) =
      SimplicialEnrichedCollage.targetInclusion (𝟙 S) ≫ strictRaisedDesc (originalStage J X x) := by
  let : IsIso (toRaisedSite C) := inferInstanceAs
    (IsIso ((SSet.uliftFunctor.{u+1,u}).map (nerveOpIso C).inv ≫ (DiscreteIndex.indexNerveIso.{u,u+1} Cᵒᵖ).hom))
  refine discreteNerveMap_ext
    (SimplicialEnrichedCollage.targetInclusion (𝟙 S) ≫ raisedSiteDesc (originalStage J X x))
    (SimplicialEnrichedCollage.targetInclusion (𝟙 S) ≫ strictRaisedDesc (originalStage J X x))
    (fun _ ↦ rfl) ?_
  apply (cancel_epi (toRaisedSite C)).1
  apply (cancel_mono (nerveIso.{u} KanCat.{u}).hom).1
  have h := sitePrism_target J X x
  rw [sitePrism_raised, strictPrism_raised, SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc] at h
  have hι : SSet.ι₁ ≫ (coherentIdentityCollageIso S).inv =
      (N).map (SimplicialEnrichedCollage.targetInclusion (𝟙 S)) := by
    change coherentCylinderEndpoint _ 1 ≫ _ = _
    rw [← coherentTargetInclusion_comp_product, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [← Category.assoc SSet.ι₁, hι, ← Functor.map_comp_assoc] at h
  simpa only [Category.assoc] using h

/-- The actual completed evaluation prism restricts to the strict Kan
right-cone prism at every bounded stage, including the mixed simplices. -/
public theorem boundedStrictCoconePrismReadback (J : GrothendieckTopology C) (X : C) :
    BoundedStrictCoconePrismReadback J X := by
  intro x
  rw [sitePrism_raised, strictPrism_raised]
  rw [identityCollage_hom_ext _ _ (raisedSiteDesc_source x) (raisedSiteDesc_target x)
    (raisedSiteDesc_bridge (originalStage J X x))]

private theorem boundedStrictCoconeReadback (J : GrothendieckTopology C) (X : C) :
    BoundedStrictCoconeReadback J X := by
  intro x
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  refine (boundedCompletedColimitHomotopy_uncurry J X x).trans
    ((boundedStrictCoconePrismReadback J X x).trans ?_)
  change _ = uncurry (SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (colimitConeNaturalTransformation (strictConeAt J X x))))
  rw [Equiv.symm_apply_apply, colimitConeNaturalTransformation, uncurry_curry]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end
