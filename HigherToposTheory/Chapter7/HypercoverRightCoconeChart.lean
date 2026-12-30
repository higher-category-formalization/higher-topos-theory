module

import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinder
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-!
# Coherent nerve charts for the strict right cocone

The lifted discrete enrichment identifies the ordinary site chart. In
the identity collage, collapse the target copy to the cone point and
compare this collapse with the prism in the coherent nerve. The
comparison tracks all simplices of the ordinary Kan cocone.
-/

section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {I : Type u} [SmallCategory I]
  {D : Type (u + 1)} [EnrichedCategory SSet.{u} D]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev discreteRaised (I : Type u) [SmallCategory I] : SmallSimplicialCategory.{u+1} :=
  discreteSimplicialCategory (Cat.of (AsSmall.{u+1} I))

private abbrev raisedOrdinaryFunctor (G : I ⥤ ForgetEnrichment SSet.{u} D) :
    AsSmall.{u+1} I ⥤ ForgetEnrichment SSet.{u+1} (simplicialEnrichmentULift.{u,u+1} D) :=
  AsSmall.down ⋙ G ⋙ (SplitUniverseQuillen.ordinaryEquiv.{u,u+1} D).functor

private abbrev raisedEnrichedFunctor (G : I ⥤ ForgetEnrichment SSet.{u} D) :
    discreteRaised I ⟶ simplicialEnrichmentULift.{u,u+1} D :=
  ordinaryFunctorEnriched (raisedOrdinaryFunctor G)

private theorem raisedEnrichedFunctor_nerve (G : I ⥤ ForgetEnrichment SSet.{u} D) :
    (DiscreteIndex.indexNerveIso.{u,u+1} I).hom ≫
        simplicialNerveFunctor.map (raisedEnrichedFunctor G) ≫
          (simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} D)).hom =
      (SSet.uliftFunctor.{u+1,u}).map (nerveToDiscreteSimplicialNerve I) ≫
        liftedSimplicialNerveMap (ordinaryFunctorEnriched G) := by
  ext n τ
  let H := (SplitUniverseQuillen.ordinaryEquiv.{u,u+1} D).functor
  let σ := (AsSmall.up.{u,u,u+1}.mapComposableArrows n.unop.len).obj τ.down
  change HigherToposTheory.nerveSimplexEquiv (ForgetEnrichment SSet.{u} D) n
      ((discreteNerveChain σ).comp _ (ordinaryFunctorEnriched (AsSmall.down ⋙ G ⋙ H))) =
    (discreteNerveChain τ.down).comp _ (ordinaryFunctorEnriched G)
  erw [discreteNerveChain_comp_enriched (AsSmall.down ⋙ G ⋙ H), discreteNerveChain_comp_enriched G]
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u+1,u}) fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u})
      (HigherToposTheory.nerveSimplexEquiv.{u,u+1} (ForgetEnrichment SSet.{u} D) n (ordinaryChainSimplex (σ ⋙ AsSmall.down ⋙ G ⋙ H))) =
    enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u}) (ordinaryChainSimplex (τ.down ⋙ G))
  rw [nerveSimplexEquiv_transport, OriginalOrdinaryStrictModelComparison.transport_chain]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

local notation "N" => simplicialNerveFunctor
private abbrev P := StrictEnrichedCocone.ApexPoint.{u,u}
private abbrev AP := StrictEnrichedCocone.nerveApexIso.{u,u}

variable (A : SmallSimplicialCategory.{u})

private abbrev joinPoint := EnrichedCat.of SSet.{u} (EnrichedJoin A P)

private def rightCollageCollapse : simplicialCollage (𝟙 A) ⟶ joinPoint A where
  obj
    | .inl a => .left a
    | .inr _ => .right PUnit.unit
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => toUnit _
    | .inr _, .inl _ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | .inr _, .inr _ => toUnit _
  map_id := by
    rintro (x | x)
    · exact Category.comp_id _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    · change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} a b c
      rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private abbrev joinPointIso :
    (N).obj (joinPoint A) ≅ simplicialJoin ((N).obj A) (Δ[0] : SSet.{u}) :=
  simplicialNerveJoinIso (ForgetEnrichment SSet.{u} A) P ≪≫
    (simplicialJoinBifunctor.mapIso (Iso.prod (Iso.refl _) AP.symm))

private def rightCollagePrism :
    (N).obj A ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialJoin ((N).obj A) (Δ[0] : SSet.{u}) :=
  (coherentIdentityCollageIso A).inv ≫ (N).map (rightCollageCollapse A) ≫ (joinPointIso A).hom

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem rightCollagePrism_source :
    SSet.ι₀ ≫ rightCollagePrism A = simplicialJoinInl ((N).obj A) (Δ[0] : SSet.{u}) := by
  have h : SimplicialEnrichedCollage.sourceInclusion (𝟙 A) ≫ rightCollageCollapse A =
      (EnrichedJoin.inclLeft SSet.{u} A P : A ⟶ joinPoint A) := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp only [Category.comp_id]
  have h₀ : (coherentCylinderEndpoint ((N).obj A) 0) ≫ (coherentIdentityCollageIso A).inv =
      (N).map (SimplicialEnrichedCollage.sourceInclusion (𝟙 A)) := by
    rw [← coherentSourceInclusion_comp_product A, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change coherentCylinderEndpoint ((N).obj A) 0 ≫ rightCollagePrism A = _
  rw [rightCollagePrism, ← Category.assoc, h₀, ← Functor.map_comp_assoc, h]
  apply (cancel_mono (joinPointIso A).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change _ = _ ≫ ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ AP.hom)) ≫ _)
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact (LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inl (ForgetEnrichment SSet.{u} A) P).symm

private theorem rightCollagePrism_target :
    SSet.ι₁ ≫ rightCollagePrism A =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr ((N).obj A) (Δ[0] : SSet.{u}) := by
  let pp : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} A) P :=
    EnrichedOver.constant SSet.{u} (ForgetEnrichment SSet.{u} A) (show P from PUnit.unit)
  let p : A ⟶ EnrichedCat.of SSet.{u} P := pp
  have h : SimplicialEnrichedCollage.targetInclusion (𝟙 A) ≫ rightCollageCollapse A =
      p ≫ (EnrichedJoin.inclRight SSet.{u} A P : EnrichedCat.of SSet.{u} P ⟶ joinPoint A) := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  have h₁ : coherentCylinderEndpoint ((N).obj A) 1 ≫ (coherentIdentityCollageIso A).inv =
      (N).map (SimplicialEnrichedCollage.targetInclusion (𝟙 A)) := by
    rw [← coherentTargetInclusion_comp_product A, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change coherentCylinderEndpoint ((N).obj A) 1 ≫ rightCollagePrism A = _
  rw [rightCollagePrism, ← Category.assoc (coherentCylinderEndpoint _ 1), h₁,
    ← Functor.map_comp_assoc, h, Functor.map_comp]
  apply (cancel_mono (joinPointIso A).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let R : EnrichedCat.of SSet.{u} P ⟶ joinPoint A := EnrichedJoin.inclRight SSet.{u} A P
  have hr : simplicialJoinInr ((N).obj A) (Δ[0] : SSet.{u}) ≫ (joinPointIso A).inv =
      AP.hom ≫ (N).map R := by
    change _ ≫ ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ AP.hom)) ≫ _) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact congrArg (fun q ↦ AP.hom ≫ q)
      (LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr (ForgetEnrichment SSet.{u} A) P)
  have hp : (N).map p = SSet.stdSimplex.isTerminalObj₀.from _ ≫ AP.hom :=
    StrictEnrichedCocone.nerveApexIsTerminal.hom_ext _ _
  rw [hr, ← Category.assoc (SSet.stdSimplex.isTerminalObj₀.from _), ← hp]

private theorem rightCollagePrism_eq_coneEdgeShape :
    rightCollagePrism A = coneEdgeShape ((N).obj A) := by
  have h₀ : SSet.ι₀ ≫ coneEdgeShape ((N).obj A) =
      simplicialJoinInl ((N).obj A) (Δ[0] : SSet.{u}) :=
    pointInProduct_zero_coneEdgeShape _
  have h₁ : SSet.ι₁ ≫ coneEdgeShape ((N).obj A) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr ((N).obj A) (Δ[0] : SSet.{u}) :=
    pointInProduct_one_coneEdgeShape _
  have hc : coneEdgeShape ((N).obj A) ≫ simplicialJoinColor _ _ = snd _ _ := by
    have hp : fatJoinCylinderComparison ((N).obj A) (Δ[0] : SSet.{u}) ≫
        simplicialJoinColor _ _ = snd _ _ := by
      rw [simplicialJoinColor_eq]
      exact fatJoinCylinderComparison_comp_projection _ _
    rw [coneEdgeShape, Category.assoc, hp]
    exact CartesianMonoidalCategory.lift_snd _ _
  have e₀ := (rightCollagePrism_source A).trans h₀.symm
  have e₁ := (rightCollagePrism_target A).trans h₁.symm
  apply StrictEnrichedCocone.coloredCylinders_ext _ hc e₀ e₁
  apply StrictEnrichedCocone.cylinderColor_eq_of_endpoints
  · rw [← Category.assoc, e₀, Category.assoc, hc]
  · rw [← Category.assoc, e₁, Category.assoc, hc]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {A D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor

set_option backward.isDefEq.respectTransparency false

private theorem coneEdgeShape_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    f ▷ (Δ[1] : SSet.{u}) ≫ coneEdgeShape L =
      coneEdgeShape K ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  let t (K : SSet.{u}) :=
    lift (lift (fst K (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1])
  have ht : (f ▷ (Δ[1] : SSet.{u})) ≫ t L = t K ≫ ((f ⊗ₘ 𝟙 (Δ[0] : SSet.{u})) ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [t, Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.tensorHom_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [t, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
  change f ▷ (Δ[1] : SSet.{u}) ≫ t L ≫ fatJoinCylinderComparison L (Δ[0] : SSet.{u}) =
    (t K ≫ fatJoinCylinderComparison K (Δ[0] : SSet.{u})) ≫ _
  rw [← Category.assoc, ht, Category.assoc, fatJoinCylinderComparison_naturality, Category.assoc]

private abbrev rightCollageExtension {F : A ⟶ D} (c : StrictEnrichedCocone
    (I := ForgetEnrichment SSet.{u} A) (C := ForgetEnrichment SSet.{u} D) F) :
    simplicialCollage (𝟙 A) ⟶ D :=
  rightCollageCollapse A ≫ (c.extension StrictEnrichedCocone.ApexPoint.{u,u} : joinPoint A ⟶ D)

private theorem rightCollageExtension_prism {F : A ⟶ D} (c : StrictEnrichedCocone
    (I := ForgetEnrichment SSet.{u} A) (C := ForgetEnrichment SSet.{u} D) F) :
    (coherentIdentityCollageIso A).inv ≫ (N).map (rightCollageExtension c) =
      coneEdgeShape ((N).obj A) ≫ c.nerve := by
  rw [← rightCollagePrism_eq_coneEdgeShape, rightCollagePrism, rightCollageExtension, Functor.map_comp]
  let H : joinPoint A ⟶ D := c.extension StrictEnrichedCocone.ApexPoint.{u,u}
  have h : c.nerve = (joinPointIso A).inv ≫ (N).map H := rfl
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev liftedKan := simplicialEnrichmentULift.{u,u+1} KanCat.{u}

private abbrev lowerKan : KanCat.{u} ⥤ ForgetEnrichment SSet.{u} KanCat.{u} :=
  ForgetEnrichment.equivInverse SSet.{u} KanCat.{u}

private abbrev raiseKan : KanCat.{u} ⥤ ForgetEnrichment SSet.{u+1} liftedKan.{u} :=
  lowerKan ⋙ (SplitUniverseQuillen.ordinaryEquiv.{u,u+1} KanCat.{u}).functor

private def kanCocone (c : Cocone F) (hF : ∀ i, (F.obj i).KanComplex) (hc : c.pt.KanComplex) :
    Cocone (strictKanDiagram F hF) where
  pt := ⟨c.pt, hc⟩
  ι :=
    { app := fun i ↦ ObjectProperty.homMk (c.ι.app i)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (c.ι.naturality f) }

private theorem ordinaryRightConeExtension_raiseKan (c : Cocone F) (hF : ∀ i, (F.obj i).KanComplex)
    (hc : c.pt.KanComplex) :
    ordinaryRightConeExtension.{u,u+1} (raiseKan.mapCocone (kanCocone c hF hc)) =
      strictKanDiagram (coconeExtendToRightCone c) (coconeExtendToRightCone_kanComplex c hF hc) ⋙
        raiseKan := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  intro i j f
  cases f using Join.homInduction with
  | left _ _ _ => simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  | right _ _ _ =>
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    change 𝟙 (raiseKan.obj (kanCocone c hF hc).pt) = raiseKan.map (𝟙 (kanCocone c hF hc).pt)
    exact (raiseKan.map_id _).symm
  | edge _ _ => simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

private theorem strictKanDiagramNerve_raiseKan (hF : ∀ i, (F.obj i).KanComplex) :
    liftedStrictDiagramNerve.{u,u+1} (strictKanDiagram F hF ⋙ raiseKan) ≫
      (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).hom =
    strictKanDiagramNerve F hF := by
  let G := strictKanDiagram F hF
  ext n τ
  let H := (SplitUniverseQuillen.ordinaryEquiv.{u,u+1} KanCat.{u}).functor
  change HigherToposTheory.nerveSimplexEquiv.{u,u+1} KanCat.{u} n
    (ordinaryChainSimplex (τ.down ⋙ (G ⋙ lowerKan) ⋙ H)) = ordinaryChainSimplex (τ.down ⋙ G)
  apply (enrichedFunctorTransportEquiv (SSet.uliftFunctor.{u+1,u}) fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u})
      (HigherToposTheory.nerveSimplexEquiv.{u,u+1} KanCat.{u} n
        (ordinaryChainSimplex (τ.down ⋙ (G ⋙ lowerKan) ⋙ H))) =
    enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u}) (ordinaryChainSimplex (τ.down ⋙ G))
  rw [nerveSimplexEquiv_transport,
    ← OriginalOrdinaryStrictModelComparison.transport_chain (G ⋙ lowerKan) τ.down]
  rfl

private theorem raisedKanCocone_nerve (c : Cocone F) (hF : ∀ i, (F.obj i).KanComplex) (hc : c.pt.KanComplex) :
    simplicialRightConeFunctor.map (DiscreteIndex.indexNerveIso.{u,u+1} I).hom ≫
      (DiscreteIndex.raisedCocone (raiseKan.mapCocone (kanCocone c hF hc))).nerve ≫
        (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).hom =
      strictKanCoconeNerve c hF hc := by
  rw [← Category.assoc, DiscreteIndex.raisedCocone_nerve, strictCoconeNerve,
    ordinaryRightConeExtension_raiseKan, Category.assoc,
    strictKanDiagramNerve_raiseKan]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {A B : SmallSimplicialCategory.{u}}

private theorem identityCollage_hom_ext (F G : simplicialCollage (𝟙 A) ⟶ B)
    (hs : SimplicialEnrichedCollage.sourceInclusion (𝟙 A) ≫ F =
      SimplicialEnrichedCollage.sourceInclusion (𝟙 A) ≫ G)
    (ht : SimplicialEnrichedCollage.targetInclusion (𝟙 A) ≫ F =
      SimplicialEnrichedCollage.targetInclusion (𝟙 A) ≫ G)
    (hv : ∀ a : A, HEq (SimplicialEnrichedCollage.bridgeTransform (𝟙 A) F |>.app a)
      (SimplicialEnrichedCollage.bridgeTransform (𝟙 A) G |>.app a)) : F = G := by
  apply (SimplicialEnrichedCollage.collageFunctorEquiv (𝟙 A)).injective
  dsimp only [SimplicialEnrichedCollage.collageFunctorEquiv, Equiv.coe_fn_mk]
  refine Sigma.ext hs ?_
  have aux {S S' T T' : EnrichedFunctor SSet.{u} A B}
      (hS : S = S') (hT : T = T')
      (η : GradedNatTrans (𝟙_ (Center SSet.{u})) S (EnrichedFunctor.comp SSet.{u} (𝟙 A) T))
      (θ : GradedNatTrans (𝟙_ (Center SSet.{u})) S' (EnrichedFunctor.comp SSet.{u} (𝟙 A) T'))
      (hη : ∀ a, HEq (η.app a) (θ.app a)) :
      HEq (⟨T, η⟩ : Σ t : EnrichedFunctor SSet.{u} A B,
        GradedNatTrans (𝟙_ (Center SSet.{u})) S (EnrichedFunctor.comp SSet.{u} (𝟙 A) t))
        (⟨T', θ⟩ : Σ t : EnrichedFunctor SSet.{u} A B,
          GradedNatTrans (𝟙_ (Center SSet.{u})) S' (EnrichedFunctor.comp SSet.{u} (𝟙 A) t)) := by
    subst S' T'
    exact heq_of_eq (congrArg (Sigma.mk T) (GradedNatTrans.ext (funext fun a ↦ eq_of_heq (hη a))))
  exact aux hs ht _ _ hv

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory EnrichedOrdinaryCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {I : Type u} [SmallCategory I] {D : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false

private theorem discreteNerveMap_ext
    (F G : discreteSimplicialCategory (Cat.of I) ⟶ D)
    (hobj : ∀ x, F.obj x = G.obj x)
    (h : simplicialNerveFunctor.map F = simplicialNerveFunctor.map G) : F = G := by
  obtain ⟨f, ff, fi, fc⟩ := F
  obtain ⟨g, gg, gi, gc⟩ := G
  change ∀ x, f x = g x at hobj
  have hg : g = f := (funext hobj).symm
  subst g
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  apply DiscreteIndex.point_ext
  intro a
  let σ := discreteNerveChain (ComposableArrows.mk₁ a)
  let i : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨1⟩⟩
  have hσ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) σ
  change σ.comp SSet.{u} ⟨f, ff, fi, fc⟩ = σ.comp SSet.{u} ⟨f, gg, gi, gc⟩ at hσ
  have hm := eq_of_heq (EnrichedFunctor.mk.inj hσ).2
  have heq : σ.map i j ≫ ff x y = σ.map i j ≫ gg x y := congrFun (congrFun hm i) j
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  let p := SimplicialThickening.pathVertex (i := i) (j := j) (by decide)
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app heq n) (p.app n PUnit.unit)
  have hh := discreteNerveChain_map (ComposableArrows.mk₁ a) i j n (p.app n PUnit.unit)
  exact (congrArg (ff x y |>.app n) hh.symm).trans
    (hp.trans (congrArg (gg x y |>.app n) hh))

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end

section

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

local notation "N" => simplicialNerveFunctor
local notation "Coll(" C ")" => simplicialCollage (𝟙 C)

variable {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)

set_option backward.isDefEq.respectTransparency false

private def identityCollageRestriction : Coll(A) ⟶ Coll(B) where
  obj
    | .inl a => .inl (F.obj a)
    | .inr a => .inr (F.obj a)
  map
    | .inl a, .inl b => F.map a b
    | .inl a, .inr b => F.map a b
    | .inr _, .inl _ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | .inr a, .inr b => F.map a b
  map_id := by rintro (a | a) <;> exact F.map_id a
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    · exact F.map_comp a b c
    · exact F.map_comp a b c
    · exact (IsInitial.ofStrict (snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact F.map_comp a b c
    · exact (IsInitial.ofStrict (fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) SimplicialEnrichedCollage.emptyIsInitial).hom_ext _ _
    · exact F.map_comp a b c

private theorem identityCollageRestriction_fst :
    identityCollageRestriction F ≫ identityCollageCategoryProjection B =
      identityCollageCategoryProjection A ≫ F := by
  refine EnrichedFunctor.ext _ (fun z ↦ by cases z <;> rfl) ?_
  rintro (a | a) (b | b)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem identityCollageRestriction_snd :
    identityCollageRestriction F ≫ identityCollageIntervalProjection B =
      identityCollageIntervalProjection A := by
  refine EnrichedFunctor.ext _ (fun z ↦ by cases z <;> rfl) ?_
  rintro (a | a) (b | b) <;> exact SimplicialEnrichedCollage.interval_hom_ext _ _

private theorem coherentIdentityCollageIso_restrict :
    (N).map F ▷ (Δ[1] : SSet.{u}) ≫ (coherentIdentityCollageIso B).inv =
      (coherentIdentityCollageIso A).inv ≫ (N).map (identityCollageRestriction F) := by
  apply (cancel_mono (coherentIdentityCollageIso B).hom).1
  apply (cancel_epi (coherentIdentityCollageIso A).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h₀ : (coherentIdentityCollageIso B).inv ≫ (N).map (identityCollageCategoryProjection B) =
      fst ((N).obj B) (Δ[1] : SSet.{u}) := by
    rw [← coherentIdentityCollageIso_hom_fst, Iso.inv_hom_id_assoc]
  have h₁ : (coherentIdentityCollageIso B).inv ≫
      (N).map (identityCollageIntervalProjection B) ≫ enrichedIntervalNerveIso.hom =
      snd ((N).obj B) (Δ[1] : SSet.{u}) := by
    rw [← coherentIdentityCollageIso_hom_snd, Iso.inv_hom_id_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, coherentIdentityCollageIso_hom_fst, h₀,
      CartesianMonoidalCategory.whiskerRight_fst, coherentIdentityCollageIso_hom_fst_assoc,
      ← Functor.map_comp, identityCollageRestriction_fst]
  · simp only [Category.assoc, coherentIdentityCollageIso_hom_snd, h₁,
      CartesianMonoidalCategory.whiskerRight_snd,
      ← Functor.map_comp_assoc, identityCollageRestriction_snd]

end

end HigherToposTheory.HoyoisTestSpaceNaturality

end
