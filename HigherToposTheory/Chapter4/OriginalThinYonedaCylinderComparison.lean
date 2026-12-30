module

import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinder
import all HigherToposTheory.Chapter4.OriginalThinConeEvaluation
import all HigherToposTheory.Chapter4.OriginalThinYonedaCone
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Exact comparison of the original Yoneda cylinders

The shape is the universe lift of the opposite of the original coherent
nerve. All comparisons use the original enriched natural transformation.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 750000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)
  (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)

local notation "Idx" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)
local notation "Coefficients" => StrictSimplicialDiagrams.coefficientSupport (EnrichedCat.of SSet C)
local notation "Diagrams" => StrictSimplicialDiagrams.literalSupport (EnrichedCat.of SSet C) Idx

section LiftCylinderNaturality

local notation "L" => cylinderLiftFunctor

private theorem liftCylinder_naturality {K B : SSet.{u}} (g : K ⟶ B) :
    liftCylinder K ≫ L.map (g ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) =
      (L.map g ⊗ₘ 𝟙 (Δ[1] : SSet.{u+1})) ≫ liftCylinder B := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let w := (uliftStdIso.{u,u+1} ⦋1⦌).inv.app n t
  change (L.map (g ⊗ₘ 𝟙 _)).app n ((Functor.LaxMonoidal.μ L _ _).app n (x, w)) =
    (Functor.LaxMonoidal.μ L _ _).app n ((L.map g).app n x, w)
  rw [uliftTensor_app, uliftTensor_app]
  rfl

end LiftCylinderNaturality

section CollageEvaluation

open CartesianMonoidalCategory (fst snd lift)

local notation "N" => simplicialNerveFunctor
local notation "L" => cylinderLiftFunctor

universe h

variable (J : SmallSimplicialCategory.{u}) {D : Type (u + 1)} [Category.{h} D]
  [EnrichedOrdinaryCategory SSet.{u} D]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} J D))
  (Q : ObjectProperty D)
  (hPQ : ∀ (F : P.FullSubcategory) (x : J), Q (F.obj.toEnrichedFunctor.obj x))

private abbrev identityCollageEvaluation (τ : EnrichedFunctor SSet.{u} enrichedCollageInterval.{u} P.FullSubcategory) :
    EnrichedFunctor SSet.{u} (simplicialCollage (𝟙 J)) Q.FullSubcategory :=
  evaluate J P Q hPQ ((identityCollageIntervalProjection J).comp SSet.{u} τ)
    (identityCollageCategoryProjection J)

private theorem identityCollageEvaluation_precomp
    {B : Type u} [EnrichedCategory SSet.{u} B]
    (τ : EnrichedFunctor SSet.{u} enrichedCollageInterval.{u} P.FullSubcategory)
    (β : EnrichedFunctor SSet.{u} B (simplicialCollage (𝟙 J))) :
    β.comp SSet.{u} (identityCollageEvaluation J P Q hPQ τ) =
      evaluate J P Q hPQ ((β.comp SSet.{u} (identityCollageIntervalProjection J)).comp SSet.{u} τ)
        (β.comp SSet.{u} (identityCollageCategoryProjection J)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, identityCollageEvaluation, evaluate, Category.assoc]
  rw [← Category.assoc (β.map x y), CartesianMonoidalCategory.comp_lift]
  rfl

private abbrev collapseDomain (J : SmallSimplicialCategory.{u}) :=
  ForgetEnrichment SSet.{u} (simplicialCollage (𝟙 J))

private theorem nerveEvaluation_identityCollage
    (τ : EnrichedFunctor SSet.{u} enrichedCollageInterval.{u} P.FullSubcategory) :
    liftCylinder ((N).obj J) ≫ L.map (coherentIdentityCollageIso J).inv ≫
      liftedNerveMap (D := collapseDomain J)
        (A := ForgetEnrichment SSet.{u} Q.FullSubcategory) (identityCollageEvaluation J P Q hPQ τ) =
      (𝟙 _ ⊗ₘ ((uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map enrichedIntervalNerveIso.{u}.inv ≫
        liftedNerveMap (D := ForgetEnrichment SSet.{u} enrichedCollageInterval.{u})
          (A := ForgetEnrichment SSet.{u} P.FullSubcategory) τ)) ≫ nerveEvaluation J P Q hPQ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let w := ((uliftStdIso.{u,u+1} ⦋1⦌).inv.app n t).down
  let e := coherentIdentityCollageIso J
  let b := e.inv.app n (x.down, w)
  have hback : e.hom.app n b = (x.down, w) :=
    by
      let z : ((N).obj J ⊗ (Δ[1] : SSet.{u})).obj n := (x.down, w)
      change (e.inv ≫ e.hom).app n z = z
      rw [e.inv_hom_id]
      rfl
  have hfst : b.comp SSet.{u} (identityCollageCategoryProjection J) = x.down := by
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentIdentityCollageIso_hom_fst J) n) b
    change (e.hom.app n b).1 = b.comp SSet.{u} (identityCollageCategoryProjection J) at hp
    rw [hback] at hp
    exact hp.symm
  have hsnd : b.comp SSet.{u} (identityCollageIntervalProjection J) =
      enrichedIntervalNerveIso.{u}.inv.app n w := by
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentIdentityCollageIso_hom_snd J) n) b
    change (e.hom.app n b).2 = enrichedIntervalNerveIso.{u}.hom.app n
      (b.comp SSet.{u} (identityCollageIntervalProjection J)) at hp
    rw [hback] at hp
    change w = _ at hp
    rw [hp]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app enrichedIntervalNerveIso.{u}.hom_inv_id n)
      (b.comp SSet.{u} (identityCollageIntervalProjection J))).symm
  have hμ := uliftTensor_app.{u,u+1} n x ((uliftStdIso.{u,u+1} ⦋1⦌).inv.app n t)
  change (((L.map e.inv).app n
      ((Functor.LaxMonoidal.μ L _ _).app n ⟨x, (uliftStdIso.{u,u+1} ⦋1⦌).inv.app n t⟩)).down).comp SSet.{u}
      (identityCollageEvaluation J P Q hPQ τ) =
      evaluate J P Q hPQ ((enrichedIntervalNerveIso.{u}.inv.app n w).comp SSet.{u} τ) x.down
  rw [hμ]
  change b.comp SSet.{u} (identityCollageEvaluation J P Q hPQ τ) = _
  rw [identityCollageEvaluation_precomp, hfst, hsnd]

end CollageEvaluation

section EvaluationIdentity

universe a h

open CartesianMonoidalCategory (lift toUnit)

variable {J : Type u} [EnrichedCategory SSet.{u} J]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{u} D]

private theorem evalHom_of_id (A : EnrichedFunctorCategory SSet.{u} J D) (i j : J) :
    let H := (i ⟶[SSet.{u}] j)
    lift (toUnit H ≫ eId SSet.{u} A ≫ (diagramHomIso A A).hom) (𝟙 H) ≫
      evalHom A.toEnrichedFunctor A.toEnrichedFunctor i j = A.toEnrichedFunctor.map i j := by
  dsimp only
  let p := eId SSet.{u} A ≫ (diagramHomIso A A).hom
  have hp : p ≫ homApp A.toEnrichedFunctor A.toEnrichedFunctor i =
      eId SSet.{u} (A.toEnrichedFunctor.obj i) := by
    simp only [p, ← eHomEquiv_id, Category.assoc, diagramHomIso_hom_app, diagram_eHomEquiv_π]
    simp
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro g
  have hj : (p.app d PUnit.unit).app i = idAt d (A.toEnrichedFunctor.obj i) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp d) PUnit.unit
  change compAt ((p.app d PUnit.unit).app i) ((A.toEnrichedFunctor.map i j).app d g) = _
  rw [hj, idAt_comp]

end EvaluationIdentity

section LiftedIntervalPoint

open RightMappingComparison (homMap)
open Functor.LaxMonoidal (ε)
open scoped Simplicial

local notation "N" => simplicialNerveFunctor

private theorem nerveIntervalIdentity (d : (Δ[1] : SSet.{u}) ⟶
      (N).obj enrichedCollageInterval.{u})
    (hd : SSet.yonedaEquiv d = 𝟙 enrichedCollageInterval.{u}) :
    d = enrichedIntervalNerveIso.{u}.inv := by
  apply (cancel_mono enrichedIntervalNerveIso.{u}.hom).1
  rw [Iso.inv_hom_id]
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  change enrichedIntervalNerveIso.hom.app (op ⦋0⦌)
    (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
  rw [enrichedIntervalNerveIso_vertex, ← yonedaEquiv_vertex]
  have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) d
  rw [← hn, coherentNerveVertexEquiv_eval]
  change stdSimplex.obj₀Equiv.symm (show Fin 2 from
    (((cosimplicialThickening.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).comp SSet
      (SSet.yonedaEquiv d)).obj ⟨⟨0⟩⟩).as.down) = _
  rw [hd]
  rfl

private theorem interval_natural_nerve {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D]
    (d : (Δ[1] : SSet.{u+1}) ⟶ enrichedNerve (ForgetEnrichment SSet.{u} D)) :
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u+1,u}).map enrichedIntervalNerveIso.{u}.inv ≫
      liftedNerveMap (D := ForgetEnrichment SSet.{u} enrichedCollageInterval.{u})
        (SSet.yonedaEquiv d) =
      d := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (SSet.yonedaEquiv enrichedIntervalNerveIso.{u}.inv).comp SSet.{u}
    (SSet.yonedaEquiv d) = SSet.yonedaEquiv d
  have h : SSet.yonedaEquiv enrichedIntervalNerveIso.{u}.inv = 𝟙 enrichedCollageInterval.{u} := by
    let i : (Δ[1] : SSet.{u}) ⟶ (N).obj enrichedCollageInterval.{u} := SSet.yonedaEquiv.symm (𝟙 enrichedCollageInterval.{u})
    rw [← nerveIntervalIdentity i (Equiv.apply_symm_apply _ _)]
    exact Equiv.apply_symm_apply _ _
  rw [h]
  rfl

universe v

private theorem intervalHomSourceTransport {D : Type (max u v)} [Category.{u} D] [SimplicialCategory D]
    (b : ((N).obj (simplicialEnrichmentULift.{u,v} D)) _⦋1⦌) :
    (nerveSimplexEquiv D (op ⦋1⦌) b).obj coherentIntervalSource.{u} =
      b.obj coherentIntervalSource.{max u v} :=
  congrArg (fun F ↦ F.obj coherentIntervalSource.{u}) (nerveSimplexEquiv_transport D (op ⦋1⦌) b)

private theorem intervalHomTargetTransport {D : Type (max u v)} [Category.{u} D] [SimplicialCategory D]
    (b : ((N).obj (simplicialEnrichmentULift.{u,v} D)) _⦋1⦌) :
    (nerveSimplexEquiv D (op ⦋1⦌) b).obj coherentIntervalTarget.{u} =
      b.obj coherentIntervalTarget.{max u v} :=
  congrArg (fun F ↦ F.obj coherentIntervalTarget.{u}) (nerveSimplexEquiv_transport D (op ⦋1⦌) b)

private theorem mapWithEndpoints_congr
    {A : Type u} {B : Type (max u v)} [EnrichedCategory SSet.{max u v} A] [EnrichedCategory SSet.{max u v} B]
    {F G : EnrichedFunctor SSet.{max u v} A B} (h : F = G) (a b : A) (x y : B)
    (hf₀ : F.obj a = x) (hf₁ : F.obj b = y) (hg₀ : G.obj a = x) (hg₁ : G.obj b = y) :
    F.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{max u v}] y) hf₀ hf₁) =
      G.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{max u v}] y) hg₀ hg₁) := by
  subst G
  rfl

private theorem transportedIntervalHomOfPoint {D : Type (max u v)} [Category.{u} D] [SimplicialCategory D]
    {x y : D} (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    let L := SSet.uliftFunctor.{v,u}
    let e := coherentNerveEdgeOfPoint (C := simplicialEnrichmentULift.{u,v} D) (b := x) (c := y)
      (ε L ≫ L.map p)
    let b := SSet.yonedaEquiv e.val
    let hx := (coherentNerveEdge_source e.val).symm.trans e.property.1
    let hy := (coherentNerveEdge_target e.val).symm.trans e.property.2
    coherentIntervalPathIso.{u}.hom ≫
      (nerveSimplexEquiv D (op ⦋1⦌) b).map coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫
      eqToHom (congrArg₂ (fun s t : D ↦ s ⟶[SSet.{u}] t)
        ((intervalHomSourceTransport b).trans hx) ((intervalHomTargetTransport b).trans hy)) = p := by
  dsimp only
  let L := SSet.uliftFunctor.{v,u}
  let e := coherentNerveEdgeOfPoint (C := simplicialEnrichmentULift.{u,v} D) (b := x) (c := y)
    (ε L ≫ L.map p)
  let b := SSet.yonedaEquiv e.val
  let x' := b.obj coherentIntervalSource.{max u v}
  let y' := b.obj coherentIntervalTarget.{max u v}
  let hx : x' = x := (coherentNerveEdge_source e.val).symm.trans e.property.1
  let hy : y' = y := (coherentNerveEdge_target e.val).symm.trans e.property.2
  have he : coherentIntervalPathIso.{max u v}.hom ≫ homMap b hx hy = ε L ≫ L.map p := by
    apply (SSet.unitHomEquiv _).injective
    have he' := (coherentNerveEdgeEquiv_apply e).symm
    refine he'.trans ?_
    exact Equiv.apply_symm_apply (coherentNerveEdgeEquiv (C := simplicialEnrichmentULift.{u,v} D) x y)
      (SSet.unitHomEquiv _ (ε L ≫ L.map p))
  have hL : ε L ≫ L.map coherentIntervalPathIso.{u}.hom ≫
      (uliftOrdinalEnrichedFunctor.{u,v} 1).map coherentIntervalSource.{u}
        coherentIntervalTarget.{u} = coherentIntervalPathIso.{max u v}.hom :=
    SimplicialEnrichedCollage.interval_hom_ext _ _
  apply (fullyFaithfulSSetULift.{u,v}).map_injective
  apply (cancel_epi (ε L)).1
  rw [Functor.map_comp]
  change ε L ≫ L.map coherentIntervalPathIso.{u}.hom ≫ L.map
    ((nerveSimplexEquiv D (op ⦋1⦌) b).map _ _ ≫ eqToHom _) = ε L ≫ L.map p
  let G := enrichedFunctorTransport L (nerveSimplexEquiv D (op ⦋1⦌) b)
  let U := uliftOrdinalEnrichedFunctor.{u,v} 1
  have hc : U.comp SSet.{max u v} b = G := (nerveSimplexEquiv_transport D (op ⦋1⦌) b).symm
  let hx' : G.obj coherentIntervalSource.{u} = x := (intervalHomSourceTransport b).trans hx
  let hy' : G.obj coherentIntervalTarget.{u} = y := (intervalHomTargetTransport b).trans hy
  have hG := mapWithEndpoints_congr hc coherentIntervalSource.{u} coherentIntervalTarget.{u} x y
    hx hy hx' hy'
  rw [EnrichedFunctor.comp_map, Category.assoc] at hG
  rw [Functor.map_comp, eqToHom_map, ← Category.assoc, Category.assoc (ε L)]
  change (ε L ≫ L.map coherentIntervalPathIso.{u}.hom) ≫ (G.map _ _ ≫ eqToHom _) = _
  rw [← hG, ← he]
  have hL' : (ε L ≫ L.map coherentIntervalPathIso.{u}.hom) ≫
      U.map coherentIntervalSource.{u} coherentIntervalTarget.{u} = coherentIntervalPathIso.{max u v}.hom := by
    rw [Category.assoc]
    exact hL
  rw [← Category.assoc, hL']
  rfl

end LiftedIntervalPoint

section PointCylinderNaturality

open CartesianMonoidalCategory (fst snd lift)

local notation "Jmap" => HigherToposTheory.simplicialJoinBifunctor

private theorem pointJoinCylinder_naturality {K A B : SSet.{u}}
    (f : (Δ[0] : SSet.{u}) ⟶ A) (g : K ⟶ B) :
    pointJoinCylinder K ≫ (Jmap).map (f ×ₘ g) =
      lift (lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ f) (fst K Δ[1] ≫ g))
        (snd K Δ[1]) ≫ fatJoinCylinderComparison A B := by
  rw [pointJoinCylinder, Category.assoc, ← fatJoinCylinderComparison_naturality,
    ← Category.assoc]
  apply congrArg (fun z ↦ z ≫ fatJoinCylinderComparison A B)
  apply CartesianMonoidalCategory.hom_ext
  · change lift _ _ ≫ ((f ⊗ₘ g) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ fst _ _ = _
    rw [CartesianMonoidalCategory.tensorHom_fst,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  · simp

private theorem pointJoinCylinder_map
    {K A B : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ A)
    (g : K ⟶ B) (q : B ⟶ A)
    (hq : g ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ f) :
    pointJoinCylinder K ≫ (Jmap).map (f ×ₘ g) =
      (g ⊗ₘ 𝟙 _) ≫ lift (lift (fst B Δ[1] ≫ q) (fst B Δ[1]))
        (snd B Δ[1]) ≫ fatJoinCylinderComparison A B := by
  rw [pointJoinCylinder_naturality, ← Category.assoc]
  apply congrArg (fun z ↦ z ≫ fatJoinCylinderComparison A B)
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
  simp only [CartesianMonoidalCategory.tensorHom_fst_assoc,
    CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id, hq]
  rw [← Category.assoc (fst K Δ[1])]
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (fst K Δ[1] ≫ SSet.stdSimplex.isTerminalObj₀.from K)
    (SSet.stdSimplex.isTerminalObj₀.from _)]

end PointCylinderNaturality

section OriginalCollage

private abbrev CollageApexPoint : Type u := StrictEnrichedCocone.ApexPoint.{u,u}

local notation "Apex" => CollageApexPoint
local notation "Coll" => simplicialCollage (𝟙 Idx)
local notation "E" => (plainJoin I Apex)ᵒᵖ

private abbrev originalCollapsedExtension : EnrichedFunctor SSet.{u} Coll Cᵒᵖ :=
  (collageCollapse (oppositeJoinPresentation I Apex) (op (PUnit.unit : Apex))).comp SSet.{u}
    (NativeCoherentOpposite.opHom
      (C := EnrichedCat.of SSet.{u} (plainJoin I Apex)) (D := EnrichedCat.of SSet.{u} C) (c.extension Apex))

private abbrev originalCollageYoneda : EnrichedFunctor SSet.{u} Coll (Coefficients).FullSubcategory :=
  (c.originalCollapsedExtension).comp SSet.{u} (supportedCovariantYoneda hK)

private theorem originalCollageYoneda_mixed (i j : Iᵒᵖ) :
    (c.originalCollageYoneda hK).map (Sum.inl i) (Sum.inr j) =
      CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ c.originalRepresentableLegPoint j := by
  change ((oppositeJoinPresentation I Apex).forward (op PUnit.unit) j).from _ ≫
      c.leg j.unop ≫ (supportedCovariantYoneda hK).map (op c.pt) (op (F.obj j.unop)) = _
  rw [← Category.assoc]
  rfl

private theorem originalCollageYoneda_source (i j : Iᵒᵖ) :
    (c.originalCollageYoneda hK).map (Sum.inl i) (Sum.inl j) =
      (originalRepresentableDiagonal (I := I) c.pt).toEnrichedFunctor.map i j := by
  change ((CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eId _ _) ≫
    (c.extension Apex).map _ _ ) ≫ (supportedCovariantYoneda hK).map _ _ = _
  let z : EnrichedJoin I Apex := EnrichedJoin.right PUnit.unit
  change ((CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eId SSet.{u} z) ≫
    (c.extension Apex).map z z) ≫ (supportedCovariantYoneda hK).map (op c.pt) (op c.pt) = _
  rw [Category.assoc, Category.assoc, (c.extension Apex).map_id_assoc]
  have he : eId SSet.{u} c.pt ≫ (supportedCovariantYoneda hK).map (op c.pt) (op c.pt) =
      eId SSet.{u} ((supportedCovariantYoneda hK).obj (op c.pt)) :=
    (supportedCovariantYoneda hK).map_id (op c.pt)
  change CartesianMonoidalCategory.toUnit (i ⟶[SSet.{u}] j) ≫ eId SSet.{u} c.pt ≫
    (supportedCovariantYoneda hK).map (op c.pt) (op c.pt) = _
  rw [he]
  rfl

private theorem originalCollageYoneda_target (i j : Iᵒᵖ) :
    (c.originalCollageYoneda hK).map (Sum.inr i) (Sum.inr j) =
      (originalOppositeRepresentableDiagram F).toEnrichedFunctor.map i j := by
  change (𝟙 (i ⟶[SSet.{u}] j) ≫ F.map j.unop i.unop) ≫
    (supportedCovariantYoneda hK).map (op (F.obj i.unop)) (op (F.obj j.unop)) = _
  rw [Category.id_comp]
  rfl

end OriginalCollage

section OriginalConeViaCollage

open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open CartesianMonoidalCategory (fst snd lift)

local notation "Apex" => CollageApexPoint
local notation "N" => simplicialNerveFunctor
local notation "L" => cylinderLiftFunctor
local notation "K" => (SimplicialNerve I).op

private abbrev oppositeApexNerveIso : (Δ[0] : SSet.{u}) ≅ SimplicialNerve (Apexᵒᵖ) :=
  (stdSimplex.opIso ⦋0⦌).symm ≪≫ SSet.opFunctor.mapIso (StrictEnrichedCocone.nerveApexIso.{u,u}) ≪≫
    (simplicialNerveOppositeIso Apex)

private theorem originalPointCylinder_through_collage :
    pointJoinCylinder K ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (oppositeApexNerve.{u} ×ₘ (simplicialNerveOppositeIso I).hom) ≫
        (oppositeJoinChart I Apex).inv =
      ((simplicialNerveOppositeIso I).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        (coherentIdentityCollageIso Idx).inv ≫ (N).map
          (bundledCollapse (oppositeJoinPresentation I Apex) (op (PUnit.unit : Apex))) := by
  let e := oppositeJoinChart I Apex
  let j := (simplicialNerveOppositeIso I).hom
  let q : SimplicialNerve Iᵒᵖ ⟶ SimplicialNerve (Apexᵒᵖ) :=
    SimplicialNerve.map (D := Apexᵒᵖ) (constant SSet.{u} Iᵒᵖ (op (PUnit.unit : Apex)))
  have hq : j ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ oppositeApexNerve.{u} :=
    (SSet.stdSimplex.isTerminalObj₀.ofIso oppositeApexNerveIso.{u}).hom_ext _ _
  have hp := pointJoinCylinder_map oppositeApexNerve.{u} j q hq
  have hc := collageCollapseCylinder_eq (oppositeJoinPresentation I Apex) (op (PUnit.unit : Apex)) e
    (oppositeJoinChart_inl I Apex) (oppositeJoinChart_inr I Apex)
  change pointJoinCylinder K ≫ HigherToposTheory.simplicialJoinBifunctor.map (oppositeApexNerve.{u} ×ₘ j) ≫
    e.inv = _ ≫ _ ≫ _
  rw [← Category.assoc, hp, ← hc, collageCollapseCylinder]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

private theorem originalThinYonedaCone_uncurried_through_collage :
    leftConeCylinder (L.obj K) ≫ c.originalThinYonedaCone hK =
      ((L.map (simplicialNerveOppositeIso I).hom) ⊗ₘ 𝟙 (Δ[1] : SSet.{u+1})) ≫
        liftCylinder ((N).obj Idx) ≫ L.map (coherentIdentityCollageIso Idx).inv ≫
        liftedNerveMap (D := collapseDomain Idx) (c.originalCollageYoneda hK) := by
  let j := (simplicialNerveOppositeIso I).hom
  let e := uliftStdJoinIso.{u,u+1} ⦋0⦌ K
  let a := oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom
  let y := supportedCovariantYoneda hK
  change pointJoinCylinder (L.obj K) ≫ e.inv ≫ L.map a ≫ liftedNerveMap y = _
  rw [← liftCylinder_pointJoinCylinder K]
  simp only [Category.assoc]
  change liftCylinder K ≫ L.map (pointJoinCylinder K) ≫ e.hom ≫ e.inv ≫ L.map a ≫ liftedNerveMap y = _
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  have ha : pointJoinCylinder K ≫ a =
      (j ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (coherentIdentityCollageIso Idx).inv ≫
        SimplicialNerve.map (C := collapseDomain Idx) (D := Cᵒᵖ) (c.originalCollapsedExtension) := by
    change pointJoinCylinder K ≫ (oppositeCoconeDiagram c.nerve ≫ (simplicialNerveOppositeIso C).hom) = _
    rw [originalOppositeCocone_enriched]
    let E := (plainJoin I Apex)ᵒᵖ
    let m : EnrichedCat.of SSet.{u} E ⟶ EnrichedCat.of SSet.{u} Cᵒᵖ :=
      NativeCoherentOpposite.opHom
        (C := EnrichedCat.of SSet.{u} (plainJoin I Apex)) (D := EnrichedCat.of SSet.{u} C) (c.extension Apex)
    have hm := congrArg (fun f ↦ f ≫ (N).map m) (originalPointCylinder_through_collage (I := I))
    simp only [Category.assoc] at hm
    refine hm.trans ?_
    rw [← Functor.map_comp]
    rfl
  rw [ha]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (liftCylinder_naturality j), liftedNerveMap_comp]
  rfl

end OriginalConeViaCollage

section OriginalInterval

open Functor.LaxMonoidal (ε)

local notation "L" => cylinderLiftFunctor
local notation "Dg" => (Diagrams).FullSubcategory

private abbrev originalSourceDiagram : Dg := diagonalRepresentableObject (I := I) hK c.pt
private abbrev originalTargetDiagram : Dg := originalRepresentableDiagramObject (F := F) hK
private abbrev originalPoint :
    𝟙_ SSet.{u} ⟶ (c.originalSourceDiagram hK ⟶[SSet.{u}] originalTargetDiagram (F := F) hK) :=
  let α : (c.originalSourceDiagram hK).obj ⟶ (originalTargetDiagram (F := F) hK).obj :=
    c.originalRepresentableTransformation
  let p := eHomEquiv SSet.{u} α
  p

private abbrev originalLargePointEdge :
    CoherentNerveEdge (C := simplicialEnrichmentULift.{u,u+1} (ForgetEnrichment SSet.{u} Dg))
      (c.originalSourceDiagram hK) (originalTargetDiagram (F := F) hK) :=
  coherentNerveEdgeOfPoint (ε L ≫ L.map (c.originalPoint hK))

private theorem pointEdge_val_eq_cast
    {V : SmallSimplicialCategory.{u+1}} {x y x' y' : V} (hx : x = x') (hy : y = y')
    (p : 𝟙_ SSet.{u+1} ⟶ (x ⟶[SSet.{u+1}] y)) :
    (coherentNerveEdgeOfPoint (C := V) (p ≫ eqToHom (congrArg₂
      (fun b t : V ↦ b ⟶[SSet.{u+1}] t) hx hy))).val = (coherentNerveEdgeOfPoint p).val := by
  subst x' y'
  simp only [eqToHom_refl, Category.comp_id]

private theorem originalNativeRepresentableNerveEdge_large :
    c.originalNativeRepresentableNerveEdge hK =
      (c.originalLargePointEdge hK).val ≫
        (simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} Dg)).hom := by
  let E := evaluationEnrichedCategory Idx Diagrams
  let A : E := c.originalSourceDiagram hK
  let B : E := originalTargetDiagram (F := F) hK
  let p : 𝟙_ SSet.{u+1} ⟶ (A ⟶[SSet.{u+1}] B) := ε L ≫ L.map (c.originalPoint hK)
  let a := diagramVertex Idx Diagrams A
  let b := diagramVertex Idx Diagrams B
  have hv := pointEdge_val_eq_cast (V := E) (x := A) (y := B)
    (x' := coherentNerveVertexEquiv E a) (y' := coherentNerveVertexEquiv E b)
    (diagramVertex_label Idx Diagrams A).symm (diagramVertex_label Idx Diagrams B).symm p
  let i := simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} Dg)
  change (_ : Δ[1] ⟶ simplicialNerveFunctor.obj E) ≫ i.hom =
    (coherentNerveEdgeOfPoint (C := E) p).val ≫ i.hom
  unfold nativeTransformationPoint
  rw [← Category.assoc]
  exact congrArg (fun f : Δ[1] ⟶ simplicialNerveFunctor.obj E ↦ f ≫ i.hom) hv

private abbrev originalInterval : EnrichedFunctor SSet.{u} enrichedCollageInterval.{u} Dg :=
  nerveSimplexEquiv (ForgetEnrichment SSet.{u} Dg) (op ⦋1⦌)
    (SSet.yonedaEquiv (c.originalLargePointEdge hK).val)

private theorem originalInterval_nerve :
    SSet.yonedaEquiv (c.originalNativeRepresentableNerveEdge hK) = c.originalInterval hK := by
  rw [originalNativeRepresentableNerveEdge_large, SSet.yonedaEquiv_comp]
  rfl

private theorem originalInterval_source :
    (c.originalInterval hK).obj coherentIntervalSource.{u} = c.originalSourceDiagram hK :=
  (intervalHomSourceTransport (SSet.yonedaEquiv (c.originalLargePointEdge hK).val)).trans
    ((coherentNerveEdge_source (c.originalLargePointEdge hK).val).symm.trans
      (c.originalLargePointEdge hK).property.1)

private theorem originalInterval_target :
    (c.originalInterval hK).obj coherentIntervalTarget.{u} = originalTargetDiagram (F := F) hK :=
  (intervalHomTargetTransport (SSet.yonedaEquiv (c.originalLargePointEdge hK).val)).trans
    ((coherentNerveEdge_target (c.originalLargePointEdge hK).val).symm.trans
      (c.originalLargePointEdge hK).property.2)

private theorem originalInterval_map :
    coherentIntervalPathIso.{u}.hom ≫ (c.originalInterval hK).map
        coherentIntervalSource.{u} coherentIntervalTarget.{u} ≫
      eqToHom (congrArg₂ (fun x y : Dg ↦ x ⟶[SSet.{u}] y)
        (c.originalInterval_source hK) (c.originalInterval_target hK)) = c.originalPoint hK :=
  transportedIntervalHomOfPoint (D := ForgetEnrichment SSet.{u} Dg) (c.originalPoint hK)

end OriginalInterval

section EvaluationTransport

universe d h

open CartesianMonoidalCategory (toUnit lift)

variable (J : SmallSimplicialCategory.{u}) {D : Type d} [Category.{h} D]
  [EnrichedOrdinaryCategory SSet.{u} D]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} J D)) (Q : ObjectProperty D)
  (hPQ : ∀ (F : P.FullSubcategory) (x : J), Q (F.obj.toEnrichedFunctor.obj x))

private abbrev evaluationValue (G : P.FullSubcategory) (i : J) : Q.FullSubcategory :=
  ⟨G.obj.toEnrichedFunctor.obj i, hPQ G i⟩

private theorem evalTransport {A B A' B' : P.FullSubcategory} (ha : A = A') (hb : B = B')
    (i j : J) (p : 𝟙_ SSet.{u} ⟶ A ⟶[SSet.{u}] B) :
    lift (toUnit (i ⟶[SSet.{u}] j) ≫ p ≫ (diagramHomIso A.obj B.obj).hom) (𝟙 _) ≫
      evalHom A.obj.toEnrichedFunctor B.obj.toEnrichedFunctor i j ≫
      eqToHom (congrArg₂ (fun a b : Q.FullSubcategory ↦ a ⟶[SSet.{u}] b)
        (congrArg (fun X ↦ evaluationValue J P Q hPQ X i) ha)
        (congrArg (fun X ↦ evaluationValue J P Q hPQ X j) hb)) =
    lift (toUnit (i ⟶[SSet.{u}] j) ≫ p ≫
        eqToHom (congrArg₂ (fun a b : P.FullSubcategory ↦ a ⟶[SSet.{u}] b) ha hb) ≫
          (diagramHomIso A'.obj B'.obj).hom) (𝟙 _) ≫
      evalHom A'.obj.toEnrichedFunctor B'.obj.toEnrichedFunctor i j := by
  subst A' B'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

end EvaluationTransport

section OriginalCollageEvaluation

open CartesianMonoidalCategory (toUnit lift)

local notation "N" => simplicialNerveFunctor
local notation "L" => cylinderLiftFunctor
local notation "Dg" => (Diagrams).FullSubcategory
local notation "Kcoeff" => (Coefficients).FullSubcategory
local notation "Jp" => (fun (G : Dg) (i : Idx) ↦ G.property i)
local notation "Coll" => simplicialCollage (𝟙 Idx)

private abbrev originalValue (G : Dg) (i : Idx) : Kcoeff :=
  evaluationValue Idx Diagrams Coefficients Jp G i

private theorem mapIntervalIdentity {A B : Dg} (h : A = B) :
    eId SSet.{u} A ≫ eqToHom (congrArg₂ (fun a b : Dg ↦ a ⟶[SSet.{u}] b) h h) = eId SSet.{u} B := by
  subst B
  exact Category.comp_id _

private theorem originalCollageEvaluation_eq :
    identityCollageEvaluation Idx Diagrams Coefficients Jp (c.originalInterval hK) =
      c.originalCollageYoneda hK := by
  let τ := c.originalInterval hK
  let s := coherentIntervalSource.{u}
  let t := coherentIntervalTarget.{u}
  let A := c.originalSourceDiagram hK
  let B := originalTargetDiagram (F := F) hK
  have hs : τ.obj s = A := c.originalInterval_source hK
  have ht : τ.obj t = B := c.originalInterval_target hK
  have ho : ∀ x : Coll, (identityCollageEvaluation Idx Diagrams Coefficients Jp τ).obj x =
      (c.originalCollageYoneda hK).obj x := by
    rintro (i | i)
    · exact congrArg (fun G ↦ originalValue G i) hs
    · exact congrArg (fun G ↦ originalValue G i) ht
  refine EnrichedFunctor.ext SSet.{u} ho ?_
  rintro (i | i) (j | j)
  · rw [c.originalCollageYoneda_source hK i j]
    have hi : SimplicialThickening.pathVertex (i := s) (j := s) (by rfl) = eId SSet.{u} s :=
      SimplicialEnrichedCollage.interval_hom_ext _ _
    change lift (toUnit (i ⟶[SSet.{u}] j) ≫ SimplicialThickening.pathVertex (i := s) (j := s) _ ≫
        τ.map s s ≫ (diagramHomIso (τ.obj s).obj (τ.obj s).obj).hom) (𝟙 _) ≫
      evalHom (τ.obj s).obj.toEnrichedFunctor (τ.obj s).obj.toEnrichedFunctor i j ≫ eqToHom _ = _
    rw [hi, ← Category.assoc (eId SSet.{u} s), τ.map_id, evalTransport Idx Diagrams Coefficients Jp hs hs i j]
    rw [← Category.assoc (eId SSet.{u} (τ.obj s)), mapIntervalIdentity hs]
    exact evalHom_of_id A.obj i j
  · rw [c.originalCollageYoneda_mixed hK i j]
    change lift (toUnit (i ⟶[SSet.{u}] j) ≫ coherentIntervalPathIso.{u}.hom ≫
        τ.map s t ≫ (diagramHomIso (τ.obj s).obj (τ.obj t).obj).hom) (𝟙 _) ≫
      evalHom (τ.obj s).obj.toEnrichedFunctor (τ.obj t).obj.toEnrichedFunctor i j ≫ eqToHom _ = _
    simp only [← Category.assoc coherentIntervalPathIso.{u}.hom]
    rw [evalTransport Idx Diagrams Coefficients Jp hs ht i j]
    have hp := c.originalInterval_map hK
    change coherentIntervalPathIso.{u}.hom ≫ τ.map s t ≫
      eqToHom (congrArg₂ (fun x y : Dg ↦ x ⟶[SSet.{u}] y) hs ht) = c.originalPoint hK at hp
    have hp' := congrArg (fun f ↦ toUnit (i ⟶[SSet.{u}] j) ≫ f ≫ (diagramHomIso A.obj B.obj).hom) hp
    simp only [Category.assoc] at hp' ⊢
    rw [hp']
    let α : A.obj ⟶ B.obj := c.originalRepresentableTransformation
    have hα := ordinaryHomEquiv_diagramHomIso (F := A.obj) (G := B.obj) α
    change c.originalPoint hK ≫ (diagramHomIso A.obj B.obj).hom = StrictSimplicialDiagrams.homEquiv A.obj B.obj α at hα
    rw [hα]
    exact c.originalMixedEvaluation i j
  · exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
  · rw [c.originalCollageYoneda_target hK i j]
    have hi : SimplicialThickening.pathVertex (i := t) (j := t) (by rfl) = eId SSet.{u} t :=
      SimplicialEnrichedCollage.interval_hom_ext _ _
    change lift (toUnit (i ⟶[SSet.{u}] j) ≫ SimplicialThickening.pathVertex (i := t) (j := t) _ ≫
        τ.map t t ≫ (diagramHomIso (τ.obj t).obj (τ.obj t).obj).hom) (𝟙 _) ≫
      evalHom (τ.obj t).obj.toEnrichedFunctor (τ.obj t).obj.toEnrichedFunctor i j ≫ eqToHom _ = _
    rw [hi, ← Category.assoc (eId SSet.{u} t), τ.map_id, evalTransport Idx Diagrams Coefficients Jp ht ht i j]
    rw [← Category.assoc (eId SSet.{u} (τ.obj t)), mapIntervalIdentity ht]
    exact evalHom_of_id B.obj i j

private theorem originalEvaluatedRepresentableEdge_uncurry_collage :
    uncurry (SSet.yonedaEquiv.symm (c.originalEvaluatedRepresentableEdge hK).edge) =
      ((L.map (simplicialNerveOppositeIso I).hom) ⊗ₘ 𝟙 (Δ[1] : SSet.{u+1})) ≫
        liftCylinder ((N).obj Idx) ≫ L.map (coherentIdentityCollageIso Idx).inv ≫
        liftedNerveMap (D := collapseDomain Idx) (c.originalCollageYoneda hK) := by
  rw [originalEvaluatedRepresentableEdge_uncurry]
  rw [← c.originalCollageEvaluation_eq hK]
  have he := nerveEvaluation_identityCollage Idx Diagrams Coefficients Jp (c.originalInterval hK)
  change _ = (_ ⊗ₘ 𝟙 (Δ[1] : SSet.{u+1})) ≫
    liftCylinder ((N).obj Idx) ≫ L.map (coherentIdentityCollageIso Idx).inv ≫
      liftedNerveMap (D := collapseDomain Idx) (A := ForgetEnrichment SSet.{u} Kcoeff)
        (identityCollageEvaluation Idx Diagrams Coefficients Jp (c.originalInterval hK))
  let d := c.originalNativeRepresentableNerveEdge hK
  have hi := interval_natural_nerve (D := ForgetEnrichment SSet.{u} Dg) d
  change (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ L.map enrichedIntervalNerveIso.{u}.inv ≫
    liftedNerveMap (D := ForgetEnrichment SSet.{u} enrichedCollageInterval.{u})
      (A := ForgetEnrichment SSet.{u} Dg) (SSet.yonedaEquiv d) = d at hi
  rw [he, ← c.originalInterval_nerve hK, hi]
  rw [← Category.assoc ((L.map (simplicialNerveOppositeIso I).hom) ⊗ₘ 𝟙 (Δ[1] : SSet.{u+1})),
    tensorHom_comp_tensorHom]
  have hj : L.map (simplicialNerveOppositeIso I).hom ≫ 𝟙 (L.obj ((N).obj Idx)) =
      L.map (simplicialNerveOppositeIso I).hom := Category.comp_id _
  rw [hj, Category.id_comp d]

/-- The evaluation of the original representable transformation is precisely
the thin Yoneda cone on the actual opposite of the original coherent nerve. -/
theorem originalEvaluatedRepresentableEdge_eq_thinConeArrow :
    SSet.yonedaEquiv.symm (c.originalEvaluatedRepresentableEdge hK).edge =
      c.originalThinYonedaConeArrow hK := by
  apply MonoidalClosed.uncurry_injective
  change uncurry (SSet.yonedaEquiv.symm (c.originalEvaluatedRepresentableEdge hK).edge) =
    uncurry (c.originalThinYonedaConeArrow hK)
  rw [originalThinYonedaConeArrow, uncurry_curry,
    originalThinYonedaCone_uncurried_through_collage, originalEvaluatedRepresentableEdge_uncurry_collage]

end OriginalCollageEvaluation

end

end HigherToposTheory.StrictEnrichedCocone
