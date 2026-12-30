module

public import HigherToposTheory.Chapter7.BoundedHypercoverColimit
public import HigherToposTheory.Chapter7.CompletedHypercoverProjection
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter3.EnrichedModel.MappingCylinderSimplicial
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# The coherent cocone of original hypercover colimits

The original colimit legs form an enriched transformation after Ex∞.
Its coherent nerve gives a homotopy from the completed original
presheaves to the constant presheaves of their colimit spaces.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisLocalizedComparison

noncomputable section

universe u

open EnrichedFunctorCategory CWSpacesModelEquivalence

private theorem kanPost {A B D : KanCat.{u}} (p : B ⟶ D) :
    eHomWhiskerLeft SSet.{u} A p = (ihom A.obj).map p.hom := by
  unfold eHomWhiskerLeft
  rw [show eHomEquiv SSet.{u} p = curry' p.hom from by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n x
    rfl]
  rw [show eComp SSet.{u} A B D = MonoidalClosed.comp A.obj B.obj D.obj from
    eComp_sSet_eq_monoidalClosed_comp _ _ _]
  change (ρ_ ((ihom A.obj).obj B.obj)).inv ≫ _ ◁ curry' p.hom ≫
    MonoidalClosed.comp A.obj B.obj D.obj = _
  rw [whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc]

private theorem kanPre {A B D : KanCat.{u}} (p : A ⟶ B) :
    eHomWhiskerRight SSet.{u} p D = (pre p.hom).app D.obj := by
  unfold eHomWhiskerRight
  rw [show eHomEquiv SSet.{u} p = curry' p.hom from by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n x
    rfl]
  rw [show eComp SSet.{u} A B D = MonoidalClosed.comp A.obj B.obj D.obj from
    eComp_sSet_eq_monoidalClosed_comp _ _ _]
  change (λ_ ((ihom B.obj).obj D.obj)).inv ≫ curry' p.hom ▷ _ ≫
    MonoidalClosed.comp A.obj B.obj D.obj = _
  rw [curry'_whiskerRight_comp, Iso.inv_hom_id_assoc]

/-- A square of uncurried actions gives a natural transformation over every enriched Hom. -/
private def ofActionSquare {I : Type*} [EnrichedCategory SSet.{u} I]
    {F G : EnrichedFunctor SSet.{u} I KanCat.{u}} (p : ∀ a, F.obj a ⟶ G.obj a)
    (hp : ∀ a b, uncurry (F.map a b) ≫ (p b).hom =
      (p a).hom ▷ _ ≫ uncurry (G.map a b)) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) F G :=
  homEquiv _ _ <| homOfComponents
    (fun a ↦ ForgetEnrichment.homOf _ (eHomEquiv SSet.{u} (p a))) fun a b ↦ by
  change F.map a b ≫ eHomWhiskerLeft SSet.{u} (F.obj a) (p b) =
    G.map a b ≫ eHomWhiskerRight SSet.{u} (p a) (G.obj b)
  apply uncurry_injective
  rw [kanPost, kanPre]
  let f : (a ⟶[SSet.{u}] b) ⟶ (ihom (F.obj a).obj).obj (F.obj b).obj := F.map a b
  let g : (a ⟶[SSet.{u}] b) ⟶ (ihom (G.obj a).obj).obj (G.obj b).obj := G.map a b
  exact (uncurry_natural_right f (p b).hom).trans
    ((hp a b).trans (uncurry_pre_app (G.obj b).obj g (p a).hom).symm)

variable {I : Type (u + 1)} [EnrichedCategory SSet.{u} I]

private abbrev liftS := SSet.uliftFunctor.{u + 1, u}
private abbrev A (I : Type (u + 1)) [EnrichedCategory SSet.{u} I] :=
  simplicialEnrichmentULift.{u, u + 1} I

private abbrev idRaw (I : Type (u + 1)) [EnrichedCategory SSet.{u} I] :=
  EnrichedFunctor.id SSet.{u} I

private abbrev collage (I : Type (u + 1)) [EnrichedCategory SSet.{u} I] :=
  SimplicialEnrichedCollage (𝟙 (A I))

private abbrev liftCylinder (I : Type (u + 1)) [EnrichedCategory SSet.{u} I] :=
  TransportEnrichment liftS.{u} (EnrichedMappingCylinder (idRaw I))

set_option backward.isDefEq.respectTransparency false in
/-- The lifted identity cylinder has the same forward Hom blocks as the Book identity collage. -/
private def collageToLiftCylinder : EnrichedFunctor SSet.{u + 1} (collage I) (liftCylinder I) where
  obj
    | .inl a => EnrichedMappingCylinder.source (idRaw I) a
    | .inr a => EnrichedMappingCylinder.target (idRaw I) a
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | .inr _, .inr _ => 𝟙 _
  map_id := by
    rintro (a | a) <;> exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try solve
      | apply SSet.hom_ext
        intro n
        apply ConcreteCategory.hom_ext
        rintro ⟨f, g⟩
        first
          | exact ((show (SimplicialEnrichedCollage.empty : SSet.{u + 1}).obj n from f).property).elim
          | exact ((show (SimplicialEnrichedCollage.empty : SSet.{u + 1}).obj n from g).property).elim
    all_goals erw [id_tensorHom_id, Category.comp_id]

private theorem collageToLiftCylinder_source :
    (SimplicialEnrichedCollage.sourceInclusion (𝟙 (A I))).comp SSet.{u + 1}
      collageToLiftCylinder =
      enrichedFunctorTransport liftS.{u} (EnrichedMappingCylinder.sourceInclusion (idRaw I)) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom rfl = eqToHom rfl ≫ liftS.{u}.map (𝟙 _)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (liftS.{u}.map_id _).symm

private theorem collageToLiftCylinder_target :
    (SimplicialEnrichedCollage.targetInclusion (𝟙 (A I))).comp SSet.{u + 1}
      collageToLiftCylinder =
      enrichedFunctorTransport liftS.{u} (EnrichedMappingCylinder.targetInclusion (idRaw I)) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom rfl = eqToHom rfl ≫ liftS.{u}.map (𝟙 _)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (liftS.{u}.map_id _).symm

variable {F G : EnrichedFunctor SSet.{u} I KanCat.{u}}

set_option backward.isDefEq.respectTransparency false

private def cylinderDesc (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    simplicialCollage (𝟙 (A I)) ⟶ A.{u} KanCat.{u} := by
  change EnrichedFunctor SSet.{u + 1} (collage I) (TransportEnrichment liftS.{u} KanCat.{u})
  exact (collageToLiftCylinder (I := I)).comp SSet.{u + 1}
    (enrichedFunctorTransport liftS.{u} (EnrichedMappingCylinder.desc (idRaw I) (T := G) η))

private abbrev nerveIso (I : Type (u + 1)) [EnrichedCategory SSet.{u} I] :=
  simplicialNerveEnrichmentULiftIso.{u, u + 1} (ForgetEnrichment SSet.{u} I)

/-- The actual coherent natural transformation on the nerve of the original enrichment. -/
private def coherentTransformation (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SimplicialNerve (ForgetEnrichment SSet.{u} I) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (nerveIso I).inv ▷ _ ≫ coherentCollageCylinder (𝟙 (A I)) ≫
    simplicialNerveFunctor.map (cylinderDesc η) ≫ (nerveIso.{u} KanCat.{u}).hom

private theorem cylinderDesc_source (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SimplicialEnrichedCollage.sourceInclusion (𝟙 (A I)) ≫ cylinderDesc η =
      simplicialEnrichmentULiftMap.{u, u + 1} I F := by
  let i := SimplicialEnrichedCollage.sourceInclusion (𝟙 (A I))
  let k := collageToLiftCylinder (I := I)
  let d := EnrichedMappingCylinder.desc (idRaw I) (T := G) η
  change i.comp SSet.{u + 1} (k.comp _ (enrichedFunctorTransport liftS.{u} d)) = _
  calc
    _ = (i.comp SSet.{u + 1} k).comp _ (enrichedFunctorTransport liftS.{u} d) :=
      (EnrichedFunctor.comp_assoc i k (enrichedFunctorTransport liftS.{u} d)).symm
    _ = enrichedFunctorTransport liftS.{u}
        ((EnrichedMappingCylinder.sourceInclusion (idRaw I)).comp _ d) := by
      rw [show i.comp SSet.{u + 1} k = _ from collageToLiftCylinder_source]
      exact (enrichedFunctorTransport_comp liftS.{u} _ d).symm
    _ = _ := congrArg (enrichedFunctorTransport liftS.{u})
      (EnrichedMappingCylinder.sourceInclusion_comp_desc (idRaw I) η)

private theorem cylinderDesc_target (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SimplicialEnrichedCollage.targetInclusion (𝟙 (A I)) ≫ cylinderDesc η =
      simplicialEnrichmentULiftMap.{u, u + 1} I G := by
  let i := SimplicialEnrichedCollage.targetInclusion (𝟙 (A I))
  let k := collageToLiftCylinder (I := I)
  let d := EnrichedMappingCylinder.desc (idRaw I) (T := G) η
  change i.comp SSet.{u + 1} (k.comp _ (enrichedFunctorTransport liftS.{u} d)) = _
  calc
    _ = (i.comp SSet.{u + 1} k).comp _ (enrichedFunctorTransport liftS.{u} d) :=
      (EnrichedFunctor.comp_assoc i k (enrichedFunctorTransport liftS.{u} d)).symm
    _ = enrichedFunctorTransport liftS.{u}
        ((EnrichedMappingCylinder.targetInclusion (idRaw I)).comp _ d) := by
      rw [show i.comp SSet.{u + 1} k = _ from collageToLiftCylinder_target]
      exact (enrichedFunctorTransport_comp liftS.{u} _ d).symm
    _ = _ := congrArg (enrichedFunctorTransport liftS.{u})
      (EnrichedMappingCylinder.targetInclusion_comp_desc (idRaw I) η)

private theorem coherentTransformation_source (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SSet.ι₀ ≫ coherentTransformation η = simplicialNerveMapOfEnrichedFunctor.{u, u + 1} I F := by
  unfold coherentTransformation
  rw [SSet.ι₀_comp_assoc]
  erw [show (SSet.ι₀ : simplicialNerveFunctor.obj (A I) ⟶ _) = coherentCylinderEndpoint _ 0 from rfl]
  have h := coherentCollageCylinder_source (𝟙 (A I))
  erw [← Category.assoc (coherentCylinderEndpoint _ 0), h,
    ← Functor.map_comp_assoc, cylinderDesc_source,
    simplicialNerveEnrichmentULiftIso_naturality, Iso.inv_hom_id_assoc]

private theorem coherentTransformation_target (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SSet.ι₁ ≫ coherentTransformation η = simplicialNerveMapOfEnrichedFunctor.{u, u + 1} I G := by
  unfold coherentTransformation
  rw [SSet.ι₁_comp_assoc]
  erw [show (SSet.ι₁ : simplicialNerveFunctor.obj (A I) ⟶ _) = coherentCylinderEndpoint _ 1 from rfl]
  have h := coherentCollageCylinder_target (𝟙 (A I))
  erw [← Category.assoc (coherentCylinderEndpoint _ 1), h,
    simplicialNerveFunctor.map_id, Category.id_comp, ← Functor.map_comp_assoc, cylinderDesc_target,
    simplicialNerveEnrichmentULiftIso_naturality, Iso.inv_hom_id_assoc]

/-- The component in the lifted chart is the original component transported by the
actual unit comparison for the lifted enrichment. -/
private theorem liftedComponent (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) (a : I) :
    SimplicialEnrichedCollage.mixedEdge (𝟙 (A I)) a ≫
      (cylinderDesc η).map (SimplicialEnrichedCollage.source (𝟙 (A I)) a)
        (SimplicialEnrichedCollage.target (𝟙 (A I)) a) =
      Functor.LaxMonoidal.ε liftS.{u} ≫ liftS.{u}.map (η.app a) := by
  let d := EnrichedMappingCylinder.desc (idRaw I) (T := G) η
  change (Functor.LaxMonoidal.ε liftS.{u} ≫ liftS.{u}.map (eId SSet.{u} a)) ≫
    (𝟙 _ ≫ liftS.{u}.map (d.map
      (EnrichedMappingCylinder.source (idRaw I) a)
      (EnrichedMappingCylinder.target (idRaw I) a))) = _
  rw [Category.id_comp, Category.assoc, ← liftS.{u}.map_comp]
  exact congrArg (fun p ↦ Functor.LaxMonoidal.ε liftS.{u} ≫ liftS.{u}.map p)
    (EnrichedMappingCylinder.bridge_desc (idRaw I) η a)

end

end HigherToposTheory.HoyoisLocalizedComparison

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory HypercoverColimit DerivedHypercoverColimit
open HypercoverExInfinity CoherentHypercoverIndex HypercoverIndex
open LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence
open SliceClassification (homotopyPrecomp)

noncomputable section

universe u v

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] diagramSimplicialEnrichment prodEnrichment
attribute [local instance 4000] StrictDiagram.kanEnriched
set_option backward.isDefEq.respectTransparency false

local notation "H" => ObjectClass.split J X

/-- The coherent constant presheaf on the original site. -/
public def testPresheaf (C : Type u) [SmallCategory C] : spaces.{u} ⟶ presheaves (nerve C) :=
  FilteredDiagonalBaseChange.diagonalFunctor
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op) spaces.{u}

private abbrev ConeInput (J : GrothendieckTopology C) (X : C) :=
  EnrichedProd (Index (ObjectClass.split J X)) (presheafIndex C)

private def strictDiagramInput : EnrichedFunctor SSet.{u} (ConeInput J X) (AllStrict C) :=
  (prodFst SSet.{u} (Index H) (presheafIndex C)).comp _ strictDiagramProjection

private def coneSiteInput : EnrichedFunctor SSet.{u} (ConeInput J X) (presheafIndex C) where
  obj p := p.2
  map _ _ := prod.snd
  map_id _ := prod.lift_snd _ _
  map_comp p q r := prodComp_snd p q r

private abbrev coneFirst (p q : ConeInput J X) :=
  (prodFst SSet.{u} (Index H) (presheafIndex C)).map p q

private def coneEvaluation : EnrichedFunctor SSet.{u} (ConeInput J X) SSet.{u} :=
  (prodPair (strictDiagramInput (J := J) (X := X)) coneSiteInput).comp SSet.{u}
    (strictEvaluation (C := C))

private def coneApex : EnrichedFunctor SSet.{u} (ConeInput J X) SSet.{u} :=
  (prodFst SSet.{u} (Index H) (presheafIndex C)).comp _ strictColimit

private abbrev coneLeg (p : ConeInput J X) :=
  colimit.ι p.1.obj.left (show Cᵒᵖ from p.2)

private theorem coneEvaluation_map_app (p q : ConeInput J X) (n : SimplexCategoryᵒᵖ)
    (r : (p ⟶[SSet.{u}] q).obj n) :
    (coneEvaluation.map p q).app n r =
      compAt ((toHomSimplex ((HypercoverIndex.inclusion p.1 q.1).app n
        ((coneFirst p q).app n r))).app p.2)
        (((presheafObj C q.1.obj.left).map p.2 q.2).app n ((coneSiteInput.map p q).app n r)) := by
  let L := prodPair (strictDiagramInput (J := J) (X := X)) coneSiteInput
  let α := L.comp SSet.{u} (prodFst SSet.{u} (AllStrict C) (presheafIndex C))
  let β := L.comp SSet.{u} (siteProjection (C := C))
  change ((evaluate (presheafIndex C)
    (⊤ : ObjectProperty (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}))
    (⊤ : ObjectProperty SSet.{u}) (fun _ _ ↦ trivial) α β).map p q).app n r = _
  have hα : α.map p q = strictDiagramInput.map p q :=
    prod.lift_fst (strictDiagramInput.map p q) (coneSiteInput.map p q)
  have hβ : β.map p q = coneSiteInput.map p q :=
    prod.lift_snd (strictDiagramInput.map p q) (coneSiteInput.map p q)
  rw [evaluate_map_app, hα, hβ]
  change compAt
    ((((presheafToStrict C).map p.1.obj.left q.1.obj.left ≫
        diagramEnrichedHomProjection _ _ p.2).app n
          ((HypercoverIndex.inclusion p.1 q.1).app n ((coneFirst p q).app n r))))
    (((presheafObj C q.1.obj.left).map p.2 q.2).app n ((coneSiteInput.map p q).app n r)) = _
  unfold presheafToStrict
  rw [Category.assoc, ← diagramHomIso_hom_app, Iso.inv_hom_id_assoc]
  rfl

private theorem strictLegSquare (p q : ConeInput J X) :
    uncurry (coneEvaluation.map p q) ≫ coneLeg q =
      coneLeg p ▷ (p ⟶[SSet.{u}] q) ≫ uncurry (coneApex.map p q) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, r⟩
  change (coneLeg q).app n (((coneEvaluation.map p q).app n r).app n (𝟙 n) x) =
    ((coneApex.map p q).app n r).app n (𝟙 n) ((coneLeg p).app n x)
  rw [coneEvaluation_map_app]
  let a := (HypercoverIndex.inclusion p.1 q.1).app n ((coneFirst p q).app n r)
  let i := (show Cᵒᵖ from p.2)
  let j := (show Cᵒᵖ from q.2)
  let g : i ⟶ j := (coneSiteInput.map p q).app n r
  have he := colimitMappingMap_restrict n a i
  let t := SSet.stdSimplex.objEquiv.{u}.symm (𝟙 n.unop)
  have h := congrArg (fun k : p.1.obj.left.obj i ⊗ SSet.stdSimplex.obj n.unop ⟶
    colimit q.1.obj.left ↦ k.app n (x, t)) he
  have hn := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((colimit.cocone q.1.obj.left).ι.naturality g) n)
    ((a.app i).app n (x, t))
  exact hn.trans h.symm

private def completedConeEvaluation :
    EnrichedFunctor SSet.{u} (Completed.{u} (ConeInput J X)) KanCat.{u} :=
  (enrichedFunctorTransport exInfinity coneEvaluation).comp _ kanCompletion

private def completedConeApex :
    EnrichedFunctor SSet.{u} (Completed.{u} (ConeInput J X)) KanCat.{u} :=
  (enrichedFunctorTransport exInfinity coneApex).comp _ kanCompletion

private def completedConeLegs :
    GradedNatTrans (𝟙_ (Center SSet.{u}))
      (completedConeEvaluation (J := J) (X := X)) completedConeApex :=
  HoyoisLocalizedComparison.ofActionSquare
    (fun p ↦ ObjectProperty.homMk (exInfinity.map (coneLeg p))) fun p q ↦ by
  change uncurry (exInfinity.map (coneEvaluation.map p q) ≫ enrichedExpComparison _ _ _) ≫
      exInfinity.map (coneLeg q) =
    exInfinity.map (coneLeg p) ▷ _ ≫
      uncurry (exInfinity.map (coneApex.map p q) ≫ enrichedExpComparison _ _ _)
  rw [uncurry_map_enrichedExpComparison, uncurry_map_enrichedExpComparison,
    Category.assoc, ← Functor.map_comp, strictLegSquare, Functor.map_comp]
  erw [Functor.LaxMonoidal.μ_natural_left_assoc]
  rfl

private theorem mergeMaps_natural_left {M P Q P' : SSet.{u}}
    (f : M ⟶ exInfinity.obj P) (g : M ⟶ exInfinity.obj Q) (h : P ⟶ P') :
    mergeMaps f g ≫ exInfinity.map (prod.lift (prod.fst ≫ h) prod.snd) =
      mergeMaps (f ≫ exInfinity.map h) g := by
  apply (cancel_mono (prodComparison exInfinity P' Q)).1
  apply prod.hom_ext
  · rw [Category.assoc, prodComparison_fst, Category.assoc, ← Functor.map_comp,
      prod.lift_fst, Functor.map_comp, mergeMaps_fst_assoc, Category.assoc,
      prodComparison_fst, mergeMaps_fst]
  · rw [Category.assoc, prodComparison_snd, Category.assoc, ← Functor.map_comp,
      prod.lift_snd, mergeMaps_snd, Category.assoc, prodComparison_snd, mergeMaps_snd]

private abbrev siteNerve (C : Type u) [SmallCategory C] :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)

private abbrev indexNerve := SimplicialNerve (KanIndex H)

private def pairConeInput :
    siteNerve C ⊗ indexNerve (J := J) (X := X) ⟶
      SimplicialNerve (ForgetEnrichment SSet.{u} (Completed.{u} (ConeInput J X))) where
  app n := ↾fun p ↦ pairCompleted p.2
    (((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n p.1.down).comp _ HypercoverExInfinity.unit)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨β, α⟩
    let τ := SimplicialThickening.functor θ.unop.toOrderHom.uliftMap
    change pairCompleted (τ.comp _ α)
        (((nerveToDiscreteSimplicialNerve Cᵒᵖ).app m ((nerve Cᵒᵖ).map θ β.down)).comp _
          HypercoverExInfinity.unit) =
      τ.comp _ (pairCompleted α
        (((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down).comp _ HypercoverExInfinity.unit))
    have hb := ConcreteCategory.congr_hom ((nerveToDiscreteSimplicialNerve Cᵒᵖ).naturality θ) β.down
    change (nerveToDiscreteSimplicialNerve Cᵒᵖ).app m ((nerve Cᵒᵖ).map θ β.down) =
      τ.comp _ ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down) at hb
    rw [hb, EnrichedFunctor.comp_assoc]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp only [EnrichedFunctor.comp, pairCompleted, mergeMaps, eqToHom_refl,
      Category.comp_id]
    rw [← prod.comp_lift, Category.assoc]

/-- A coherent cylinder of cocones over all completed refinement families of the
original split hypercovers. -/
public def completedColimitEvaluationCylinder :
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ) ⊗ SimplicialNerve (KanIndex H)) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  pairConeInput ▷ _ ≫ HoyoisLocalizedComparison.coherentTransformation completedConeLegs

set_option maxHeartbeats 1000000 in
public theorem completedColimitEvaluationCylinder_source :
    SSet.ι₀ ≫ completedColimitEvaluationCylinder (J := J) (X := X) =
      completedProjectionEvaluation := by
  rw [completedColimitEvaluationCylinder, SSet.ι₀_comp_assoc,
    HoyoisLocalizedComparison.coherentTransformation_source]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨β, α⟩
  let β₀ := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down
  change (pairCompleted α (β₀.comp SSet.{u} HypercoverExInfinity.unit)).comp SSet.{u}
    completedConeEvaluation = completedEvaluation α β₀
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  let ax : Index H := α.obj x
  let ay : Index H := α.obj y
  let bx : presheafIndex C := β₀.obj x
  let by' : presheafIndex C := β₀.obj y
  let p : EvaluationInput C := ((strictDiagramProjection (C := C) (J := J) (X := X)).obj ax, bx)
  let q : EvaluationInput C := ((strictDiagramProjection (C := C) (J := J) (X := X)).obj ay, by')
  let f : (x ⟶[SSet.{u}] y) ⟶ exInfinity.obj (ax ⟶[SSet.{u}] ay) := α.map x y
  let g : (x ⟶[SSet.{u}] y) ⟶ exInfinity.obj (bx ⟶[SSet.{u}] by') :=
    β₀.map x y ≫ HypercoverExInfinity.unit.map bx by'
  let h := (strictDiagramProjection (C := C) (J := J) (X := X)).map ax ay
  let k := exInfinity.map (strictEvaluation.map p q) ≫
    kanCompletion.{u}.map ((strictEvaluation (C := C)).obj p) ((strictEvaluation (C := C)).obj q)
  change mergeMaps f g ≫ exInfinity.map
      (prod.lift (prod.fst ≫ h) prod.snd ≫ strictEvaluation.map p q) ≫
        kanCompletion.{u}.map ((strictEvaluation (C := C)).obj p) ((strictEvaluation (C := C)).obj q) =
    mergeMaps (f ≫ exInfinity.map h) g ≫ k
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (mergeMaps f g)]
  exact congrArg (fun m ↦ m ≫ k) (mergeMaps_natural_left f g h)

public theorem completedColimitEvaluationCylinder_target :
    SSet.ι₁ ≫ completedColimitEvaluationCylinder (J := J) (X := X) =
      CartesianMonoidalCategory.snd _ _ ≫ toSpaces := by
  rw [completedColimitEvaluationCylinder, SSet.ι₁_comp_assoc,
    HoyoisLocalizedComparison.coherentTransformation_target]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨β, α⟩
  let β₀ := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down
  change (pairCompleted α (β₀.comp SSet.{u} HypercoverExInfinity.unit)).comp SSet.{u}
    completedConeApex = α.comp SSet.{u} toKan
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [completedConeApex, coneApex, toKan, pairCompleted, EnrichedFunctor.comp,
    enrichedFunctorTransport, eqToHom_refl, Category.comp_id, Category.assoc, Functor.map_comp]
  exact mergeMaps_fst_assoc _ _ _

/-- The coherent unit candidate with exactly the projected presheaves and
constant strict colimit stages as its endpoints. -/
public def completedColimitHomotopy :
    SSet.Homotopy (completedPresheafProjection (J := J) (X := X))
      (toSpaces ≫ testPresheaf C) := by
  let i := (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv
  let I := indexNerve (J := J) (X := X)
  let cylinder := completedColimitEvaluationCylinder (J := J) (X := X)
  have face₀ :
      SSet.ι₀ ≫ curry ((α_ (siteNerve C) I Δ[1]).inv ≫ cylinder) =
        curry (completedProjectionEvaluation (J := J) (X := X)) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← Category.assoc, ← completedColimitEvaluationCylinder_source]
    rfl
  have face₁ :
      SSet.ι₁ ≫ curry ((α_ (siteNerve C) I Δ[1]).inv ≫ cylinder) =
        toSpaces ≫ FilteredDiagonalBaseChange.diagonalFunctor (siteNerve C) spaces.{u} := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
      show _ ◁ SSet.ι₁ ≫ (α_ (siteNerve C) I Δ[1]).inv = SSet.ι₁ from rfl,
      completedColimitEvaluationCylinder_target, uncurry_natural_left,
      FilteredDiagonalBaseChange.diagonalFunctor, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
  refine simplicialHomotopyOfCylinder
    (curry ((α_ (siteNerve C) I Δ[1]).inv ≫ cylinder) ≫ (pre i).app spaces.{u}) ?_ ?_
  · rw [← Category.assoc, face₀]
    rfl
  · rw [← Category.assoc, face₁, Category.assoc,
      FilteredDiagonalBaseChange.diagonalFunctor_comp_pre]
    rfl

/-- Restriction of the actual cocone homotopy to the lifted bounded index. -/
public def boundedCompletedColimitHomotopy (J : GrothendieckTopology C) (X : C) :
    SSet.Homotopy
      (HypercoverInitiality.smallInclusion (ObjectClass.split J X) ≫ completedPresheafProjection)
      (HypercoverInitiality.boundedToSpaces J X ≫ testPresheaf C) :=
  homotopyPrecomp (HypercoverInitiality.smallInclusion (ObjectClass.split J X)) completedColimitHomotopy

end

end HigherToposTheory.HoyoisTestSpaceNaturality
