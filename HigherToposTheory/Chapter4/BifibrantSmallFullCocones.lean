module

public import HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# Ordinary cocones in small full subcategories of the bifibrant nerve

A cocone of bifibrant objects lifts to the small full simplicial subcategory
on any small set containing the vertices of its nerve. Its legs and diagram
maps are lifted along the fully faithful inclusion. The coherent nerve of
this strict enriched cocone, restricted along the ordinary index nerve,
is exactly the corestriction of the original cocone nerve.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u v w z

noncomputable section

attribute [local instance] CategoryTheory.uliftCategory uliftEnrichment

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

private abbrev liftBifibrant (A : Type (u + 1)) [Category.{u} A] [ModelCategory A] :=
  ULift.{u} (BifibrantObject A)

private def bifibrantOrdinary (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :
    BifibrantObject A ⥤ BifibrantObjectsSimplicial A :=
  let : EnrichedOrdinaryCategory SSet.{u} (liftBifibrant A) :=
    { __ := uliftEnrichment (BifibrantObject A)
      homEquiv := eHomEquiv SSet.{u} (C := BifibrantObject A)
      homEquiv_id X := eHomEquiv_id SSet.{u} X.down
      homEquiv_comp {X Y Z} f g := eHomEquiv_comp SSet.{u}
        (show X.down ⟶ Y.down from f) (show Y.down ⟶ Z.down from g) }
  ULift.upFunctor ⋙ ForgetEnrichment.equivInverse SSet.{u} (liftBifibrant A)

private abbrev liftedOrdinary (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :=
  (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} (liftBifibrant A)).functor

private theorem liftedBifibrantOrdinary_eq :
    liftedBifibrantOrdinary A = bifibrantOrdinary A ⋙ liftedOrdinary A := by
  rfl

private abbrev L := SSet.uliftFunctor.{u + 1, u}

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem liftedStrictDiagramNerve_comp {C : Type u} [Category.{u} C] [SimplicialCategory C]
    (E : EnrichedFunctor SSet.{u} C (BifibrantObjectsSimplicial A)) (F : I ⥤ C) :
    L.map (nerveMap F ≫ ordinaryToSimplicialNerve C) ≫ uliftSimplicialNerveMap E =
      liftedStrictDiagramNerve (F ⋙ underlyingFunctor E ⋙ liftedOrdinary A) ≫
        (modelBifibrantNerveIso A).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport L ((ordinaryChainSimplex (σ.down ⋙ F)).comp SSet.{u} E) =
    enrichedFunctorTransport L (nerveSimplexEquiv (BifibrantObjectsSimplicial A) d
      (ordinaryChainSimplex (σ.down ⋙ F ⋙ underlyingFunctor E ⋙ liftedOrdinary A)))
  rw [ordinaryChainSimplex_comp, nerveSimplexEquiv_transport]
  exact OriginalOrdinaryStrictModelComparison.transport_chain (F ⋙ underlyingFunctor E) σ.down

private abbrev inclusion (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T] :=
  underlyingFunctor (bifibrantSmallFullInclusion T)

private theorem inclusion_map {T : Set ((modelBifibrantNerve A) _⦋0⦌)} [Small.{u} T]
    {X Y : BifibrantSmallFull T} (f : X ⟶ Y) :
    (inclusion T).map f = (show (inclusion T).obj X ⟶ (inclusion T).obj Y from f) := by
  apply (eHomEquiv SSet.{u}).injective
  refine (eHomEquiv_underlyingFunctor_map (bifibrantSmallFullInclusion T) f).trans ?_
  exact Category.comp_id _

private def inclusionFullyFaithful (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T] :
    (inclusion T).FullyFaithful where
  preimage f := f
  map_preimage f := inclusion_map (T := T) f
  preimage_map f := inclusion_map (T := T) f

-- The target can have small Homs without being a small category.
private def rightConeExtension {D : Type v} [Category.{w} D] {F : I ⥤ D} (c : Cocone F) :
    OrdinaryRightCone I ⥤ D :=
  Join.mkFunctor F ((Functor.const _).obj c.pt)
    { app := fun p ↦ c.ι.app p.1
      naturality := fun _ _ f ↦ c.ι.naturality f.1 }

section Lift

variable {C : Type u} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {U : C ⥤ D} (hU : U.FullyFaithful)
  {F : I ⥤ D} (c : Cocone F)
  (x : I → C) (hx : ∀ i, U.obj (x i) = F.obj i)
  (p : C) (hp : U.obj p = c.pt)

private def liftDiagram : I ⥤ C where
  obj := x
  map {i j} f := hU.preimage (eqToHom (hx i) ≫ F.map f ≫ eqToHom (hx j).symm)
  map_id i := hU.map_injective (by simp)
  map_comp f g := hU.map_injective (by simp)

private def liftCocone : Cocone (liftDiagram hU x hx) where
  pt := p
  ι :=
    { app := fun i ↦ hU.preimage (eqToHom (hx i) ≫ c.ι.app i ≫ eqToHom hp.symm)
      naturality := fun i j f ↦ hU.map_injective (by
        simp [liftDiagram, Category.assoc]) }

private theorem liftCocone_extension :
    rightConeExtension (liftCocone hU c x hx p hp) ⋙ U = rightConeExtension c := by
  let hobj : ∀ j, (rightConeExtension (liftCocone hU c x hx p hp) ⋙ U).obj j =
      (rightConeExtension c).obj j := fun j ↦
    match j with
    | .left i => hx i
    | .right _ => hp
  refine CategoryTheory.Functor.ext hobj fun j k f ↦ ?_
  induction f using Join.homInduction with
  | left i j f =>
    exact hU.map_preimage _
  | right i j f =>
    change U.map (𝟙 p) = eqToHom hp ≫ 𝟙 c.pt ≫ eqToHom hp.symm
    simp
  | edge i j =>
    exact hU.map_preimage _

end Lift

private theorem rightConeExtension_mapCocone
    {C : Type v} [Category.{w} C] {D : Type (u + 1)} [Category.{z} D]
    {F : I ⥤ C} (c : Cocone F) (G : C ⥤ D) :
    rightConeExtension (G.mapCocone c) = rightConeExtension c ⋙ G := by
  refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) fun i j f ↦ ?_
  induction f using Join.homInduction with
  | left i j f =>
    change G.map (F.map f) = 𝟙 _ ≫ G.map (F.map f) ≫ 𝟙 _
    simp
  | right i j f =>
    change 𝟙 (G.obj c.pt) = 𝟙 _ ≫ G.map (𝟙 c.pt) ≫ 𝟙 _
    simp
  | edge i j =>
    change G.map (c.ι.app i) = 𝟙 _ ≫ G.map (c.ι.app i) ≫ 𝟙 _
    simp

private theorem liftedCocone_eq {F : I ⥤ BifibrantObject A} (c : Cocone F) :
    bifibrantCoconeNerve c =
      (liftedRightConeIso I).inv ≫
        liftedStrictDiagramNerve (rightConeExtension c ⋙ bifibrantOrdinary A ⋙
          liftedOrdinary A) := by
  unfold bifibrantCoconeNerve strictCoconeNerve
  change (liftedRightConeIso I).inv ≫
    liftedStrictDiagramNerve (rightConeExtension ((liftedBifibrantOrdinary A).mapCocone c)) = _
  rw [rightConeExtension_mapCocone, liftedBifibrantOrdinary_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryRightConeExtension_vertex {F : I ⥤ BifibrantObject A} (c : Cocone F)
    (j : OrdinaryRightCone I) :
    modelBifibrantVertexObject ((bifibrantCoconeNerve c).app (op ⦋0⦌)
      ((liftedRightConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))) =
      (bifibrantOrdinary A).obj ((rightConeExtension c).obj j) := by
  rw [liftedCocone_eq]
  change simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)
      ((modelBifibrantNerveIso A).hom.app (op ⦋0⦌)
        ((liftedStrictDiagramNerve (rightConeExtension c ⋙ bifibrantOrdinary A ⋙
          liftedOrdinary A)).app (op ⦋0⦌)
          ((liftedRightConeIso I).inv.app (op ⦋0⦌) ((liftedRightConeIso I).hom.app (op ⦋0⦌)
            (ULift.up (nerveEquiv.symm j)))))) = _
  rw [Iso.hom_inv_id_app_apply]
  change simplicialNerveVertexEquiv (BifibrantObjectsSimplicial A)
    ((simplicialNerveEnrichmentULiftIso.{u,u + 1} (BifibrantObjectsSimplicial A)).hom.app _ _) = _
  rw [simplicialNerveEnrichmentULiftIso_vertex, coherentNerveVertexEquiv_eval,
    liftedStrictDiagramNerve_vertex]
  rfl

section SmallFull

variable {F : I ⥤ BifibrantObject A} (c : Cocone F)
  (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
  (hT : Set.range ((bifibrantCoconeNerve c).app (op ⦋0⦌)) ⊆ T)

private def coconeVertex (j : OrdinaryRightCone I) : (modelBifibrantNerve A) _⦋0⦌ :=
  (bifibrantCoconeNerve c).app (op ⦋0⦌)
    ((liftedRightConeIso I).hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm j)))

private def smallFullCoconeObject (j : OrdinaryRightCone I) : BifibrantSmallFull T :=
  equivShrink T ⟨coconeVertex c j, hT ⟨_, rfl⟩⟩

private theorem inclusion_smallFullCoconeObject (j : OrdinaryRightCone I) :
    (inclusion T).obj (smallFullCoconeObject c T hT j) =
      (bifibrantOrdinary A).obj ((rightConeExtension c).obj j) := by
  change modelBifibrantVertexObject ((equivShrink T).symm
    (equivShrink T ⟨coconeVertex c j, hT ⟨_, rfl⟩⟩)).1 = _
  rw [Equiv.symm_apply_apply]
  exact ordinaryRightConeExtension_vertex c j

/-- The original diagram of a bifibrant cocone, lifted through the full
simplicial inclusion on its vertices. -/
def bifibrantSmallFullCoconeDiagram : I ⥤ BifibrantSmallFull T :=
  liftDiagram (F := F ⋙ bifibrantOrdinary A) (inclusionFullyFaithful T)
    (fun i ↦ smallFullCoconeObject c T hT (.left i))
    (fun i ↦ inclusion_smallFullCoconeObject c T hT (.left i))

/-- The original bifibrant cocone lifted to the small full simplicial
subcategory. Its legs are the preimages of the original legs under inclusion. -/
def bifibrantSmallFullCocone : Cocone (bifibrantSmallFullCoconeDiagram c T hT) :=
  liftCocone (inclusionFullyFaithful T) ((bifibrantOrdinary A).mapCocone c)
    (fun i ↦ smallFullCoconeObject c T hT (.left i))
    (fun i ↦ inclusion_smallFullCoconeObject c T hT (.left i))
    (smallFullCoconeObject c T hT (.right ⟨0⟩))
    (inclusion_smallFullCoconeObject c T hT (.right ⟨0⟩))

private theorem smallFullCocone_extension :
    ordinaryRightConeExtension (bifibrantSmallFullCocone c T hT) ⋙ inclusion T =
      rightConeExtension c ⋙ bifibrantOrdinary A :=
  (liftCocone_extension _ _ _ _ _ _).trans (rightConeExtension_mapCocone c _)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted nerve of the strict enriched cocone, on the ordinary nerve of
the original index, is the actual cocone after inclusion. -/
@[reassoc]
theorem bifibrantSmallFullCocone_nerve_comp :
    (uliftRightConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCocone (bifibrantSmallFullCocone c T hT)).nerve) ≫
      bifibrantSmallFullNerveMap T = bifibrantCoconeNerve c := by
  rw [ordinaryStrictCocone_nerve, Functor.map_comp, Category.assoc,
    bifibrantSmallFullNerveMap, liftedStrictDiagramNerve_comp_assoc,
    Iso.hom_inv_id, Category.comp_id, ← Functor.assoc,
    smallFullCocone_extension c T hT, liftedCocone_eq]
  simp only [liftedRightConeIso, Iso.trans_inv, Functor.mapIso_inv, uliftRightConeIso,
    Category.assoc, Functor.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A supplied corestriction is the lifted strict enriched cocone on the
ordinary nerve of the index, under the small-full nerve identification. -/
theorem bifibrantSmallFullCocone_nerve_eq_corestriction
    (q' : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (fullSubcategory (modelBifibrantNerve A)
        (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T) : SSet.{u + 1}))
    (hq' : q' ≫ (fullSubcategory (modelBifibrantNerve A)
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)).ι = bifibrantCoconeNerve c) :
    (uliftRightConeIso (nerve I)).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫
        (ordinaryStrictCocone (bifibrantSmallFullCocone c T hT)).nerve) ≫
      (bifibrantSmallFullNerveIso T).hom = q' := by
  apply (cancel_mono (fullSubcategory (modelBifibrantNerve A)
    (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ T)).ι).1
  simpa only [Category.assoc, bifibrantSmallFullNerveIso_hom_ι, hq'] using
    bifibrantSmallFullCocone_nerve_comp c T hT

end SmallFull

end

end HigherToposTheory
