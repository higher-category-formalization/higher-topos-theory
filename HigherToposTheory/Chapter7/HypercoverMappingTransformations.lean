module

public import HigherToposTheory.Chapter7.HypercoverMappingSpaces
public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.MappingCylinderSimplicial
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
import HigherToposTheory.Chapter3.EnrichedTransformationHomotopy
import all HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import HigherToposTheory.Chapter1.SpacesComponents

/-!
# Mapping transformations on the completed hypercover index

Postcomposition by a coefficient map and precomposition by the augmentation
are graded transformations of the actual enriched mapping diagrams. The Book
identity collage turns these into coherent comparison cylinders on their nerves.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisLocalizedComparison

noncomputable section

universe u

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
def coherentTransformation (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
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

theorem coherentTransformation_source (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
    SSet.ι₀ ≫ coherentTransformation η = simplicialNerveMapOfEnrichedFunctor.{u, u + 1} I F := by
  unfold coherentTransformation
  rw [SSet.ι₀_comp_assoc]
  erw [show (SSet.ι₀ : simplicialNerveFunctor.obj (A I) ⟶ _) = coherentCylinderEndpoint _ 0 from rfl]
  have h := coherentCollageCylinder_source (𝟙 (A I))
  erw [← Category.assoc (coherentCylinderEndpoint _ 0), h,
    ← Functor.map_comp_assoc, cylinderDesc_source,
    simplicialNerveEnrichmentULiftIso_naturality, Iso.inv_hom_id_assoc]

theorem coherentTransformation_target (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) :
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

private abbrev liftedVertical (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) (a : I) :=
  (coherentCollageBridge (𝟙 (A I)) a).map (cylinderDesc η)

private theorem coherentTransformation_vertical (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) (a : I) :
    lift (SSet.const ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} I)).symm a))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ coherentTransformation η =
      (liftedVertical η a).val ≫ (nerveIso.{u} KanCat.{u}).hom := by
  unfold coherentTransformation
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have hv := simplicialNerveEnrichmentULiftIso_ofObjects.{u, u + 1}
    (ForgetEnrichment SSet.{u} I) a
  have hx : (nerveIso I).inv.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} I)).symm a) =
      (coherentNerveVertexEquiv (A I)).symm a := by
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveIso I).hom_inv_id (op ⦋0⦌)) _
  erw [hx, ← Category.assoc, coherentCollageCylinder_vertical]
  rfl

private theorem liftedVertical_point (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G) (a : I) :
    coherentNerveEdgeEquiv (C := A.{u} KanCat.{u}) (F.obj a) (G.obj a) (liftedVertical η a) =
      ULift.up (SSet.unitHomEquiv _ (η.app a)) := by
  refine (coherentNerveEdgeEquiv_naturality (cylinderDesc η)
    (coherentCollageBridge (𝟙 (A I)) a)).trans ?_
  rw [coherentNerveEdgeEquiv_coherentCollageBridge]
  rw [← unitHomEquiv_comp]
  exact (congrArg (SSet.unitHomEquiv _) (liftedComponent η a)).trans rfl

private theorem kanPoint_eq_functionSpaceVertex {B D : KanCat.{u}} (p : B ⟶ D) :
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u} p) = functionSpaceVertexEquiv B.obj D.obj p.hom := by
  have h : eHomEquiv SSet.{u} p = curry' p.hom := by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n x
    rfl
  rw [h]
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

private theorem kanPoint_comp {A B D : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    (eComp SSet.{u} A B D).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f), SSet.unitHomEquiv _ (eHomEquiv SSet.{u} g)) =
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (f ≫ g)) :=
  (congrArg (fun p ↦ SSet.unitHomEquiv _ p) (eHomEquiv_comp SSet.{u} f g)).symm

private theorem liftedComponent_invertible {B D : KanCat.{u}} (p : B ⟶ D)
    (hp : simplicialGeometricWeakEquivalences p.hom) :
    IsHomotopyInvertible (D := A.{u} KanCat.{u}) (x := B) (y := D)
      (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} p))) := by
  obtain ⟨q, h₁, h₂⟩ := hasSimplicialHomotopyInverse_of_isIso_homMk p
    (isIso_homMk_spacesEdgeOfHom_of_weakEquivalence p hp)
  obtain ⟨e₁⟩ := (nonempty_edge_iff_homotopy _ _).2 h₁
  obtain ⟨e₂⟩ := (nonempty_edge_iff_homotopy _ _).2 h₂
  let q' : D ⟶ B := ObjectProperty.homMk q
  refine ⟨ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} q')), ⟨?_⟩, ⟨?_⟩⟩
  · change Edge (X := liftS.{u}.obj (B ⟶[SSet.{u}] B))
      ((Functor.LaxMonoidal.μ liftS.{u} _ _ ≫
        liftS.{u}.map (eComp SSet.{u} B D B)).app (op ⦋0⦌)
        (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} p)),
          ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} q'))))
      (ULift.up (SSet.unitHomEquiv _ (eId SSet.{u} B)))
    rw [uliftFunctor_transport_comp_app.{u + 1, u}]
    rw [kanPoint_comp, ← eHomEquiv_id, kanPoint_eq_functionSpaceVertex, kanPoint_eq_functionSpaceVertex]
    exact edgeULiftUp e₁
  · change Edge (X := liftS.{u}.obj (D ⟶[SSet.{u}] D))
      ((Functor.LaxMonoidal.μ liftS.{u} _ _ ≫
        liftS.{u}.map (eComp SSet.{u} D B D)).app (op ⦋0⦌)
        (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} q')),
          ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} p))))
      (ULift.up (SSet.unitHomEquiv _ (eId SSet.{u} D)))
    rw [uliftFunctor_transport_comp_app.{u + 1, u}]
    rw [kanPoint_comp, ← eHomEquiv_id, kanPoint_eq_functionSpaceVertex, kanPoint_eq_functionSpaceVertex]
    exact edgeULiftUp e₂

/-- The coherent transformation is pointwise an equivalence when its specified
components are weak homotopy equivalences of Kan complexes. -/
theorem coherentTransformation_vertical_isEquivalence
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G)
    (a : I) (p : F.obj a ⟶ G.obj a) (h : η.app a = eHomEquiv SSet.{u} p)
    (hp : simplicialGeometricWeakEquivalences p.hom) :
    IsEquivalenceEdge (lift
      (SSet.const ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} I)).symm a))
      (𝟙 (Δ[1] : SSet.{u + 1})) ≫ coherentTransformation η) := by
  rw [coherentTransformation_vertical]
  apply LocalModelStructure.isEquivalenceEdge_comp
  apply isIso_homMk_of_isHomotopyInvertible (liftedVertical η a)
  erw [liftedVertical_point η a, h]
  exact liftedComponent_invertible p hp

end

section MappingTransformations

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity



open EnrichedFunctorCategory HypercoverExInfinity CoherentHypercoverIndex HypercoverIndex
open HypercoverFiniteRefinement
open CWSpacesModelEquivalence

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X}

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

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

private abbrev rawAction (P : Cᵒᵖ ⥤ SSet.{u}) (a b : Index A) :
    simplicialPresheafMappingSpace b.obj.left P ⊗ (a ⟶[SSet.{u}] b) ⟶
      simplicialPresheafMappingSpace a.obj.left P :=
  (_ ◁ inclusion a b) ≫ (β_ _ _).hom ≫ eComp SSet.{u} a.obj.left b.obj.left P

private theorem post_action {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) (a b : Index A) :
    rawAction P a b ≫ simplicialPresheafMappingPostcomp a.obj.left f =
      simplicialPresheafMappingPostcomp b.obj.left f ▷ (a ⟶[SSet.{u}] b) ≫ rawAction Q a b := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨g, r⟩
  apply NatTrans.ext
  funext V
  ext m x
  rfl

/-- Coefficient postcomposition on every completed refinement family. -/
def coefficientTransformation {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    GradedNatTrans (𝟙_ (Center SSet.{u}))
      (mappingDiagram (A := A) P) (mappingDiagram Q) :=
  ofActionSquare
    (fun a ↦ ObjectProperty.homMk
      (exInfinity.map (simplicialPresheafMappingPostcomp a.unop.obj.left f))) fun b a ↦ by
  change uncurry ((mappingDiagram P).map (op (complete b.unop)) (op (complete a.unop))) ≫
      exInfinity.map (simplicialPresheafMappingPostcomp a.unop.obj.left f) = _
  erw [mappingDiagram_action, Category.assoc, ← Functor.map_comp]
  erw [post_action f a.unop b.unop, Functor.map_comp]
  change _ = exInfinity.map (simplicialPresheafMappingPostcomp b.unop.obj.left f) ▷ _ ≫
    uncurry ((mappingDiagram Q).map (op (complete b.unop)) (op (complete a.unop)))
  erw [mappingDiagram_action, Functor.LaxMonoidal.μ_natural_left_assoc]

/-- The constant source of the augmentation transformation. -/
@[expose] def augmentationSource (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (KanIndex A)ᵒᵖ KanCat.{u} :=
  EnrichedOver.constant SSet.{u} _ ⟨exInfinity.obj
    (simplicialPresheafMappingSpace (representableSSet X) P), kanComplex_exInfinity _⟩

private theorem augmentation_action (P : Cᵒᵖ ⥤ SSet.{u}) (a b : Index A) :
    simplicialPresheafMappingPrecomp P b.obj.hom ▷ (a ⟶[SSet.{u}] b) ≫ rawAction P a b =
      fst _ _ ≫ simplicialPresheafMappingPrecomp P a.obj.hom := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨g, r⟩
  apply NatTrans.ext
  funext V
  ext m x
  let r' := (inclusion a b).app n r
  have hr := ConcreteCategory.congr_hom
    (NatTrans.congr_app (isPullback_hom a b).w n) r
  have h := congrArg (fun k : presheafTensor a.obj.left (stdSimplex.obj n.unop) ⟶
    representableSSet X ↦ (k.app V).app m x) hr
  change (b.obj.hom.app V).app m ((r'.app V).app m x) =
    (a.obj.hom.app V).app m x.1 at h
  change (g.app V).app m ((b.obj.hom.app V).app m ((r'.app V).app m x), x.2) =
    (g.app V).app m ((a.obj.hom.app V).app m x.1, x.2)
  rw [h]

private theorem const_action {I : Type*} [EnrichedCategory SSet.{u} I] (A : KanCat.{u}) (a b : I) :
    uncurry ((EnrichedOver.constant SSet.{u} I A).map a b) = fst _ _ := by
  change uncurry (toUnit _ ≫ eId SSet.{u} A) = _
  rw [show eId SSet.{u} A = MonoidalClosed.id A.obj from eId_sSet_eq_monoidalClosed_id _]
  rw [uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry]
  exact whiskerLeft_toUnit_comp_rightUnitor_hom _ _

/-- The actual augmented representable acts on every completed mapping family. -/
def augmentationTransformation (P : Cᵒᵖ ⥤ SSet.{u}) :
    GradedNatTrans (𝟙_ (Center SSet.{u}))
      (augmentationSource (A := A) P) (mappingDiagram (A := A) P) :=
  ofActionSquare
    (fun a ↦ ObjectProperty.homMk
      (exInfinity.map (simplicialPresheafMappingPrecomp P a.unop.obj.hom))) fun b a ↦ by
  change uncurry ((augmentationSource P).map b a) ≫
    exInfinity.map (simplicialPresheafMappingPrecomp P a.unop.obj.hom) = _
  erw [const_action]
  change _ = exInfinity.map (simplicialPresheafMappingPrecomp P b.unop.obj.hom) ▷ _ ≫
    uncurry ((mappingDiagram P).map (op (complete b.unop)) (op (complete a.unop)))
  erw [mappingDiagram_action, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp, augmentation_action P a.unop b.unop, Functor.map_comp]
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
  let Y := simplicialPresheafMappingSpace (representableSSet X) P
  let H := (show Index A from a.unop) ⟶[SSet.{u}] (show Index A from b.unop)
  let e := prodComparisonIso exInfinity Y H
  have he : e.inv ≫ exInfinity.map (fst Y H) = fst _ _ := by
    rw [← CartesianMonoidalCategory.prodComparison_fst, ← prodComparisonIso_hom]
    exact e.inv_hom_id_assoc _
  exact (congrArg (· ≫ exInfinity.map
    (simplicialPresheafMappingPrecomp P a.unop.obj.hom)) he).symm.trans (Category.assoc _ _ _)

/-- The coefficient component is Ex∞ of postcomposition by the original presheaf map. -/
theorem coefficientTransformation_app {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (a : Index A) :
    (coefficientTransformation (A := A) f).app (op (complete a)) =
      eHomEquiv SSet.{u} (C := KanCat.{u}) (ObjectProperty.homMk
        (exInfinity.map (simplicialPresheafMappingPostcomp a.obj.left f))) := by
  unfold coefficientTransformation ofActionSquare homOfComponents homEquiv
  exact ForgetEnrichment.homTo_homOf _ _

/-- The augmentation component is Ex∞ of precomposition by the original augmentation. -/
theorem augmentationTransformation_app (P : Cᵒᵖ ⥤ SSet.{u}) (a : Index A) :
    (augmentationTransformation (A := A) P).app (op (complete a)) =
      eHomEquiv SSet.{u} (C := KanCat.{u}) (ObjectProperty.homMk
        (exInfinity.map (simplicialPresheafMappingPrecomp P a.obj.hom))) := by
  unfold augmentationTransformation ofActionSquare homOfComponents homEquiv
  exact ForgetEnrichment.homTo_homOf _ _

end


end MappingTransformations

end HigherToposTheory.HoyoisLocalizedComparison
