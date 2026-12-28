module

public import HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverSpaceReindexing
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import all HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import all HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction

/-! Two coherent maps into the same coefficient diagram identify the strict
mapping spaces and the completed colimit mapping spaces. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisFullDHI

open DerivedHypercoverColimit HoyoisLocalizedComparison HypercoverColimit HypercoverDisplayedColimit
open HypercoverIndex CoherentHypercoverIndex
open CWSpacesModelEquivalence

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem exInfinityUnit_pre_geometricWeakEquivalence (A K : SSet.{u}) [K.KanComplex] :
    simplicialGeometricWeakEquivalences ((pre (exInfinityUnit.app A)).app K) :=
  simplicialGeometricWeakEquivalences_pre_app K
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit A))

/-- Restriction of the completed colimit coordinate to the original constant-presheaf coordinate. -/
def strictCoefficientComparison (U : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    (ihom (exInfinity.obj (colimit U))).obj K ⟶
      simplicialPresheafMappingSpace U (constantCoefficient K) :=
  (pre (exInfinityUnit.app (colimit U))).app K ≫ (colimitMappingIso U K).inv

/-- The same restriction into the completed mapping complex. -/
def derivedCoefficientCoordinate (U : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    (ihom (exInfinity.obj (colimit U))).obj K ⟶
      exInfinity.obj (simplicialPresheafMappingSpace U (constantCoefficient K)) :=
  strictCoefficientComparison U K ≫ exInfinityUnit.app _

theorem derivedCoefficientCoordinate_isWeakEquivalence
    (U : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) [K.KanComplex] :
    simplicialGeometricWeakEquivalences (derivedCoefficientCoordinate U K) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (exInfinityUnit_pre_geometricWeakEquivalence (colimit U) K)
      (simplicialGeometricWeakEquivalences.of_isIso _))
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _))

private def completedTest (K : KanCat.{u}) : KanCat.{u} :=
  ⟨exInfinity.obj K.obj, kanComplex_exInfinity _⟩

private def splitDerivedLabel (K : KanCat.{u}) :
    EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ KanCat.{u} :=
  (enrichedOppositeFunctor (DerivedHypercoverColimit.toKan (A := ObjectClass.split J X))).comp SSet.{u} (coefficientLabel K)

private abbrev splitOppositeChart := (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).hom

/-- The derived coefficient diagram on the literal split nerve. -/
def splitDerivedDiagram (K : KanCat.{u}) : comparisonIndex J X ⟶ spaces.{u} :=
  splitOppositeChart ≫ SimplicialNerve.map (splitDerivedLabel K)

theorem splitDerivedDiagram_eq (K : KanCat.{u}) :
    splitDerivedDiagram (J := J) (X := X) K =
      SSet.opFunctor.map (DerivedHypercoverColimit.toSpaces (A := ObjectClass.split J X)) ≫ mapInto K := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  rfl

private theorem splitDerived_action (K : KanCat.{u}) (a b : Index (ObjectClass.split J X)) :
    uncurry ((splitDerivedLabel K).map (op (complete b)) (op (complete a))) =
      (_ ◁ DerivedHypercoverColimit.toKan.map (complete a) (complete b)) ≫
        (β_ _ _).hom ≫ MonoidalClosed.comp
          (exInfinity.obj (colimit a.obj.left)) (exInfinity.obj (colimit b.obj.left)) K.obj := by
  change uncurry (DerivedHypercoverColimit.toKan.map (complete a) (complete b) ≫
    (coefficientLabel K).map _ _) = _
  rw [coefficientLabel_map, uncurry_natural_left, uncurry_curry]
  erw [eComp_sSet_eq_monoidalClosed_comp
    (exInfinity.obj (colimit a.obj.left)) (exInfinity.obj (colimit b.obj.left)) K.obj]
  rfl

private theorem rawColimit_action (K : SSet.{u}) (a b : Index (ObjectClass.split J X)) :
    rawAction (constantCoefficient K) a b ≫ (colimitMappingIso a.obj.left K).hom =
      ((colimitMappingIso b.obj.left K).hom ⊗ₘ
        (inclusion a b ≫ colimitMappingMap a.obj.left b.obj.left)) ≫
      (β_ _ _).hom ≫ MonoidalClosed.comp (colimit a.obj.left) (colimit b.obj.left) K := by
  let U := a.obj.left
  let V := b.obj.left
  let r := inclusion a b
  let i := colimitMappingIso V K
  let j := colimitMappingIso U K
  let f := colimitMappingMap U V
  have h := colimitMappingIso_enriched_precomp U V K
  have h' := congrArg ((r ⊗ₘ i.hom) ≫ ·) h
  change (r ⊗ₘ i.hom) ≫ (f ⊗ₘ 𝟙 _) ≫ MonoidalClosed.comp _ _ _ ≫ j.inv =
    (r ⊗ₘ i.hom) ≫ (𝟙 _ ⊗ₘ i.inv) ≫ eComp SSet.{u} U V (constantCoefficient K) at h'
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.hom_inv_id] at h'
  apply (cancel_mono j.inv).1
  change ((_ ◁ r) ≫ (β_ _ _).hom ≫ eComp SSet.{u} U V (constantCoefficient K) ≫ j.hom) ≫
    j.inv = (i.hom ⊗ₘ (r ≫ f)) ≫ (β_ _ _).hom ≫ MonoidalClosed.comp _ _ _ ≫ j.inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [BraidedCategory.braiding_naturality_assoc, h']
  rw [tensorHom_id, BraidedCategory.braiding_naturality_right_assoc]
  rfl

private theorem closedComp_post {A B K L : SSet.{u}} (p : K ⟶ L) :
    MonoidalClosed.comp A B K ≫ (ihom A).map p =
      ((ihom A).obj B ◁ (ihom B).map p) ≫ MonoidalClosed.comp A B L := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, MonoidalClosed.comp_eq,
    uncurry_curry, MonoidalClosed.comp_eq, uncurry_curry]
  simp only [compTranspose_eq, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rfl

/-- Postcomposition with the original Ex∞ unit gives a coherent map on the
derived coefficient diagram. -/
private def derivedUnit (K : KanCat.{u}) :
    GradedNatTrans (𝟙_ (Center SSet.{u}))
      (splitDerivedLabel (J := J) (X := X) K) (splitDerivedLabel (completedTest K)) :=
  ofActionSquare (fun a => ObjectProperty.homMk
    ((ihom (exInfinity.obj (colimit a.unop.obj.left))).map (exInfinityUnit.app K.obj))) fun b a => by
  let A := exInfinity.obj (colimit a.unop.obj.left)
  let B := exInfinity.obj (colimit b.unop.obj.left)
  change uncurry ((splitDerivedLabel K).map (op (complete b.unop)) (op (complete a.unop))) ≫
      (ihom A).map (exInfinityUnit.app K.obj) =
    (ihom B).map (exInfinityUnit.app K.obj) ▷ _ ≫
      uncurry ((splitDerivedLabel (completedTest K)).map (op (complete b.unop)) (op (complete a.unop)))
  erw [splitDerived_action, splitDerived_action]
  simp only [Category.assoc]
  erw [closedComp_post, ← BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc]

private abbrev strictToDerivedComponent (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    exInfinity.obj (simplicialPresheafMappingSpace a.obj.left (constantCoefficient K.obj)) ⟶
      (ihom (exInfinity.obj (colimit a.obj.left))).obj (exInfinity.obj K.obj) :=
  exInfinity.map (colimitMappingIso a.obj.left K.obj).hom ≫
    enrichedExpComparison exInfinity (colimit a.obj.left) K.obj

/-- The strict colimit–constant adjunction followed by the Ex∞ exponential
comparison on every enriched refinement family. -/
private def strictToDerived (K : KanCat.{u}) :
    GradedNatTrans (𝟙_ (Center SSet.{u}))
      (mappingDiagram (A := ObjectClass.split J X) (constantCoefficient K.obj))
      (splitDerivedLabel (completedTest K)) :=
  ofActionSquare (fun a => ObjectProperty.homMk (strictToDerivedComponent K a.unop)) fun b a => by
  let U := a.unop.obj.left
  let V := b.unop.obj.left
  let f := inclusion a.unop b.unop ≫ colimitMappingMap U V
  let p := colimitMappingIso V K.obj
  let cb := enrichedExpComparison exInfinity (colimit V) K.obj
  let ca := enrichedExpComparison exInfinity (colimit U) K.obj
  let cf := enrichedExpComparison exInfinity (colimit U) (colimit V)
  change uncurry ((mappingDiagram (A := ObjectClass.split J X) (constantCoefficient K.obj)).map
    (op (complete b.unop)) (op (complete a.unop))) ≫
      (exInfinity.map (colimitMappingIso U K.obj).hom ≫ ca) =
    (exInfinity.map p.hom ≫ cb) ▷ _ ≫
      uncurry ((splitDerivedLabel (completedTest K)).map
        (op (complete b.unop)) (op (complete a.unop)))
  erw [mappingDiagram_action, splitDerived_action]
  let H := (show Index (ObjectClass.split J X) from a.unop) ⟶[SSet.{u}] (show Index (ObjectClass.split J X) from b.unop)
  let R := rawAction (constantCoefficient K.obj) a.unop b.unop
  let j := colimitMappingIso U K.obj
  let g := exInfinity.map f ≫ cf
  change Functor.LaxMonoidal.μ exInfinity _ H ≫ exInfinity.map R ≫
      exInfinity.map j.hom ≫ ca =
    (exInfinity.map p.hom ≫ cb) ▷ exInfinity.obj H ≫
      ((ihom (exInfinity.obj (colimit V))).obj (exInfinity.obj K.obj) ◁ g) ≫
      (β_ _ _).hom ≫ MonoidalClosed.comp (exInfinity.obj (colimit U))
        (exInfinity.obj (colimit V)) (exInfinity.obj K.obj)
  rw [← Functor.map_comp_assoc, rawColimit_action, ← tensorHom_def_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  let : exInfinity.{u}.Braided := Functor.Braided.ofChosenFiniteProducts _
  rw [Functor.LaxBraided.braided_assoc]
  rw [← Category.assoc (Functor.LaxMonoidal.μ exInfinity _ _) (exInfinity.map _),
    enrichedExpComparison_comp]
  rw [BraidedCategory.braiding_naturality_assoc]
  simp only [tensorHom_comp_tensorHom_assoc]
  exact (BraidedCategory.braiding_naturality_assoc (exInfinity.map p.hom ≫ cb) g _).symm

/-- The two original coefficient arrows agree after passing through the stage-zero
coordinate and restriction back along the source unit. -/
private theorem stageZero_zigzag_component (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    derivedCoefficientCoordinate a.obj.left K.obj ≫ strictToDerivedComponent K a ≫
        (pre (exInfinityUnit.app (colimit a.obj.left))).app (exInfinity.obj K.obj) =
      (ihom (exInfinity.obj (colimit a.obj.left))).map (exInfinityUnit.app K.obj) ≫
        (pre (exInfinityUnit.app (colimit a.obj.left))).app (exInfinity.obj K.obj) := by
  unfold derivedCoefficientCoordinate strictCoefficientComparison strictToDerivedComponent
  simp only [Category.assoc]
  erw [← exInfinityUnit.naturality_assoc, Functor.id_map, Iso.inv_hom_id_assoc,
    ← enrichedExpComparison_naturality, enrichedExpComparison_id, Category.id_comp,
    pre_comm_ihom_map]

private theorem derivedUnit_weak (K : KanCat.{u}) (A : SSet.{u}) :
    simplicialGeometricWeakEquivalences ((ihom A).map (exInfinityUnit.app K.obj)) := by
  let : K.obj.KanComplex := K.property
  let : (exInfinity.obj K.obj).KanComplex := kanComplex_exInfinity _
  exact simplicialGeometricWeakEquivalences_ihom_map (X := K.obj) (Y := exInfinity.obj K.obj) A
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _))

private theorem strictToDerived_weak (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    simplicialGeometricWeakEquivalences (strictToDerivedComponent K a) := by
  let : K.obj.KanComplex := K.property
  let : (exInfinity.obj K.obj).KanComplex := kanComplex_exInfinity _
  let Y := colimit a.obj.left
  let e := (pre (exInfinityUnit.app Y)).app (exInfinity.obj K.obj)
  let d := (ihom (exInfinity.obj Y)).map (exInfinityUnit.app K.obj)
  let c := derivedCoefficientCoordinate a.obj.left K.obj
  let f := strictToDerivedComponent K a
  let Q := toKanHomotopyCategory
  let : IsIso (Q.map e) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    e (exInfinityUnit_pre_geometricWeakEquivalence _ _)
  let : IsIso (Q.map c) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    c (derivedCoefficientCoordinate_isWeakEquivalence _ _)
  let : IsIso (Q.map d) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    d (derivedUnit_weak K _)
  have h : Q.map c ≫ Q.map f ≫ Q.map e = Q.map d ≫ Q.map e := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Q.map (stageZero_zigzag_component K a)
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    ((isIso_comp_left_iff (Q.map c) (Q.map f)).1
      ((isIso_comp_right_iff (Q.map c ≫ Q.map f) (Q.map e)).1 (by
        rw [Category.assoc, h]
        infer_instance)))

/-- The source-oriented zigzag represents the exact stage-zero comparison on
each Kan coordinate. Cancellation uses restriction along the same Ex∞ unit. -/
private theorem stageZero_zigzag_class (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    toKanHomotopyCategory.map (derivedCoefficientCoordinate a.obj.left K.obj) ≫
        toKanHomotopyCategory.map (strictToDerivedComponent K a) =
      toKanHomotopyCategory.map
        ((ihom (exInfinity.obj (colimit a.obj.left))).map (exInfinityUnit.app K.obj)) := by
  let : (exInfinity.obj K.obj).KanComplex := kanComplex_exInfinity _
  let p := (pre (exInfinityUnit.app (colimit a.obj.left))).app (exInfinity.obj K.obj)
  let : IsIso (toKanHomotopyCategory.map p) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences p
      (exInfinityUnit_pre_geometricWeakEquivalence _ _)
  apply (cancel_mono (toKanHomotopyCategory.map p)).1
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg toKanHomotopyCategory.map (stageZero_zigzag_component K a)

private abbrev splitDiagramOf (G : EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ KanCat.{u}) :
    comparisonIndex J X ⟶ spaces.{u} :=
  splitOppositeChart ≫ SimplicialNerve.map G

private def splitHomotopy {G H : EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ KanCat.{u}}
    (s : GradedNatTrans (𝟙_ (Center SSet.{u})) G H) :
    SSet.Homotopy (splitDiagramOf G) (splitDiagramOf H) :=
  simplicialHomotopyOfCylinder (splitOppositeChart ▷ _ ≫ coherentTransformation s)
    (by rw [SSet.ι₀_comp_assoc, coherentTransformation_source]; rfl)
    (by rw [SSet.ι₁_comp_assoc, coherentTransformation_target]; rfl)

private theorem splitHomotopy_isIso {G H : EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ KanCat.{u}}
    (s : GradedNatTrans (𝟙_ (Center SSet.{u})) G H)
    (p : ∀ a, G.obj a ⟶ H.obj a)
    (hs : ∀ a, s.app a = eHomEquiv SSet.{u} (p a))
    (hp : ∀ a, simplicialGeometricWeakEquivalences (p a).hom) :
    IsIso (natTransHom (splitHomotopy s)) := by
  change IsIso (homMk ((functorSimplicialSetEdgeEquiv _ _).symm (splitHomotopy s)))
  apply SliceClassification.isIso_homMk_of_homEdge
  intro v
  let E := ForgetEnrichment SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ
  obtain ⟨a, ha⟩ := (simplicialNerveVertexEquiv E).symm.surjective
    ((splitOppositeChart (J := J) (X := X)).app (op ⦋0⦌) v)
  let H₀ := splitHomotopy s
  have h : IsEquivalenceEdge (SSet.yonedaEquiv.symm (cylinderEdge H₀.h v)) := by
    rw [cylinderEdge, Equiv.symm_apply_apply]
    change IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
      (splitOppositeChart ▷ _ ≫ coherentTransformation s))
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    erw [← ha]
    exact coherentTransformation_vertical_isEquivalence s a (p a) (hs a) (hp a)
  apply isIso_homMk_of_edge_eq (Edge.mk' (cylinderEdge H₀.h v))
  · apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda, Edge.mk'_edge, cylinderEdge, Equiv.symm_apply_apply]
  · unfold IsEquivalenceEdge at h
    rwa [Equiv.apply_symm_apply] at h

/-- The coherent source change through the common mapping diagram into Ex∞ of the
coefficient. Its arrows are postcomposition by the unit and the enriched
colimit–constant comparison. -/
private def splitCoefficientIso (K : KanCat.{u}) :
    functorHomotopyObj (splitDerivedDiagram (J := J) (X := X) K) ≅
      functorHomotopyObj (mappingSpaces (A := ObjectClass.split J X) (constantCoefficient K.obj)) := by
  let s := derivedUnit (J := J) (X := X) K
  let t := strictToDerived (J := J) (X := X) K
  let p (a : (KanIndex (ObjectClass.split J X))ᵒᵖ) : (splitDerivedLabel K).obj a ⟶
      (splitDerivedLabel (completedTest K)).obj a :=
    ObjectProperty.homMk ((ihom (exInfinity.obj (colimit a.unop.obj.left))).map
      (exInfinityUnit.app K.obj))
  let q (a : (KanIndex (ObjectClass.split J X))ᵒᵖ) : (mappingDiagram (A := ObjectClass.split J X) (constantCoefficient K.obj)).obj a ⟶
      (splitDerivedLabel (completedTest K)).obj a :=
    ObjectProperty.homMk (strictToDerivedComponent K a.unop)
  let : IsIso (natTransHom (splitHomotopy s)) := splitHomotopy_isIso s p
    (fun _ => ForgetEnrichment.homTo_homOf _ _) (fun _ => derivedUnit_weak K _)
  let : IsIso (natTransHom (splitHomotopy t)) := splitHomotopy_isIso t q
    (fun _ => ForgetEnrichment.homTo_homOf _ _) (fun a => strictToDerived_weak K a.unop)
  exact asIso (natTransHom (splitHomotopy s)) ≪≫ (asIso (natTransHom (splitHomotopy t))).symm

section CommonBoundedIndex

variable (J X)

private theorem boundedDiagram_eq (K : KanCat.{u}) :
    boundedCoefficientDiagram J X K = boundedSplitProjection J X ≫ splitDerivedDiagram K := by
  rw [splitDerivedDiagram_eq]
  exact (coefficientDiagram_restrict_small J X K).trans
    (by simp only [boundedSplitProjection, Category.assoc])

/-- The oriented source identification of the full coefficient colimit uses the
actual cofinal bounded restriction of the coherent split comparison. -/
def boundedCoefficientIdentification (K : KanCat.{u}) :
    HomotopyCategory.mk (coconeDiagramVertex (boundedCoefficientDiagram J X K)) ≅
      HomotopyCategory.mk (coconeDiagramVertex
        (boundedSplitProjection J X ≫ mappingSpaces (A := ObjectClass.split J X) (constantCoefficient K.obj))) := by
  let j := boundedSplitProjection J X
  let P := mapHomotopyCategory ((MonoidalClosed.pre j).app spaces.{u})
  let D := splitDerivedDiagram (J := J) (X := X) K
  let S := mappingSpaces (A := ObjectClass.split J X) (constantCoefficient (C := C) K.obj)
  let e₁ : functorHomotopyObj (boundedCoefficientDiagram J X K) ≅ P.obj (functorHomotopyObj D) :=
    eqToIso ((congrArg functorHomotopyObj (boundedDiagram_eq J X K)).trans
      (functorHomotopyObj_pre j D).symm)
  let e₂ : P.obj (functorHomotopyObj S) ≅ functorHomotopyObj (j ≫ S) :=
    eqToIso (functorHomotopyObj_pre j S)
  let chart (F : BoundedCoefficientIndex J X ⟶ spaces.{u}) :
      HomotopyCategory.mk (coconeDiagramVertex F) ≅ functorHomotopyObj F :=
    eqToIso (congrArg HomotopyCategory.mk
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _))
  exact chart _ ≪≫ e₁ ≪≫ P.mapIso (splitCoefficientIso K) ≪≫ e₂ ≪≫ (chart _).symm

end CommonBoundedIndex

end
end HigherToposTheory.HoyoisFullDHI
