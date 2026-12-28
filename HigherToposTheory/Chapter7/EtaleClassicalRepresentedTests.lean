module

public import HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
public import HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import HigherToposTheory.Chapter1.KanJoyalLocalization
import all HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies

/-! Ordinary represented tests of the original connected affine étale components. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.SmallEtaleLimitSite

open EtaleSchemeComponents HypercoverInitiality HypercoverIndex HypercoverColimit
  HypercoverZeroTensor VerdierClasses

universe u

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local instance : EnrichedOrdinaryCategory SSet.{u} SSet.{u} := enrichedOrdinaryCategorySelf SSet.{u}

private instance : toKanHomotopyCategory.{u}.IsLocalization (weakEquivalences SSet.{u}) := by
  change toKanHomotopyCategory.{u}.IsLocalization simplicialGeometricWeakEquivalences
  infer_instance

/-- The ordinary diagram of homotopy classes represented by the actual scheme components
of the connected affine stages, with their original refinement classes. -/
@[expose] def connectedEtaleRepresentedTests (Y : KanCat.{u}) :
    ((connectedRefinementStages X).FullSubcategory)ᵒᵖ ⥤ Type u :=
  (schemeComponentsOnRefinementClasses X).op ⋙ yoneda.obj (toKanHomotopyCategory.obj Y.obj)

/-- The original zero-tensor tests restricted to precisely the same ordinary stages. -/
@[expose] def connectedEtaleZeroTests (Y : KanCat.{u}) :
    ((connectedRefinementStages X).FullSubcategory)ᵒᵖ ⥤ Type u :=
  (connectedRefinementStages X).ι.op ⋙
    zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj)

/-- The actual scheme-component map to the simplicial colimit of the original presheaf
hypercover. It is invertible on a connected affine stage. -/
def connectedEtaleStageIso (a : ConnectedAffineSplitEtaleIndex X) :
    (connectedSplitComponents X).obj a ≅ colimit a.obj.obj.left :=
  letI : IsIso ((splitComponentsToPresheaf X).app a.obj) :=
    isIso_splitComponentsToPresheaf_of_connectedAffine X a.obj a.property
  asIso ((splitComponentsToPresheaf X).app a.obj) ≪≫ (degreewiseComponentsIso a.obj.obj.left).symm

/-- The isomorphism of components uses the original refinement on both sides. -/
theorem connectedEtaleStageIso_naturality {a b : ConnectedAffineSplitEtaleIndex X} (r : a ⟶ b) :
    (connectedSplitComponents X).map r ≫ (connectedEtaleStageIso X b).hom =
      (connectedEtaleStageIso X a).hom ≫ colimMap r.hom.hom.left := by
  change (splitComponentDiagram X).map r.hom ≫
    ((splitComponentsToPresheaf X).app b.obj ≫ (degreewiseComponentsIso b.obj.obj.left).inv) =
    ((splitComponentsToPresheaf X).app a.obj ≫ (degreewiseComponentsIso a.obj.obj.left).inv) ≫
      colimMap r.hom.hom.left
  rw [← Category.assoc, (splitComponentsToPresheaf X).naturality, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi (degreewiseComponentsIso a.obj.obj.left).hom).1
  rw [Iso.hom_inv_id_assoc, ← Category.assoc]
  change ((degreewiseComponentsIso a.obj.obj.left).hom ≫
    degreewiseComponentsMap r.hom.hom.left) ≫ (degreewiseComponentsIso b.obj.obj.left).inv = _
  rw [← degreewiseComponentsIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def mappingClasses (A : SSet.{u}) (Y : KanCat.{u}) :
    π₀ ((ihom A).obj Y.obj) ≃
      (toKanHomotopyCategory.obj A ⟶ toKanHomotopyCategory.obj Y.obj) := by
  let : IsFibrant Y.obj := (kanQuillen_isFibrant_iff_kanComplex _).2 Y.property
  have : IsCofibrant A := by
    rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  exact simplicialSetTensorCotensor.mappingComponentsEquivHom
    simplicialSetTensorCotensor_isModelCompatible A Y.obj toKanHomotopyCategory

private theorem mappingClasses_mk {A : SSet.{u}} (Y : KanCat.{u}) (f : A ⟶ Y.obj) :
    mappingClasses A Y (π₀.mk (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f)))) =
      toKanHomotopyCategory.map f := by
  rfl

/-- The original zero-tensor class of a represented test adjunct. -/
@[expose] def zeroRepresentative (Y : KanCat.{u}) (a : SplitEtaleIndex X)
    (f : colimit a.obj.left ⟶ Y.obj) :
    (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj)).obj
      (op (SimplicialComponents.of.{u} a)) :=
  zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫
    (colimConstAdj (J := (Site X)ᵒᵖ)).homEquiv _ _ f)

private def affineStageTest (Y : KanCat.{u}) (a : SplitEtaleIndex X) :
    (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj)).obj
        (op (SimplicialComponents.of.{u} a)) ≃
      (toKanHomotopyCategory.obj (colimit a.obj.left) ⟶ toKanHomotopyCategory.obj Y.obj) :=
  (zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)).symm.trans
    (((π₀Functor.mapIso (colimitMappingIso a.obj.left Y.obj)).toEquiv).trans (mappingClasses _ Y))

private theorem affineStageTest_mk (Y : KanCat.{u}) (a : SplitEtaleIndex X)
    (f : colimit a.obj.left ⟶ Y.obj) :
    affineStageTest X Y a (zeroRepresentative X Y a f) = toKanHomotopyCategory.map f := by
  let v : a.obj.left ⟶ originalCoefficient Y.obj := colimConstAdj.homEquiv _ _ f
  change mappingClasses _ Y (mapπ₀ (colimitMappingIso a.obj.left Y.obj).hom
    ((zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)).symm
      (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ v)))) = _
  rw [← zeroCotensorClassesEquiv_mk v, Equiv.symm_apply_apply, mapπ₀_mk,
    ← colimitMappingIso_inv_vertex, Iso.inv_hom_id_app_apply, mappingClasses_mk]

private theorem zeroRepresentative_surjective (Y : KanCat.{u}) (a : SplitEtaleIndex X) :
    Function.Surjective (zeroRepresentative X Y a) := by
  intro c
  let e := zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)
  obtain ⟨x, hx⟩ := π₀.mk_surjective (e.symm c)
  obtain ⟨g, rfl⟩ := (simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient Y.obj)).surjective x
  obtain ⟨f, rfl⟩ := (colimConstAdj.homEquiv a.obj.left Y.obj).surjective g
  exact ⟨f, (zeroCotensorClassesEquiv_mk _).symm.trans
    ((congrArg e hx).trans (Equiv.apply_symm_apply e c))⟩

private theorem zeroRepresentative_refinement (Y : KanCat.{u}) {a b : SplitEtaleIndex X}
    (r : a ⟶ b) (f : colimit b.obj.left ⟶ Y.obj) :
    (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj)).map
        (componentRefinement r).op (zeroRepresentative X Y b f) =
      zeroRepresentative X Y a (colimMap r.hom.left ≫ f) := by
  let v : b.obj.left ⟶ originalCoefficient Y.obj := colimConstAdj.homEquiv _ _ f
  have h := zeroDiagram_map_refinement (originalCoefficient Y.obj) r
    (zeroTensorClass (presheafTensorFst b.obj.left Δ[0] ≫ v))
  unfold zeroRepresentative
  rw [restrict_zeroTensorClass] at h
  refine h.trans ?_
  congr 1
  apply NatTrans.ext
  funext T
  change (r.hom.left.app T ▷ (Δ[0] : SSet.{u})) ≫
      fst (b.obj.left.obj T) Δ[0] ≫ colimit.ι b.obj.left T ≫ f =
    fst (a.obj.left.obj T) Δ[0] ≫ colimit.ι a.obj.left T ≫ colimMap r.hom.left ≫ f
  rw [whiskerRight_fst_assoc, ι_colimMap_assoc]

private def connectedStageTestEquiv (Y : KanCat.{u}) (a : ((connectedRefinementStages X).FullSubcategory)ᵒᵖ) :
    (connectedEtaleZeroTests X Y).obj a ≃ (connectedEtaleRepresentedTests X Y).obj a :=
  let b : ConnectedAffineSplitEtaleIndex X := ⟨a.unop.obj, a.unop.property⟩
  (affineStageTest X Y b.obj).trans
    (Iso.homCongr (toKanHomotopyCategory.mapIso (connectedEtaleStageIso X b)).symm (Iso.refl _))

/-- The ordinary stage comparison reads the represented class on an original adjunct. -/
private theorem connectedStageTestEquiv_mk (Y : KanCat.{u}) (a : ConnectedAffineSplitEtaleIndex X)
    (f : colimit a.obj.obj.left ⟶ Y.obj) :
    connectedStageTestEquiv X Y (op ((strictToRefinementClass X).obj a))
      (zeroRepresentative X Y a.obj f) =
      toKanHomotopyCategory.map ((connectedEtaleStageIso X a).hom ≫ f) := by
  change toKanHomotopyCategory.map (connectedEtaleStageIso X a).hom ≫
    affineStageTest X Y a.obj (zeroRepresentative X Y a.obj f) ≫ 𝟙 _ = _
  rw [affineStageTest_mk, Category.comp_id, Functor.map_comp]

/-- Original strict refinements act on the ordinary represented classes by precomposition
with their actual geometric component maps. -/
private theorem connectedEtaleRepresentedTests_map (Y : KanCat.{u})
    {a b : ConnectedAffineSplitEtaleIndex X} (r : a ⟶ b)
    (f : (connectedEtaleRepresentedTests X Y).obj (op ((strictToRefinementClass X).obj b))) :
    (connectedEtaleRepresentedTests X Y).map ((strictToRefinementClass X).map r).op f =
      toKanHomotopyCategory.map ((connectedSplitComponents X).map r) ≫ f := by
  change componentClassMap X ((strictToRefinementClass X).map r) ≫ f = _
  exact congrArg (· ≫ f) (componentClassMap_eq X ((strictToRefinementClass X).map r) r rfl)

/-- The same natural isomorphism compares zero tensors and the ordinary homotopy
classes represented by the original scheme components at every connected affine stage. -/
def connectedEtaleRepresentedTestsIso (Y : KanCat.{u}) :
    connectedEtaleZeroTests X Y ≅ connectedEtaleRepresentedTests X Y :=
  NatIso.ofComponents (fun a ↦ (connectedStageTestEquiv X Y a).toIso) (by
    intro a b g
    let A : ConnectedAffineSplitEtaleIndex X := ⟨a.unop.obj, a.unop.property⟩
    let B : ConnectedAffineSplitEtaleIndex X := ⟨b.unop.obj, b.unop.property⟩
    obtain ⟨r, hr⟩ := exists_strict_refinement X g.unop
    have hg : ((strictToRefinementClass X).map r).op = g := by
      apply Quiver.Hom.unop_inj
      exact ObjectProperty.hom_ext _ hr
    change _ = _
    subst g
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨f, rfl⟩ := zeroRepresentative_surjective X Y A.obj c
    change connectedStageTestEquiv X Y b
      ((zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj)).map
        (componentRefinement r.hom).op (zeroRepresentative X Y A.obj f)) =
      (connectedEtaleRepresentedTests X Y).map ((strictToRefinementClass X).map r).op
        (connectedStageTestEquiv X Y a (zeroRepresentative X Y A.obj f))
    rw [zeroRepresentative_refinement]
    change connectedStageTestEquiv X Y (op ((strictToRefinementClass X).obj B))
      (zeroRepresentative X Y B.obj (colimMap r.hom.hom.left ≫ f)) =
      (connectedEtaleRepresentedTests X Y).map ((strictToRefinementClass X).map r).op
        (connectedStageTestEquiv X Y (op ((strictToRefinementClass X).obj A))
        (zeroRepresentative X Y A.obj f))
    rw [connectedStageTestEquiv_mk, connectedStageTestEquiv_mk, connectedEtaleRepresentedTests_map,
      ← Functor.map_comp, ← Category.assoc, ← connectedEtaleStageIso_naturality, Category.assoc])

/-- Read a represented class at the actual strict chart, using the existing quotient
comparison to identify its object. -/
def connectedEtaleRepresentedClass (Y : KanCat.{u}) (a : ConnectedAffineSplitEtaleIndex X)
    (f : toKanHomotopyCategory.obj ((connectedSplitComponents X).obj a) ⟶
      toKanHomotopyCategory.obj Y.obj) :
    (connectedEtaleRepresentedTests X Y).obj (op ((strictToRefinementClass X).obj a)) :=
  (schemeComponentsOnRefinementClassesIso X).hom.app a ≫ f

/-- The original zero-tensor class, expressed in the restricted diagram at its strict chart. -/
def connectedEtaleZeroClass (Y : KanCat.{u}) (a : ConnectedAffineSplitEtaleIndex X)
    (f : colimit a.obj.obj.left ⟶ Y.obj) :
    (connectedEtaleZeroTests X Y).obj (op ((strictToRefinementClass X).obj a)) := by
  exact zeroRepresentative X Y a.obj f

/-- The comparison on a zero tensor adjunct is the class of precomposition with the
actual scheme-stage comparison. -/
theorem connectedEtaleRepresentedTestsIso_class (Y : KanCat.{u}) (a : ConnectedAffineSplitEtaleIndex X)
    (f : colimit a.obj.obj.left ⟶ Y.obj) :
    (connectedEtaleRepresentedTestsIso X Y).hom.app (op ((strictToRefinementClass X).obj a))
      (connectedEtaleZeroClass X Y a f) =
      connectedEtaleRepresentedClass X Y a
        (toKanHomotopyCategory.map ((connectedEtaleStageIso X a).hom ≫ f)) := by
  change connectedStageTestEquiv X Y (op ((strictToRefinementClass X).obj a))
    (zeroRepresentative X Y a.obj f) = _
  rw [connectedStageTestEquiv_mk]
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]

end HigherToposTheory.SmallEtaleLimitSite
