module

public import HigherToposTheory.Chapter7.DisjointEtaleChartColimitMap
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import HigherToposTheory.Chapter1.KanJoyalLocalization
import all HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit

/-! Pull back represented homotopy-class tests along the actual map from the
scheme stages to the affine hypercover colimit. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HypercoverColimit HigherToposTheory.HypercoverZeroTensor
open HigherToposTheory.HypercoverIndex HigherToposTheory.VerdierClasses
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

attribute [local instance] kanQuillenModelCategory

local instance : EnrichedOrdinaryCategory SSet.{u} SSet.{u} := enrichedOrdinaryCategorySelf SSet.{u}

private instance : toKanHomotopyCategory.{u}.IsLocalization (weakEquivalences SSet.{u}) := by
  change toKanHomotopyCategory.{u}.IsLocalization simplicialGeometricWeakEquivalences
  infer_instance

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
  rw [mappingClasses]
  rw [SimplicialTensorCotensor.mappingComponentsEquivHom_mk]
  congr 1

abbrev originalTests (Y : KanCat.{u}) :=
  zeroDiagram (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K)) (originalCoefficient Y.obj)

/-- Homotopy classes of the original constant-coefficient zero tensors are
represented by the original affine colimit in the Kan homotopy category. -/
def affineRepresentedStage (Y : KanCat.{u}) (a : OriginalHypercover K) :
    (originalTests K Y).obj (op (of.{u} a)) ≃
      (toKanHomotopyCategory.obj (colimit a.obj.left) ⟶ toKanHomotopyCategory.obj Y.obj) :=
  (zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)).symm.trans
    (((π₀Functor.mapIso (colimitMappingIso a.obj.left Y.obj)).toEquiv).trans (mappingClasses _ Y))

omit [∀ i, IsSepClosed (K i)] in
/-- The affine represented comparison classifies exactly the original adjunct. -/
theorem affineRepresentedStage_class (Y : KanCat.{u}) (a : OriginalHypercover K)
    (f : colimit a.obj.left ⟶ Y.obj) :
    affineRepresentedStage K Y a
      (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)) =
        toKanHomotopyCategory.map f := by
  let v : a.obj.left ⟶ originalCoefficient Y.obj := colimConstAdj.homEquiv _ _ f
  change mappingClasses _ Y (mapπ₀ (colimitMappingIso a.obj.left Y.obj).hom
    ((zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)).symm
      (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ v)))) = _
  rw [← zeroCotensorClassesEquiv_mk v, Equiv.symm_apply_apply, mapπ₀_mk,
    ← colimitMappingIso_inv_vertex, Iso.inv_hom_id_app_apply, mappingClasses_mk]

/-- Represented tests on the classical ordinary diagram, contravariant in the
original scheme stage. -/
@[expose] def classicalRepresentedTests (Y : KanCat.{u}) :
    (ComponentCategory.{u} (OriginalHypercover K))ᵒᵖ ⥤ Type u :=
  (classicalSchemeComponentDiagram K).op ⋙ yoneda.obj (toKanHomotopyCategory.obj Y.obj)

/-- The class map of an original refinement in the represented diagram is
precomposition by the original scheme-component map. -/
theorem classicalRepresentedTests_map (Y : KanCat.{u}) {a b : OriginalHypercover K}
    (r : a ⟶ b) (v : (classicalRepresentedTests K Y).obj (op (of.{u} b))) :
    (classicalRepresentedTests K Y).map (Quiver.Hom.op (componentMap r)) v =
      toKanHomotopyCategory.map ((originalSchemeComponents K).map r) ≫ v := by
  change (classicalSchemeComponentDiagram K).map (componentMap r) ≫ v = _
  rw [classicalSchemeComponentDiagram_refinement]
  rfl

omit [∀ i, IsSepClosed (K i)] in
private theorem affineZeroClass_surjective (Y : KanCat.{u}) (a : OriginalHypercover K) :
    Function.Surjective (fun f : colimit a.obj.left ⟶ Y.obj ↦
      zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)) := by
  intro c
  let e := zeroCotensorClassesEquiv a.obj.left (originalCoefficient Y.obj)
  obtain ⟨x, hx⟩ := π₀.mk_surjective (e.symm c)
  obtain ⟨g, rfl⟩ := (simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient Y.obj)).surjective x
  obtain ⟨f, rfl⟩ := (colimConstAdj.homEquiv a.obj.left Y.obj).surjective g
  refine ⟨f, ?_⟩
  change zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫
    colimConstAdj.homEquiv a.obj.left Y.obj f) = c
  exact (zeroCotensorClassesEquiv_mk (colimConstAdj.homEquiv a.obj.left Y.obj f)).symm.trans
    ((congrArg e hx).trans (Equiv.apply_symm_apply e c))

omit [∀ i, IsSepClosed (K i)] in
private theorem affineZeroClass_refinement (Y : KanCat.{u}) {a b : OriginalHypercover K}
    (r : a ⟶ b) (f : colimit b.obj.left ⟶ Y.obj) :
    (originalTests K Y).map (componentRefinement r).op
      (zeroTensorClass (presheafTensorFst b.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)) =
        zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _
          (colimMap r.hom.left ≫ f)) := by
  let v : b.obj.left ⟶ originalCoefficient Y.obj := colimConstAdj.homEquiv _ _ f
  have h := zeroDiagram_map_refinement (originalCoefficient Y.obj) r
    (zeroTensorClass (presheafTensorFst b.obj.left Δ[0] ≫ v))
  rw [restrict_zeroTensorClass] at h
  refine h.trans ?_
  congr 1
  apply NatTrans.ext
  funext T
  change (r.hom.left.app T ▷ (Δ[0] : SSet.{u})) ≫
      fst (b.obj.left.obj T) Δ[0] ≫ colimit.ι b.obj.left T ≫ f =
    fst (a.obj.left.obj T) Δ[0] ≫ colimit.ι a.obj.left T ≫ colimMap r.hom.left ≫ f
  rw [whiskerRight_fst_assoc, ι_colimMap_assoc]

/-- For each original component class, precompose its affine represented test
with the actual scheme-to-affine colimit map. -/
def originalClassicalTestComparison (Y : KanCat.{u}) :
    originalTests K Y ⟶ classicalRepresentedTests K Y where
  app a := TypeCat.ofHom fun v ↦ toKanHomotopyCategory.map (schemeToAffineColimit K a.unop) ≫
    affineRepresentedStage K Y a.unop v
  naturality a b g := by
    let A : OriginalHypercover K := a.unop
    let B : OriginalHypercover K := b.unop
    obtain ⟨r, hr⟩ := componentMap_surjective B A g.unop
    have he : componentRefinement r = componentMap r := by exact Eq.refl _
    have hg : g = (componentRefinement r).op := by
      apply Quiver.Hom.unop_inj
      exact hr.symm.trans he.symm
    subst g
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨f, rfl⟩ := affineZeroClass_surjective K Y A c
    change toKanHomotopyCategory.map (schemeToAffineColimit K B) ≫
        affineRepresentedStage K Y B ((originalTests K Y).map (componentRefinement r).op
          (zeroTensorClass (presheafTensorFst A.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f))) =
      (classicalRepresentedTests K Y).map (componentRefinement r).op
        (toKanHomotopyCategory.map (schemeToAffineColimit K A) ≫
          affineRepresentedStage K Y A
            (zeroTensorClass (presheafTensorFst A.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)))
    rw [affineZeroClass_refinement, affineRepresentedStage_class K Y A f]
    erw [affineRepresentedStage_class K Y B (colimMap r.hom.left ≫ f)]
    erw [he, classicalRepresentedTests_map K Y r]
    have h : schemeToAffineColimit K B ≫ colimMap r.hom.left ≫ f =
        (originalSchemeComponents K).map r ≫ schemeToAffineColimit K A ≫ f :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) (schemeToAffineColimit_naturality K r).symm).trans (Category.assoc _ _ _))
    exact ((toKanHomotopyCategory.map_comp _ _).symm.trans
      (congrArg toKanHomotopyCategory.map h)).trans
      ((toKanHomotopyCategory.map_comp _ _).trans
        (congrArg (_ ≫ ·) (toKanHomotopyCategory.map_comp _ _)))

/-- The comparison on a literal zero-tensor representative is the class of the
actual composite from the scheme stage. -/
theorem originalClassicalTestComparison_class (Y : KanCat.{u}) (a : OriginalHypercover K)
    (f : colimit a.obj.left ⟶ Y.obj) :
    (originalClassicalTestComparison K Y).app (op (of.{u} a))
      (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ colimConstAdj.homEquiv _ _ f)) =
      toKanHomotopyCategory.map (schemeToAffineColimit K a ≫ f) := by
  change toKanHomotopyCategory.map (schemeToAffineColimit K a) ≫ affineRepresentedStage K Y a _ = _
  rw [affineRepresentedStage_class, Functor.map_comp]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
