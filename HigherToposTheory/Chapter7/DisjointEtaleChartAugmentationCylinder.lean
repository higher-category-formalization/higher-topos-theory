module

public import HigherToposTheory.Chapter7.DisjointEtaleComponentMapping
import all HigherToposTheory.Chapter7.DisjointEtaleComponentMapping
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction

/-! The actual chart augmentation, as an invertible arrow of the coherent
diagram category with its evaluation at each original chart stage. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification
open HigherToposTheory.LocalModelStructure
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

@[expose] def chartAugmentation (Y : KanCat.{u}) :
    discreteMappingDiagram K Y ⟶ chartComponentMappingDiagram K Y :=
  chartDiscreteToAffineMapping K Y ≫ chartAffineToComponentMapping K Y

private abbrev chartMapLift {D : Type (u + 1)} [Category.{u} D]
    {F G : D ⥤ KanCat.{u}} (α : F ⟶ G) :=
  Functor.whiskerRight (Functor.whiskerLeft AsSmall.down α)
    (AsSmall.up : KanCat.{u} ⥤ AsSmall.{u + 1} KanCat.{u})

private def chartMapCylinder {D : Type (u + 1)} [Category.{u} D]
    {F G : D ⥤ KanCat.{u}} (α : F ⟶ G) :
    SSet.Homotopy (mappingSpaceDiagram F) (mappingSpaceDiagram G) :=
  homotopyPostcomp liftedKanOrdinaryNerve (nerveNatTransHomotopy (chartMapLift α))

set_option backward.isDefEq.respectTransparency false in
private theorem chartMapCylinder_leg {D : Type (u + 1)} [Category.{u} D]
    {F G : D ⥤ KanCat.{u}} (α : F ⟶ G) (v : (nerve (AsSmall.{u + 1} D)) _⦋0⦌) :
    (homEdge (chartMapCylinder α) v).edge =
      ULift.up (spacesEdgeOfHom (α.app (AsSmall.down.obj (v.obj 0)))).edge := by
  let E := AsSmall.{u + 1} KanCat.{u}
  let a := AsSmall.down.obj (v.obj 0)
  let m := ComposableArrows.mk₁ ((chartMapLift α).app (v.obj 0))
  have hm : ((AsSmall.down : E ⥤ KanCat.{u}).mapComposableArrows 1).obj m =
      ComposableArrows.mk₁ ((α).app a) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hc : (chartMapCylinder α).h =
      nerveNatTransCylinder (chartMapLift α) ≫ liftedKanOrdinaryNerve := by
    unfold chartMapCylinder
    change (nerveNatTransHomotopy _).h ≫ liftedKanOrdinaryNerve = _
    rw [nerveNatTransHomotopy_h]
  calc
    _ = cylinderEdge (chartMapCylinder α).h v :=
      (Equiv.apply_symm_apply _ _).symm.trans
        (congrArg SSet.yonedaEquiv (homEdge_yoneda (chartMapCylinder α) v))
    _ = _ := by
      rw [hc, cylinderEdge_comp, WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder]
      exact congrArg (fun c ↦
        (upSpaces.map (ordinaryToSimplicialNerve KanCat.{u})).app (op ⦋1⦌) c)
        ((nerveAsSmallIso_inv_app _ _).trans (congrArg ULift.up hm))

/-- The cylinder of the composite of the two actual strict chart maps. -/
def chartAugmentationCylinder (Y : KanCat.{u}) :
    SSet.Homotopy (mappingSpaceDiagram (discreteMappingDiagram K Y))
      (mappingSpaceDiagram (chartComponentMappingDiagram K Y)) :=
  chartMapCylinder (chartAugmentation K Y)

/-- The evaluated vertical edge of the cylinder is the actual augmentation
on test mapping spaces, with both endpoints in the original diagram. -/
theorem chartAugmentationCylinder_leg (Y : KanCat.{u})
    (v : (nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)) _⦋0⦌) :
    (homEdge (chartAugmentationCylinder K Y) v).edge =
      ULift.up (spacesEdgeOfHom ((chartAugmentation K Y).app (AsSmall.down.obj (v.obj 0)))).edge :=
  chartMapCylinder_leg (chartAugmentation K Y) v

set_option backward.isDefEq.respectTransparency false in
theorem chartAugmentationCylinder_leg_isIso (Y : KanCat.{u})
    (v : (nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)) _⦋0⦌) :
    IsIso (homMk (homEdge (chartAugmentationCylinder K Y) v)) := by
  let a := AsSmall.down.obj (v.obj 0)
  let p := (chartDiscreteToAffineMapping K Y).app a
  let q := (chartAffineToComponentMapping K Y).app a
  let e := spacesEdgeOfHom (p ≫ q)
  let : (upSpaces.obj spaces.{u}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have h : simplicialGeometricWeakEquivalences (p ≫ q).hom :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (chartDiscreteToAffineMapping_weakEquivalence K Y a)
      (chartAffineToComponentMapping_weakEquivalence K Y a)
  let : IsIso (homMk e) := (isIso_homMk_spacesEdgeOfHom_iff (p ≫ q)).2 h
  have he : IsIso ((homotopyCategoryULiftUp.{u + 1} spaces.{u}).map (homMk e)) :=
    (homotopyCategoryULiftUp.{u + 1} spaces.{u}).map_isIso _
  rw [homotopyCategoryULiftUp_map] at he
  exact isIso_homMk_of_edge_eq (edgeULiftUp e) _
    (chartAugmentationCylinder_leg K Y v).symm he

/-- A coherent inverse to the original chart augmentation. Its legs are the
two-sided inverses of the actual augmentation at every original stage. -/
theorem exists_chartAugmentationInverse (Y : KanCat.{u}) :
    ∃ H : SSet.Homotopy (mappingSpaceDiagram (chartComponentMappingDiagram K Y))
        (mappingSpaceDiagram (discreteMappingDiagram K Y)),
      ∀ v, homMk (homEdge (chartAugmentationCylinder K Y) v) ≫ homMk (homEdge H v) = 𝟙 _ ∧
        homMk (homEdge H v) ≫ homMk (homEdge (chartAugmentationCylinder K Y) v) = 𝟙 _ := by
  let : (upSpaces.obj spaces.{u}).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨H, h⟩ := exists_homotopy_inverse (chartAugmentationCylinder K Y)
    (chartAugmentationCylinder_leg_isIso K Y)
  refine ⟨H, fun v ↦ ⟨h v, ?_⟩⟩
  let := chartAugmentationCylinder_leg_isIso K Y v
  apply (cancel_epi (homMk (homEdge (chartAugmentationCylinder K Y) v))).1
  rw [← Category.assoc, h v, Category.id_comp, Category.comp_id]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
