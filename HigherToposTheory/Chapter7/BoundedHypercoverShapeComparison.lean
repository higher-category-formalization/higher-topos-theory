module

public import HigherToposTheory.Chapter7.BoundedHypercoverAugmentation
public import HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
public import HigherToposTheory.Chapter7.ToposShape.ProSpaceKanTests
public import HigherToposTheory.Chapter7.ToposShape.Accessibility
public import HigherToposTheory.Chapter7.ToposShape.ShapeMorphism
public import HigherToposTheory.Chapter7.HypercoverDisplayedColimit
public import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-! The varying comparison for the actual bounded hypercover diagram. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisLocalizedComparison

open FilteredDiagonalBaseChange SliceClassification HypercoverDisplayedColimit

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

private def displayedSpaceColimitUnit (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    AdjunctionUnitTransformation (spaceColimitFunctor I) (diagonalFunctor I spaces.{u}) :=
  colimitFunctorFromSection_spaceColimitDiagramSection I ▸
    colimitSectionUnit (spaceColimitDiagramSection I) (spaceColimitDiagramSection_restriction I)

private theorem sectionUnitEdge_eq_component {I Y : SSet.{u}}
    (s : functorSimplicialSet I Y ⟶ (colimitDiagrams I Y : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction I Y = 𝟙 _)
    {L : functorSimplicialSet I Y ⟶ Y} (hL : colimitFunctorIhom s = L)
    (v : (functorSimplicialSet I Y) _⦋0⦌) :
    (show AdjunctionUnitTransformation L (diagonalFunctor I Y) from
      hL ▸ colimitSectionUnit s hs).component v = sectionUnitEdge s hs hL v := by
  cases hL
  rfl

private theorem displayedSpaceColimitUnit_component (I : SSet.{u + 1})
    [FunctorToTypes.Small.{u} I] (v : (functorSimplicialSet I spaces.{u}) _⦋0⦌) :
    (displayedSpaceColimitUnit I).component v = spaceColimitUnit v :=
  sectionUnitEdge_eq_component _ _ _ _

private theorem displayedSpaceColimitUnit_isUnit (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    letI : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
    (displayedSpaceColimitUnit I).IsUnit := by
  let : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := colimitFunctorFromSection_isQuasicategoryLeftAdjoint I
    (C := spaces.{u}) (fun p ↦ exists_colimitDiagram_spaces p)
    (spaceColimitDiagramSection I) (spaceColimitDiagramSection_restriction I)
  rw [colimitFunctorFromSection_spaceColimitDiagramSection] at h
  apply h.isUnit_of_bijective_component_comp
  intro v x
  rw [displayedSpaceColimitUnit_component, ← colimitAdjunction_unit]
  let adj := spaceColimitSectionAdjunction I
  have hh := funext (fun f ↦
    Adjunction.homEquiv_unit adj (HomotopyCategory.mk v) (HomotopyCategory.mk x) f)
  exact hh ▸ (adj.homEquiv (HomotopyCategory.mk v) (HomotopyCategory.mk x)).bijective

/-- A coherent representative of the counit for the unit of the displayed colimit section. -/
def displayedSpaceColimitCounit (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    SSet.Homotopy (diagonalFunctor I spaces.{u} ≫ spaceColimitFunctor I) (𝟙 spaces.{u}) := by
  let : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (SliceClassification.exists_counit (displayedSpaceColimitUnit I)
    (displayedSpaceColimitUnit_isUnit I)).choose

/-- Applying colimit and then the displayed counit computes the inverse of the original
whole-diagram adjunction bijection. -/
theorem displayedSpaceColimitCounit_mate (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I]
    (v : (functorSimplicialSet I spaces.{u}) _⦋0⦌) (x : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk v ⟶
      (mapHomotopyCategory (diagonalFunctor I spaces.{u})).obj (HomotopyCategory.mk x)) :
    (mapHomotopyCategory (spaceColimitFunctor I)).map f ≫
      homMk (homEdge (displayedSpaceColimitCounit I) x) =
    ((spaceColimitSectionAdjunction I).homEquiv (HomotopyCategory.mk v)
      (HomotopyCategory.mk x)).symm f := by
  let : (functorSimplicialSet I spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let adj := spaceColimitSectionAdjunction I
  let col := spaceColimitFunctor I
  let δ := diagonalFunctor I spaces.{u}
  let x₀ := col.app (op ⦋0⦌) v
  let ε := displayedSpaceColimitCounit I
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((adj.homEquiv (HomotopyCategory.mk v) (HomotopyCategory.mk x)).symm f)
  have h' : f = homMk (spaceColimitUnit v) ≫ homMk (e.map δ) := by
    rw [← mapHomotopyCategory_map_homMk, ← colimitAdjunction_unit]
    exact ((Adjunction.homEquiv_unit adj (HomotopyCategory.mk v)
      (HomotopyCategory.mk x) (homMk e)).symm.trans
      ((congrArg (adj.homEquiv _ _) he).trans (Equiv.apply_symm_apply _ _))).symm
  have ht : homMk ((spaceColimitUnit v).map col) ≫ homMk (homEdge ε x₀) = 𝟙 _ := by
    have h := (SliceClassification.exists_counit (displayedSpaceColimitUnit I)
      (displayedSpaceColimitUnit_isUnit I)).choose_spec.1 v
    change homMk (((displayedSpaceColimitUnit I).component v).map col) ≫
      homMk (homEdge ε x₀) = 𝟙 _ at h
    rwa [displayedSpaceColimitUnit_component] at h
  have hn := homEdge_naturality ε e
  change homMk (e.map (δ ≫ col)) ≫ homMk (homEdge ε x) =
    homMk (homEdge ε x₀) ≫ homMk (e.map (𝟙 _)) at hn
  nth_rw 1 [h']
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    Category.assoc]
  change homMk ((spaceColimitUnit v).map col) ≫
    homMk (e.map (δ ≫ col)) ≫ homMk (homEdge ε x) = _
  rw [hn, ← Category.assoc, ht, Category.id_comp]
  simpa [he] using (congrArg homMk (show e.map (𝟙 _) = e from Edge.ext rfl))

/-- At a space vertex the coherent counit represents the ordinary counit of the displayed
adjunction, with the actual chosen colimit at its source. -/
theorem displayedSpaceColimitCounit_app (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I]
    (x : spaces.{u} _⦋0⦌) :
    homMk (homEdge (displayedSpaceColimitCounit I) x) =
      (spaceColimitSectionAdjunction I).counit.app (HomotopyCategory.mk x) := by
  have h := displayedSpaceColimitCounit_mate I
    ((diagonalFunctor I spaces.{u}).app (op ⦋0⦌) x) x (𝟙 _)
  rw [Adjunction.homEquiv_counit] at h
  let v := HomotopyCategory.mk ((diagonalFunctor I spaces.{u}).app (op ⦋0⦌) x)
  rw [(mapHomotopyCategory (spaceColimitFunctor I)).map_id v,
    Category.id_comp, Category.id_comp] at h
  exact h

end

end HigherToposTheory.HoyoisLocalizedComparison

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality ToposShape SliceClassification
open FilteredDiagonalBaseChange StrictHypercoverMapping LocalModelStructure
open HoyoisLocalizedComparison HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {X : C} (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

public abbrev namedShape : spaces.{u} ⟶ spaces.{u} :=
  let π := namedGlobalSections J hX a L ha hL haLex hLLex
  π.inverseImage ≫ π.pushforward

/-- A compatible family of bounded comparison cocones, with the actual bounded Yoneda diagram
as source and the named inverse-image global sections as constant target. -/
public abbrev BoundedCoefficientCylinder :=
  SSet.Homotopy (boundedMappingDiagram J X)
    (namedShape J hX a L ha hL haLex hLLex ≫ diagonalFunctor (BoundedMappingIndex J X) spaces.{u})

set_option backward.isDefEq.respectTransparency false in
private def boundedComparisonColimitLeg
    (H : BoundedCoefficientCylinder J hX a L ha hL haLex hLLex) :
    SSet.Homotopy (boundedMappingFunctor J X)
      ((namedShape J hX a L ha hL haLex hLLex ≫ diagonalFunctor (BoundedMappingIndex J X) spaces.{u}) ≫
        spaceColimitFunctor (BoundedMappingIndex J X)) :=
  simplicialHomotopyOfCylinder (H.h ≫ spaceColimitFunctor (BoundedMappingIndex J X))
    (by rw [← Category.assoc, H.h₀, boundedMappingFunctor_eq_spaceColimitFunctor])
    (by rw [← Category.assoc, H.h₁])

private def boundedShapeCounitLeg :
    SSet.Homotopy
      ((namedShape J hX a L ha hL haLex hLLex ≫ diagonalFunctor (BoundedMappingIndex J X) spaces.{u}) ≫
        spaceColimitFunctor (BoundedMappingIndex J X))
      (namedShape J hX a L ha hL haLex hLLex) :=
  let N := namedShape J hX a L ha hL haLex hLLex
  let E := homotopyPrecomp N (displayedSpaceColimitCounit (BoundedMappingIndex J X))
  simplicialHomotopyOfCylinder E.h (E.h₀.trans (Category.assoc ..).symm)
    (E.h₁.trans (Category.comp_id N))

/-- Whiskering a coherent coefficient cylinder with the mounted colimit functor and its counit
gives one natural transformation on the entire test-space category. -/
public def boundedNaturalComparison
    (H : BoundedCoefficientCylinder J hX a L ha hL haLex hLLex) :
    SSet.Homotopy (boundedMappingFunctor J X) (namedShape J hX a L ha hL haLex hLLex) :=
  (exists_homotopy_comp (boundedComparisonColimitLeg J hX a L ha hL haLex hLLex H)
    (boundedShapeCounitLeg J hX a L ha hL haLex hLLex)).choose

set_option backward.isDefEq.respectTransparency false in
/-- A component of the varying comparison is the mate at that vertex for the displayed
colimit adjunction. -/
public theorem boundedNaturalComparison_component
    (H : BoundedCoefficientCylinder J hX a L ha hL haLex hLLex) (k : spaces.{u} _⦋0⦌) :
    let v := (boundedMappingDiagram J X).app (op ⦋0⦌) k
    let x := (namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k
    homMk (homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex H) k) =
      eqToHom (congrArg (fun F : spaces.{u} ⟶ spaces.{u} ↦
        HomotopyCategory.mk (F.app (op ⦋0⦌) k))
        (boundedMappingFunctor_eq_spaceColimitFunctor J X)) ≫
      ((spaceColimitSectionAdjunction (BoundedMappingIndex J X)).homEquiv
        (HomotopyCategory.mk v) (HomotopyCategory.mk x)).symm (homMk (homEdge H k)) := by
  let col := spaceColimitFunctor (BoundedMappingIndex J X)
  let P := boundedComparisonColimitLeg J hX a L ha hL haLex hLLex H
  let E := boundedShapeCounitLeg J hX a L ha hL haLex hLLex
  have hp : (homEdge P k).edge = ((homEdge H k).map col).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, ← homEdge_homotopyPostcomp, homEdge_yoneda]
    rfl
  have he : (homEdge E k).edge =
      (homEdge (displayedSpaceColimitCounit (BoundedMappingIndex J X))
        ((namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k)).edge := by
    rw [← homEdge_homotopyPrecomp (namedShape J hX a L ha hL haLex hLLex)]
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    rfl
  let x := (namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k
  let b := congrArg (fun F : spaces.{u} ⟶ spaces.{u} ↦
    HomotopyCategory.mk (F.app (op ⦋0⦌) k)) (boundedMappingFunctor_eq_spaceColimitFunctor J X)
  have hp' : homMk (homEdge P k) =
      eqToHom b ≫ (mapHomotopyCategory col).map (homMk (homEdge H k)) := by
    have ht : homMk (homEdge P k) = eqToHom b ≫
        homMk ((homEdge H k).map col) ≫ eqToHom rfl :=
      HypercoverDisplayedColimit.homMk_transport (homEdge P k) ((homEdge H k).map col) hp
    exact ht.trans (congrArg (eqToHom b ≫ ·)
      ((Category.comp_id (homMk ((homEdge H k).map col))).trans
        (mapHomotopyCategory_map_homMk col (homEdge H k)).symm))
  have he' : homMk (homEdge E k) =
      homMk (homEdge (displayedSpaceColimitCounit (BoundedMappingIndex J X)) x) :=
    congrArg homMk (Edge.ext he)
  change homMk (homEdge (exists_homotopy_comp P E).choose k) = _
  refine ((exists_homotopy_comp P E).choose_spec k).symm.trans ?_
  refine (congrArg₂ (· ≫ ·) hp' he').trans ((Category.assoc ..).trans ?_)
  exact congrArg (eqToHom b ≫ ·) (displayedSpaceColimitCounit_mate _ _ x (homMk (homEdge H k)))

/-- The resulting edge is between the actual accessible left-exact functors. Passage to pro-spaces
reverses its direction. -/
public def boundedProComparison
    (H : BoundedCoefficientCylinder J hX a L ha hL haLex hLLex) :
    Edge (toposShape (namedGlobalSections J hX a L ha hL haLex hLLex)) (boundedProVertex J X) :=
  opEdge (proSpaceEdge (isProSpace_boundedMappingFunctor J X)
    (isProSpace_shapeFunctor _) ((functorSimplicialSetEdgeEquiv _ _).symm
      (boundedNaturalComparison J hX a L ha hL haLex hLLex H)))

/-- The remaining source comparison is a transformation on the actual bounded index times spaces.
It compares the bounded colimit-stage mapping family with the intrinsic presheaf mapping family. -/
public abbrev BoundedSourceTransport :=
  SSet.Homotopy (uncurry (boundedMappingDiagram J X)) (smallIntrinsicSource J X)

public def boundedCoefficientUnit :
    SSet.Homotopy (smallIntrinsicSource J X) (smallIntrinsicLocalized J X a L) :=
  simplicialHomotopyOfCylinder (smallIntrinsicCoefficientCylinder J X a L ha hL)
    (smallIntrinsicCoefficientCylinder_source J X a L ha hL)
    (smallIntrinsicCoefficientCylinder_target J X a L ha hL)

private theorem exists_boundedCoefficientComposite
    (source : BoundedSourceTransport J (X := X))
    (augmentation : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hAugmentation : ∀ k, IsIso (homMk (homEdge augmentation k))) :
    ∃ H : SSet.Homotopy (uncurry (boundedMappingDiagram J X))
        (uncurry (namedShape J hX a L ha hL haLex hLLex ≫
          diagonalFunctor (BoundedMappingIndex J X) spaces.{u})),
      natTransHom H ≫ natTransHom augmentation =
        natTransHom source ≫ natTransHom (boundedCoefficientUnit J a L ha hL) := by
  let : (functorSimplicialSet (BoundedMappingIndex J X ⊗ spaces.{u}) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : IsIso (natTransHom augmentation) := isIso_homMk_of_homEdge augmentation hAugmentation
  obtain ⟨H, hH⟩ := exists_natTransHom_eq
    ((natTransHom source ≫ natTransHom (boundedCoefficientUnit J a L ha hL)) ≫
      inv (natTransHom augmentation))
  exact ⟨H, by rw [hH, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- Compose the two-variable source and coefficient unit with the inverse of the augmentation
in the homotopy category of the entire product diagram. -/
public def boundedCoefficientComposite
    (source : BoundedSourceTransport J (X := X))
    (augmentation : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hAugmentation : ∀ k, IsIso (homMk (homEdge augmentation k))) :
    SSet.Homotopy (uncurry (boundedMappingDiagram J X))
      (uncurry (namedShape J hX a L ha hL haLex hLLex ≫
        diagonalFunctor (BoundedMappingIndex J X) spaces.{u})) :=
  (exists_boundedCoefficientComposite J hX a L ha hL haLex hLLex
    source augmentation hAugmentation).choose

/-- The chosen composite satisfies the original augmentation triangle on the whole product. -/
public theorem boundedCoefficientComposite_class
    (source : BoundedSourceTransport J (X := X))
    (augmentation : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hAugmentation : ∀ k, IsIso (homMk (homEdge augmentation k))) :
    natTransHom (boundedCoefficientComposite J hX a L ha hL haLex hLLex
        source augmentation hAugmentation) ≫ natTransHom augmentation =
      natTransHom source ≫ natTransHom (boundedCoefficientUnit J a L ha hL) :=
  (exists_boundedCoefficientComposite J hX a L ha hL haLex hLLex
    source augmentation hAugmentation).choose_spec

/-- The checked localization cylinder supplies the middle arrow in the original universe.
A coherent source comparison and a pointwise-invertible coherent augmentation give the
bounded coefficient cylinder. -/
public def boundedCoefficientCylinderOfTransport
    (source : BoundedSourceTransport J (X := X))
    (augmentation : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hAugmentation : ∀ k, IsIso (HomotopyCategory.homMk (homEdge augmentation k))) :
    BoundedCoefficientCylinder J hX a L ha hL haLex hLLex := by
  let H := curryHomotopy
    (boundedCoefficientComposite J hX a L ha hL haLex hLLex source augmentation hAugmentation)
  exact simplicialHomotopyOfCylinder H.h (H.h₀.trans (curry_uncurry _))
    (H.h₁.trans (curry_uncurry _))

/-- The exact pro-space morphism produced by the two coherent transport inputs. -/
public def boundedProComparisonOfTransport
    (source : BoundedSourceTransport J (X := X))
    (augmentation : BoundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (hAugmentation : ∀ k, IsIso (HomotopyCategory.homMk (homEdge augmentation k))) :
    Edge (toposShape (namedGlobalSections J hX a L ha hL haLex hLLex)) (boundedProVertex J X) :=
  boundedProComparison J hX a L ha hL haLex hLLex
    (boundedCoefficientCylinderOfTransport J hX a L ha hL haLex hLLex source augmentation hAugmentation)

/-- The comparison made with the actual printed-pairing source and named augmentation. -/
public def boundedActualCoefficientCylinder : BoundedCoefficientCylinder J hX a L ha hL haLex hLLex :=
  boundedCoefficientCylinderOfTransport J hX a L ha hL haLex hLLex
    (boundedSourceTransportViaPrintedPairing J X)
    (boundedAugmentationTransport J hX a L ha hL haLex hLLex)
    (boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex)

/-- The edge from the hypercomplete shape to the actual bounded hypercover pro-space. -/
public def boundedActualProComparison :
    Edge (toposShape (namedGlobalSections J hX a L ha hL haLex hLLex)) (boundedProVertex J X) :=
  boundedProComparison J hX a L ha hL haLex hLLex
    (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex)

/-- Detect equivalence of the specified pro-space edge on all Kan test spaces. -/
public theorem boundedActualProComparison_isIso_of_fixedTests
    (h : ∀ K : KanCat.{u}, IsIso (homMk
      (homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex
        (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex)) (spaces.ofKan K)))) :
    IsIso (homMk (boundedActualProComparison J hX a L ha hL haLex hLLex)) :=
  isIso_opProSpaceEdge_of_kanTests (isProSpace_boundedMappingFunctor J X)
    (isProSpace_shapeFunctor _) _ h

end

end HigherToposTheory.HoyoisTestSpaceNaturality
