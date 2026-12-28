module

public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedHypersheaves
public import HigherToposTheory.Chapter7.SmallEtaleHypercompleteShape
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence

/-! The shape of the derived affine hypersheaf model and the original bounded étale shape. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open HypercoverInitiality ToposShape

universe u

variable (X : Scheme.{u})

/-- The chosen geometric morphism supplied by the derived right Kan comparison. -/
def derivedAffineGeometricMorphism :
    GeometricMorphism.{u, u + 1} (hullHypersheaves X) (affineHypersheaves X) :=
  (exists_derivedAffineSectionsTransport X).choose

/-- The pushforward still compares the original affine and hull local model nerves. -/
theorem derivedAffineGeometricMorphism_models :
    AreHomotopic ((affineRanLocalNerve X ≫ (hullModels X).F) ≫
      (derivedAffineGeometricMorphism X).pushforward) (affineModels X).F :=
  (exists_derivedAffineSectionsTransport X).choose_spec.1

/-- The hull sections in the derived comparison are exactly the original bounded comparison's
sections. Both use the same reflectors and the representative of the identity étale scheme. -/
theorem hullHypersheafSections_eq_hypercompleteSections :
    hullHypersheafSections X = hypercompleteSections X := rfl

/-- The chosen morphism transports the named global sections and constant-space functors. -/
theorem derivedAffineGeometricMorphism_sections :
    AreHomotopic ((derivedAffineGeometricMorphism X).pushforward ≫
      (affineHypersheafSections X).pushforward) (hypercompleteSections X).pushforward ∧
    AreHomotopic ((affineHypersheafSections X).inverseImage ≫
      (derivedAffineGeometricMorphism X).inverseImage) (hypercompleteSections X).inverseImage := by
  rw [← hullHypersheafSections_eq_hypercompleteSections]
  exact (exists_derivedAffineSectionsTransport X).choose_spec.2

/-- The actual pushforward and inverse image of the derived morphism are homotopy inverses. -/
theorem derivedAffineGeometricMorphism_inverse :
    let p := derivedAffineGeometricMorphism X
    categoricalEquivalences p.pushforward ∧
      AreHomotopic (p.pushforward ≫ p.inverseImage) (𝟙 _) ∧
      AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 _) := by
  let p := derivedAffineGeometricMorphism X
  let : (affineHypersheaves X).Quasicategory := p.targetTopos.quasicategory_ambient
  let : (hullHypersheaves X).Quasicategory := p.sourceTopos.quasicategory_ambient
  have he : categoricalEquivalences (affineRanLocalNerve X ≫ (hullModels X).F) :=
    categoricalEquivalences.comp_mem _ _ (affineRanLocalNerve_categoricalEquivalence X)
      (hullModels X).heF
  have hp : categoricalEquivalences p.pushforward :=
    categoricalEquivalences.of_precomp _ _ he
      ((categoricalEquivalences_iff_of_areHomotopic (derivedAffineGeometricMorphism_models X)).2
        (affineModels X).heF)
  obtain ⟨q, hq, h₁, h₂⟩ :=
    exists_geometricMorphism_of_equivalence p.sourceTopos p.targetTopos hp
  have h : AreHomotopic p.inverseImage q.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage p q).1 (hq.symm ▸ .refl _)
  exact ⟨hp, (h.comp_left _).trans h₁, (h.comp_right _).trans h₂⟩

/-- The chosen derived geometric morphism is an equivalence, as detected by its actual model
comparison. -/
theorem categoricalEquivalences_derivedAffineGeometricMorphism :
    categoricalEquivalences (derivedAffineGeometricMorphism X).pushforward ∧
      categoricalEquivalences (derivedAffineGeometricMorphism X).inverseImage := by
  let p := derivedAffineGeometricMorphism X
  let : (affineHypersheaves X).Quasicategory := p.targetTopos.quasicategory_ambient
  let : (hullHypersheaves X).Quasicategory := p.sourceTopos.quasicategory_ambient
  obtain ⟨hp, h₁, h₂⟩ := derivedAffineGeometricMorphism_inverse X
  exact ⟨hp, (categoricalEquivalences_iff_exists_inverse _).2 ⟨p.pushforward,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩⟩

/-- The reverse geometric equivalence interchanges the pushforward and inverse image of the
chosen derived affine equivalence. -/
def derivedAffineInverseGeometricMorphism :
    GeometricMorphism.{u, u + 1} (affineHypersheaves X) (hullHypersheaves X) := by
  let p := derivedAffineGeometricMorphism X
  let : (affineHypersheaves X).Quasicategory := p.targetTopos.quasicategory_ambient
  let : (hullHypersheaves X).Quasicategory := p.sourceTopos.quasicategory_ambient
  exact ⟨p.targetTopos, p.sourceTopos, p.inverseImage, p.pushforward,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (derivedAffineGeometricMorphism_inverse X).2.1 (derivedAffineGeometricMorphism_inverse X).2.2,
    LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences
      (derivedAffineGeometricMorphism_inverse X).1⟩

/-- The shape map of the derived geometric morphism, with the original named sections. -/
def derivedAffineShapeMap :
    HomotopyCategory.mk (toposShape (hypercompleteSections X)) ⟶
      HomotopyCategory.mk (toposShape (affineHypersheafSections X)) :=
  shapeMap (derivedAffineGeometricMorphism X) (affineHypersheafSections X) (hypercompleteSections X)

/-- A geometric equivalence induces an isomorphism of shapes. -/
theorem isIso_derivedAffineShapeMap : IsIso (derivedAffineShapeMap X) :=
  (isShapeEquivalence_iff (derivedAffineGeometricMorphism X)
    (affineHypersheafSections X) (affineHypersheafSections X) (hypercompleteSections X)).1
    (isShapeEquivalence_of_categoricalEquivalences _ _
      (categoricalEquivalences_derivedAffineGeometricMorphism X).2)

/-- The reverse geometric equivalence induces the inverse of the named derived shape map. -/
theorem derivedAffineInverseGeometricMorphism_shapeMap :
    let := isIso_derivedAffineShapeMap X
    shapeMap (derivedAffineInverseGeometricMorphism X) (hypercompleteSections X)
      (affineHypersheafSections X) = inv (derivedAffineShapeMap X) := by
  let := isIso_derivedAffineShapeMap X
  apply (cancel_mono (derivedAffineShapeMap X)).1
  rw [IsIso.inv_hom_id]
  unfold derivedAffineShapeMap
  exact (shapeMap_comp (derivedAffineGeometricMorphism X) (derivedAffineInverseGeometricMorphism X)
    (affineHypersheafSections X) (hypercompleteSections X) (affineHypersheafSections X)).trans
    (shapeMap_id _ (derivedAffineGeometricMorphism_inverse X).2.2)

/-- Compare the affine shape with the original bounded hull using the inverse of the derived
shape map and the original directed hypercover edge. -/
def derivedAffineShapeIsoBounded :
    HomotopyCategory.mk (toposShape (affineHypersheafSections X)) ≅
      HomotopyCategory.mk (boundedProVertex (topology X) (⊤_ (Site X))) :=
  let := isIso_derivedAffineShapeMap X
  let := hypercompleteShapeComparison_isIso X
  (asIso (derivedAffineShapeMap X)).symm ≪≫
    asIso (HomotopyCategory.homMk (hypercompleteShapeComparison X))

/-- The affine-to-bounded comparison is the shape map of the reverse equivalence followed
by the original directed hypercover edge. -/
theorem derivedAffineShapeIsoBounded_hom :
    (derivedAffineShapeIsoBounded X).hom =
      shapeMap (derivedAffineInverseGeometricMorphism X) (hypercompleteSections X)
        (affineHypersheafSections X) ≫ HomotopyCategory.homMk (hypercompleteShapeComparison X) := by
  rw [derivedAffineInverseGeometricMorphism_shapeMap]
  rfl

/-- The derived shape map followed by the comparison is the original directed bounded edge. -/
theorem derivedAffineShapeMap_comp_isoBounded :
    derivedAffineShapeMap X ≫ (derivedAffineShapeIsoBounded X).hom =
      HomotopyCategory.homMk (hypercompleteShapeComparison X) := by
  let := isIso_derivedAffineShapeMap X
  let := hypercompleteShapeComparison_isIso X
  exact IsIso.hom_inv_id_assoc _ _

/-- Transporting back from the bounded hull and then from the affine shape recovers the
inverse of the original directed bounded edge. -/
theorem derivedAffineShapeIsoBounded_inv_comp :
    let := isIso_derivedAffineShapeMap X
    let := hypercompleteShapeComparison_isIso X
    (derivedAffineShapeIsoBounded X).inv ≫ inv (derivedAffineShapeMap X) =
      inv (HomotopyCategory.homMk (hypercompleteShapeComparison X)) := by
  let := isIso_derivedAffineShapeMap X
  let := hypercompleteShapeComparison_isIso X
  change (inv (HomotopyCategory.homMk (hypercompleteShapeComparison X)) ≫
    derivedAffineShapeMap X) ≫ inv (derivedAffineShapeMap X) = _
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The affine-to-ordinary comparison passes through the original bounded hull pro-space. -/
def derivedAffineShapeToOrdinaryShape :
    HomotopyCategory.mk (toposShape (affineHypersheafSections X)) ⟶
      HomotopyCategory.mk (toposShape (ordinarySections X)) :=
  (derivedAffineShapeIsoBounded X).hom ≫ boundedShapeToOrdinaryShape X

/-- After the derived shape map, the affine-to-ordinary comparison is the original
hypercompletion shape map. -/
theorem derivedAffineShapeMap_comp_toOrdinaryShape :
    derivedAffineShapeMap X ≫ derivedAffineShapeToOrdinaryShape X =
      shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X) := by
  rw [derivedAffineShapeToOrdinaryShape, ← Category.assoc,
    derivedAffineShapeMap_comp_isoBounded, comparison_comp_boundedShapeToOrdinaryShape]

/-- The affine-to-ordinary comparison is an isomorphism on any diagram of finitely truncated
test spaces. -/
theorem isIso_restrict_derivedAffineShapeToOrdinaryShape {I : SSet.{u + 1}}
    (j : I ⟶ spaces.{u})
    (hj : ∀ t : I _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (Opposite.op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map (derivedAffineShapeToOrdinaryShape X)) := by
  let := isIso_restrict_boundedShapeToOrdinaryShape X j hj
  rw [derivedAffineShapeToOrdinaryShape, Functor.map_comp]
  infer_instance

/-- On finitely truncated tests the literal apex of the chosen Postnikov cone presents the
derived affine shape. -/
def boundedShapeProtruncationIsoDerivedAffineShape :
    let P := boundedShapeProtruncation X
    let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
    HomotopyCategory.mk (P.cone.app (Opposite.op ⦋0⦌) (simplicialLeftConeVertex P.index)) ≅
      (mapHomotopyCategory r).obj (HomotopyCategory.mk (toposShape (affineHypersheafSections X))) :=
  let P := boundedShapeProtruncation X
  let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
  let v := boundedProVertex (topology X) (⊤_ (Site X))
  eqToIso ((congrArg HomotopyCategory.mk P.cone_apex).trans
      (mapHomotopyCategory_obj_mk r v).symm) ≪≫
    ((mapHomotopyCategory r).mapIso (derivedAffineShapeIsoBounded X)).symm

/-- Transporting the literal Postnikov apex to the affine shape preserves its original
comparison to ordinary étale shape on all finitely truncated tests. -/
theorem boundedShapeProtruncationIsoDerivedAffineShape_comp_toOrdinaryShape :
    let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
    (boundedShapeProtruncationIsoDerivedAffineShape X).hom ≫
      (mapHomotopyCategory r).map (derivedAffineShapeToOrdinaryShape X) =
      boundedShapeProtruncationToOrdinaryShape X := by
  dsimp only [boundedShapeProtruncationIsoDerivedAffineShape,
    derivedAffineShapeToOrdinaryShape, boundedShapeProtruncationToOrdinaryShape,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, eqToIso.hom]
  rw [Functor.map_comp, Category.assoc, ← Category.assoc
    ((mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)).map
      (derivedAffineShapeIsoBounded X).inv),
    ← Functor.map_comp, Iso.inv_hom_id]
  rw [(mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)).map_id,
    Category.id_comp]

end HigherToposTheory.SmallEtaleLimitSite
