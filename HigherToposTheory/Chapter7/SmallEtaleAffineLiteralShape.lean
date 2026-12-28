module

public import HigherToposTheory.Chapter7.SmallEtaleAffineLiteralHypersheaves
public import HigherToposTheory.Chapter7.SmallEtaleAffineDerivedShape
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence

/-! The geometric shape maps of literal affine hypersheaf restriction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.ToposShape

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- The geometric equivalence with exactly the literal hypersheaf restriction as pushforward. -/
def literalAffineGeometricMorphism :
    GeometricMorphism.{u, u + 1} (hullHypersheaves X) (affineHypersheaves X) :=
  (exists_literalAffineSectionsTransport X).choose

/-- The geometric pushforward is the original corestriction of presheaf restriction. -/
theorem literalAffineGeometricMorphism_pushforward :
    (literalAffineGeometricMorphism X).pushforward = literalAffineHypersheafRestriction X :=
  (exists_literalAffineSectionsTransport X).choose_spec.1

/-- Transport for the original named sections and constant-space functors. -/
theorem literalAffineGeometricMorphism_sections :
    let p := literalAffineGeometricMorphism X
    let q := affineHypersheafSections X
    let h := hypercompleteSections X
    AreHomotopic (p.pushforward ≫ q.pushforward) h.pushforward ∧
      AreHomotopic (q.inverseImage ≫ p.inverseImage) h.inverseImage ∧
      AreHomotopic (h.inverseImage ≫ p.pushforward) q.inverseImage := by
  rw [← hullHypersheafSections_eq_hypercompleteSections]
  exact (exists_literalAffineSectionsTransport X).choose_spec.2

/-- The two geometric morphisms agree on the derived right Kan comparison. Its categorical
equivalence identifies their pushforwards, and then their inverse images. -/
theorem literalAffineGeometricMorphism_homotopic_derived :
    let p := literalAffineGeometricMorphism X
    let d := derivedAffineGeometricMorphism X
    AreHomotopic p.pushforward d.pushforward ∧ AreHomotopic p.inverseImage d.inverseImage := by
  let p := literalAffineGeometricMorphism X
  let d := derivedAffineGeometricMorphism X
  let E := affineRanLocalNerve X ≫ (hullModels X).F
  let : (bifibrantNerve (affineModels X).M).Quasicategory :=
    bifibrantNerve_localModel_quasicategory _ _ (affineModels X).hMcof (affineModels X).hMw
  let : (hullHypersheaves X).Quasicategory := p.sourceTopos.quasicategory_ambient
  have hE : categoricalEquivalences E :=
    categoricalEquivalences.comp_mem _ _ (affineRanLocalNerve_categoricalEquivalence X)
      (hullModels X).heF
  have h : AreHomotopic (E ≫ p.pushforward) (E ≫ d.pushforward) :=
    ((literalAffineGeometricMorphism_pushforward X).symm ▸
      literalAffineHypersheafRestriction_derived X).trans
        (derivedAffineGeometricMorphism_models X).symm
  obtain ⟨g, _, hg⟩ := (categoricalEquivalences_iff_exists_inverse E).1 hE
  have e : AreHomotopic (g ≫ E) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  have hp : AreHomotopic p.pushforward d.pushforward := by
    simpa only [Category.assoc, Category.id_comp] using
      (e.comp_right p.pushforward).symm.trans ((h.comp_left g).trans (e.comp_right d.pushforward))
  exact ⟨hp, (p.areHomotopic_pushforward_iff_inverseImage d).1 hp⟩

/-- The forward shape map uses the literal geometric pushforward and the named sections. -/
def literalAffineShapeMap :
    HomotopyCategory.mk (toposShape (hypercompleteSections X)) ⟶
      HomotopyCategory.mk (toposShape (affineHypersheafSections X)) :=
  shapeMap (literalAffineGeometricMorphism X) (affineHypersheafSections X) (hypercompleteSections X)

/-- The literal geometric morphism induces exactly the derived morphism of shapes. -/
theorem literalAffineShapeMap_eq_derived :
    literalAffineShapeMap X = derivedAffineShapeMap X :=
  shapeMap_congr _ _ (derivedAffineGeometricMorphism X)
    (literalAffineGeometricMorphism_homotopic_derived X).2

/-- The actual geometric shape map of literal restriction is an isomorphism. -/
theorem isIso_literalAffineShapeMap : IsIso (literalAffineShapeMap X) :=
  (literalAffineShapeMap_eq_derived X).symm ▸ isIso_derivedAffineShapeMap X

/-- The literal geometric equivalence in the reverse direction, with literal restriction
as its inverse image. -/
def literalAffineInverseGeometricMorphism :
    GeometricMorphism.{u, u + 1} (affineHypersheaves X) (hullHypersheaves X) := by
  let p := literalAffineGeometricMorphism X
  let : (affineHypersheaves X).Quasicategory := p.targetTopos.quasicategory_ambient
  let : (hullHypersheaves X).Quasicategory := p.sourceTopos.quasicategory_ambient
  have h := literalAffineGeometricMorphism_homotopic_derived X
  have hd := derivedAffineGeometricMorphism_inverse X
  have hp : categoricalEquivalences p.pushforward :=
    (literalAffineGeometricMorphism_pushforward X).symm ▸
      literalAffineHypersheafRestriction_categoricalEquivalence X
  exact ⟨p.targetTopos, p.sourceTopos, p.inverseImage, p.pushforward,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((h.1.comp_right p.inverseImage).trans ((h.2.comp_left _).trans hd.2.1))
      ((h.2.comp_right p.pushforward).trans ((h.1.comp_left _).trans hd.2.2)),
    LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences hp⟩

/-- The inverse image in the reverse geometric equivalence is literally affine restriction. -/
theorem literalAffineInverseGeometricMorphism_inverseImage :
    (literalAffineInverseGeometricMorphism X).inverseImage = literalAffineHypersheafRestriction X :=
  literalAffineGeometricMorphism_pushforward X

/-- The reverse geometric shape map agrees with the inverse of the forward literal map. -/
theorem literalAffineInverseGeometricMorphism_shapeMap :
    let := isIso_literalAffineShapeMap X
    shapeMap (literalAffineInverseGeometricMorphism X) (hypercompleteSections X)
      (affineHypersheafSections X) = inv (literalAffineShapeMap X) := by
  let := isIso_literalAffineShapeMap X
  let := isIso_derivedAffineShapeMap X
  have h : shapeMap (literalAffineInverseGeometricMorphism X) (hypercompleteSections X)
      (affineHypersheafSections X) =
      shapeMap (derivedAffineInverseGeometricMorphism X) (hypercompleteSections X)
        (affineHypersheafSections X) :=
    shapeMap_congr _ _ _ (literalAffineGeometricMorphism_homotopic_derived X).1
  apply (cancel_mono (literalAffineShapeMap X)).1
  rw [IsIso.inv_hom_id, h, literalAffineShapeMap_eq_derived,
    derivedAffineInverseGeometricMorphism_shapeMap, IsIso.inv_hom_id]

end HigherToposTheory.SmallEtaleLimitSite
