module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.DerivedBoundaryCochains
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.ExtensionSectionsIso
public import HigherToposTheory.Chapter6.SingularSmallChainSubdivision
public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.DerivedBoundaryCochains
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.AugmentationBoundaryMap
import all HigherToposTheory.Chapter6.SingularCochainSheafComparison
import all HigherToposTheory.Chapter6.SingularCochainDerivedSections

public noncomputable section

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero FlasqueCohomology

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{0}}
local notation "emb" => ComplexShape.embeddingUpNat

local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance (U : Opens X) : (abelianOpenSections U).Additive := abelianOpenSections_additive U

/-- The ordinary singular cochains on an open, considered in nonnegative
degrees of the bounded-below derived category. -/
abbrev rawOpenCochainsPlus (U : Opens X) : CochainComplex.Plus AddCommGrpCat.{0} :=
  ⟨(cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).extend emb, ⟨0, inferInstance⟩⟩

/-- Ordinary singular restriction along the actual map of preimage opens. -/
def rawBoundaryRestrictionPlus (V U : Opens X) :
    rawOpenCochainsPlus U ⟶ rawOpenCochainsPlus (boundaryOpen V U) :=
  ObjectProperty.homMk (extendMap (cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op) emb)

private def rawAmbientSectionMap (U : Opens X) :
    rawOpenCochainsPlus U ⟶
      (abelianOpenSections U).mapCochainComplexPlus.obj (singularCochainComplexPlus X) :=
  ObjectProperty.homMk (extendMap ((sectionComparison X).app (op U)) emb ≫
    (extendMapSectionsIso (abelianOpenSections U) (sheafComplex X)).inv)

private def rawBoundarySectionMap (V U : Opens X) :
    rawOpenCochainsPlus (boundaryOpen V U) ⟶
      (abelianOpenSections U).mapCochainComplexPlus.obj (pushedBoundaryCochainsPlus V) :=
  ObjectProperty.homMk (extendMap ((sectionComparison (boundarySpace V)).app (op (boundaryOpen V U))) emb ≫
    (extendMapSectionsIso (abelianOpenSections U) ((pushNat V).obj (sheafComplex (boundarySpace V)))).inv)

private theorem rawAmbientSectionMap_quasiIso [PseudoMetrizableSpace X] (U : Opens X) :
    QuasiIso (rawAmbientSectionMap U).hom :=
  quasiIso_comp _ _
    (hφ := (quasiIso_extendMap_iff _ _).2 (quasiIso_sectionComparison_of_pseudoMetrizableSpace X U))
    (hφ' := quasiIso_of_isIso (extendMapSectionsIso (abelianOpenSections U) (sheafComplex X)).inv)

private theorem rawBoundarySectionMap_quasiIso (V U : Opens X) [PseudoMetrizableSpace (boundarySpace V)] :
    QuasiIso (rawBoundarySectionMap V U).hom :=
  quasiIso_comp _ _
    (hφ := (quasiIso_extendMap_iff _ _).2
      (quasiIso_sectionComparison_of_pseudoMetrizableSpace (boundarySpace V) (boundaryOpen V U)))
    (hφ' := quasiIso_of_isIso (extendMapSectionsIso (abelianOpenSections U)
      ((pushNat V).obj (sheafComplex (boundarySpace V)))).inv)

set_option backward.isDefEq.respectTransparency false in
private theorem rawBoundarySection_square (V U : Opens X) :
    rawAmbientSectionMap U ≫ (abelianOpenSections U).mapCochainComplexPlus.map
      (boundaryCochainsRestrictionPlus V) =
    rawBoundaryRestrictionPlus V U ≫ rawBoundarySectionMap V U := by
  apply ObjectProperty.hom_ext
  let f := boundaryInclusion V
  let F := abelianOpenSections U
  let g := sheafCochainDirectImageMap f
  let e := extendMapSectionsIso F (sheafComplex X)
  let e' := extendMapSectionsIso F ((pushNat V).obj (sheafComplex (boundarySpace V)))
  have h : (F.mapHomologicalComplex (.up ℤ)).map (extendMap g emb) ≫ e'.hom =
      e.hom ≫ extendMap (sectionDirectImageMap f U) emb :=
    extendMapSectionsIso_natural F g
  change (extendMap ((sectionComparison X).app (op U)) emb ≫ e.inv) ≫
      (F.mapHomologicalComplex (.up ℤ)).map (extendMap g emb) =
    extendMap (cochainFunctor.map (preimageOpenMap f U).op) emb ≫
      extendMap ((sectionComparison (boundarySpace V)).app (op (boundaryOpen V U))) emb ≫ e'.inv
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← extendMap_comp, ← extendMap_comp, sectionComparison_preimageOpen]

/-- Raw singular cochains identify the ambient vertex of the ordinary
derived boundary triangle. -/
def rawAmbientDerivedSectionsIso (V U : Opens X) [PseudoMetrizableSpace X]
    (h : QuasiIso (sheafAugmentation X)) :
    DerivedCategory.Plus.Q.obj (rawOpenCochainsPlus U) ≅ (derivedBoundarySectionTriangle V U).obj₂ :=
  have : IsIso (DerivedCategory.Plus.Q.map (rawAmbientSectionMap U)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (rawAmbientSectionMap_quasiIso U)
  asIso (DerivedCategory.Plus.Q.map (rawAmbientSectionMap U)) ≪≫ bookAmbientDerivedSectionsIso V U h

/-- Raw singular cochains on the literal relative open identify the boundary
vertex of the ordinary derived boundary triangle. -/
def rawBoundaryDerivedSectionsIso (V U : Opens X) [PseudoMetrizableSpace (boundarySpace V)]
    (h : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.obj (rawOpenCochainsPlus (boundaryOpen V U)) ≅
      (derivedBoundarySectionTriangle V U).obj₃ :=
  have : IsIso (DerivedCategory.Plus.Q.map (rawBoundarySectionMap V U)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (rawBoundarySectionMap_quasiIso V U)
  asIso (DerivedCategory.Plus.Q.map (rawBoundarySectionMap V U)) ≪≫ bookBoundaryDerivedSectionsIso V U h

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary derived section restriction is the ordinary singular
cochain restriction under the two actual comparison isomorphisms. -/
theorem rawDerivedSections_restriction (V U : Opens X) [PseudoMetrizableSpace X]
    [PseudoMetrizableSpace (boundarySpace V)]
    (hX : QuasiIso (sheafAugmentation X))
    (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.map (rawBoundaryRestrictionPlus V U) ≫ (rawBoundaryDerivedSectionsIso V U hA).hom =
      (rawAmbientDerivedSectionsIso V U hX).hom ≫ (derivedBoundarySectionTriangle V U).mor₂ := by
  simp only [rawBoundaryDerivedSectionsIso, rawAmbientDerivedSectionsIso, Iso.trans_hom, asIso_hom,
    Category.assoc, ← bookDerivedSections_restriction V U hX hA]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, rawBoundarySection_square]

private def singularBoundaryCochainsIso (V U : Opens X) :
    cochainFunctor.obj (op ((Opens.toTopCat (boundarySpace V)).obj (boundaryOpen V U))) ≅
      (singularPairCochainSequence (literalBoundaryPair V U)).X₃ :=
  cochainFunctor.mapIso ((TopCat.isoOfHomeo (literalBoundaryPairHomeomorph V U)).op)

private theorem singularBoundaryCochainsIso_restriction (V U : Opens X) :
    cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op ≫
      (singularBoundaryCochainsIso V U).hom =
      (singularPairCochainSequence (literalBoundaryPair V U)).g := by
  change cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op ≫
      cochainFunctor.map (TopCat.isoOfHomeo (literalBoundaryPairHomeomorph V U)).hom.op =
    cochainFunctor.map (literalBoundaryPair V U).map.op
  rw [← Functor.map_comp, ← op_comp]
  congr 2

private def singularBoundaryCochainsDerivedIso (V U : Opens X) :
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (rawOpenCochainsPlus (boundaryOpen V U))) ≅
      (singularPairTriangle (literalBoundaryPair V U)).obj₃ :=
  DerivedCategory.Q.mapIso (((emb).extendFunctor _).mapIso (singularBoundaryCochainsIso V U))

private theorem singularBoundaryCochainsDerivedIso_restriction (V U : Opens X) :
    DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (rawBoundaryRestrictionPlus V U)) ≫
      (singularBoundaryCochainsDerivedIso V U).hom =
        (singularPairTriangle (literalBoundaryPair V U)).mor₂ := by
  change DerivedCategory.Q.map (((emb).extendFunctor _).map
      (cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op)) ≫
    DerivedCategory.Q.map (((emb).extendFunctor _).map (singularBoundaryCochainsIso V U).hom) =
      DerivedCategory.Q.map (((emb).extendFunctor _).map (singularPairCochainSequence (literalBoundaryPair V U)).g)
  rw [← Functor.map_comp, ← Functor.map_comp, singularBoundaryCochainsIso_restriction]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The absolute comparison for the actual singular pair identifies the
bounded-below right-derived restriction along its literal inclusion. -/
def absoluteSectionComparison_singular (V U : Opens X) [PseudoMetrizableSpace X]
    [PseudoMetrizableSpace (boundarySpace V)]
    (hX : QuasiIso (sheafAugmentation X)) (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    AbsoluteSectionComparison V U where
  ambient := (DerivedCategory.Plus.ι.mapIso (rawAmbientDerivedSectionsIso V U hX)).symm
  boundary := (DerivedCategory.Plus.ι.mapIso (rawBoundaryDerivedSectionsIso V U hA)).symm ≪≫
    singularBoundaryCochainsDerivedIso V U
  restriction := by
    have h := congrArg (DerivedCategory.Plus.ι.map) (rawDerivedSections_restriction V U hX hA)
    simp only [Functor.map_comp] at h
    let a := DerivedCategory.Plus.ι.mapIso (rawAmbientDerivedSectionsIso V U hX)
    let b := DerivedCategory.Plus.ι.mapIso (rawBoundaryDerivedSectionsIso V U hA)
    let e := singularBoundaryCochainsDerivedIso V U
    let g := DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (rawBoundaryRestrictionPlus V U))
    change g ≫ b.hom = a.hom ≫ (ordinarySectionTriangle V U).mor₂ at h
    change (ordinarySectionTriangle V U).mor₂ ≫ b.inv ≫ e.hom = a.inv ≫
      (singularPairTriangle (literalBoundaryPair V U)).mor₂
    rw [← singularBoundaryCochainsDerivedIso_restriction, ← Category.assoc a.inv g e.hom,
      ← Category.assoc (ordinarySectionTriangle V U).mor₂ b.inv e.hom]
    refine congrArg (fun t : (ordinarySectionTriangle V U).obj₂ ⟶ _ ↦ t ≫ e.hom) ?_
    apply (cancel_mono b.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]

/-- The restriction of raw cochains induced by an inclusion of opens. -/
def restrictRawCochainsPlus {U U' : Opens X} (i : U' ≤ U) :
    rawOpenCochainsPlus U ⟶ rawOpenCochainsPlus U' :=
  ObjectProperty.homMk (extendMap (cochainFunctor.map ((Opens.toTopCat X).map (homOfLE i)).op) emb)

set_option backward.isDefEq.respectTransparency false in
private theorem rawAmbientSectionMap_natural {U U' : Opens X} (i : U' ≤ U) :
    restrictRawCochainsPlus i ≫ rawAmbientSectionMap U' =
      rawAmbientSectionMap U ≫ (restrictComplexPlus i).app (singularCochainComplexPlus X) := by
  apply ObjectProperty.hom_ext
  let τ := (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map (homOfLE i).op
  let e := extendMapSectionsIso (abelianOpenSections U) (sheafComplex X)
  let e' := extendMapSectionsIso (abelianOpenSections U') (sheafComplex X)
  have h : (τ.mapHomologicalComplex (.up ℤ)).app ((sheafComplex X).extend emb) ≫ e'.hom =
      e.hom ≫ extendMap ((τ.mapHomologicalComplex (.up ℕ)).app (sheafComplex X)) emb :=
    extendMapSectionsIso_natural_functor τ (sheafComplex X)
  change extendMap (cochainFunctor.map ((Opens.toTopCat X).map (homOfLE i)).op) emb ≫
      extendMap ((sectionComparison X).app (op U')) emb ≫ e'.inv =
    (extendMap ((sectionComparison X).app (op U)) emb ≫ e.inv) ≫
      (τ.mapHomologicalComplex (.up ℤ)).app ((sheafComplex X).extend emb)
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← extendMap_comp, ← extendMap_comp, sectionComparison_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rawBoundarySectionMap_natural (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    restrictRawCochainsPlus ((Opens.map (boundaryInclusion V)).monotone i) ≫ rawBoundarySectionMap V U' =
      rawBoundarySectionMap V U ≫ (restrictComplexPlus i).app (pushedBoundaryCochainsPlus V) := by
  apply ObjectProperty.hom_ext
  let A := boundarySpace V
  let f := boundaryInclusion V
  let j : boundaryOpen V U' ⟶ boundaryOpen V U := (Opens.map f).map (homOfLE i)
  let τ := (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map (homOfLE i).op
  let L := (pushNat V).obj (sheafComplex A)
  let e := extendMapSectionsIso (abelianOpenSections U) L
  let e' := extendMapSectionsIso (abelianOpenSections U') L
  have h : (τ.mapHomologicalComplex (.up ℤ)).app (L.extend emb) ≫ e'.hom =
      e.hom ≫ extendMap ((τ.mapHomologicalComplex (.up ℕ)).app L) emb :=
    extendMapSectionsIso_natural_functor τ L
  change extendMap (cochainFunctor.map ((Opens.toTopCat A).map j).op) emb ≫
      extendMap ((sectionComparison A).app (op (boundaryOpen V U'))) emb ≫ e'.inv =
    (extendMap ((sectionComparison A).app (op (boundaryOpen V U))) emb ≫ e.inv) ≫
      (τ.mapHomologicalComplex (.up ℤ)).app (L.extend emb)
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← extendMap_comp, ← extendMap_comp, sectionComparison_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from actual raw cochains respects open restriction in the ambient space. -/
theorem rawAmbientDerivedSectionsIso_natural (V : Opens X) [PseudoMetrizableSpace X]
    {U U' : Opens X} (i : U' ≤ U) (h : QuasiIso (sheafAugmentation X)) :
    DerivedCategory.Plus.Q.map (restrictRawCochainsPlus i) ≫ (rawAmbientDerivedSectionsIso V U' h).hom =
      (rawAmbientDerivedSectionsIso V U h).hom ≫
        (restrictDerivedPlus i).app (ordinaryBoundaryTriangle V).obj₂ := by
  simp only [rawAmbientDerivedSectionsIso, Iso.trans_hom, asIso_hom, Category.assoc,
    ← bookAmbientDerivedSectionsIso_natural V i h]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    rawAmbientSectionMap_natural]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from actual raw cochains respects open restriction in the boundary. -/
theorem rawBoundaryDerivedSectionsIso_natural (V : Opens X) [PseudoMetrizableSpace (boundarySpace V)]
    {U U' : Opens X} (i : U' ≤ U) (h : QuasiIso (sheafAugmentation (boundarySpace V))) :
    DerivedCategory.Plus.Q.map (restrictRawCochainsPlus ((Opens.map (boundaryInclusion V)).monotone i)) ≫
        (rawBoundaryDerivedSectionsIso V U' h).hom =
      (rawBoundaryDerivedSectionsIso V U h).hom ≫
        (restrictDerivedPlus i).app (ordinaryBoundaryTriangle V).obj₃ := by
  simp only [rawBoundaryDerivedSectionsIso, Iso.trans_hom, asIso_hom, Category.assoc,
    ← bookBoundaryDerivedSectionsIso_natural V i h]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    rawBoundarySectionMap_natural]

end HigherToposTheory.SingularCochainSheaf
