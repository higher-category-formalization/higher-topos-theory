module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.OrdinaryBoundaryCone
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.RawBoundaryCone

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.OrdinaryBoundaryCone
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.RawBoundaryCone
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.DerivedBoundaryCochains
import all HigherToposTheory.Chapter6.SingularCochainDerivedSections
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison

public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated TopologicalSpace Opposite
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero FlasqueCohomology

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{0}}

local instance relativeComparisonGroupDerived : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance relativeComparisonSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _
local instance relativeComparisonOpenSectionsAdditive (U : Opens X) : (abelianOpenSections U).Additive := abelianOpenSections_additive U
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "Inc" => DerivedCategory.Plus.ι

local instance restrictDerivedPlus_commShift {U U' : Opens X} (i : U' ≤ U) :
    NatTrans.CommShift (restrictDerivedPlus i) ℤ :=
  inferInstanceAs (NatTrans.CommShift (actualOpenRestriction i).rightDerivedFunctorPlus ℤ)

private def flasqueConeEvaluationIso [PseudoMetrizableSpace X] (V U : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] :
    (Q₊).mapTriangle.obj (boundedConeTriangle (evaluatedBoundaryRestriction V U)) ≅
      (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.obj ((Q₊).mapTriangle.obj (boundedConeTriangle (boundaryCochainsRestrictionPlus V))) :=
  have h := boundedDerivedConeUnit_isIso (abelianOpenSections U) (boundaryCochainsRestrictionPlus V)
    (isIso_sectionsDerivedUnit U _ singularCochainComplexPlus_isFlasque)
    (isIso_sectionsDerivedUnit U _ (boundaryPlus_isFlasque V))
  @asIso _ _ _ _ _ h

set_option backward.isDefEq.respectTransparency false in
private theorem flasqueConeEvaluationIso_natural [PseudoMetrizableSpace X] (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] {U U' : Opens X} (i : U' ≤ U) :
    evaluatedBoundaryConeCut V i ≫ (flasqueConeEvaluationIso V U').hom =
      (flasqueConeEvaluationIso V U).hom ≫ (mapTrianglesNatTrans (restrictDerivedPlus i)).app
        ((Q₊).mapTriangle.obj (boundedConeTriangle (boundaryCochainsRestrictionPlus V))) :=
  boundedDerivedConeUnit_natural (actualOpenRestriction i) (boundaryCochainsRestrictionPlus V)

set_option backward.isDefEq.respectTransparency false in
private theorem mapTrianglesNatTrans_rotate {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (T : Triangle C) :
    (rotate D).map ((mapTrianglesNatTrans τ).app T) ≫ G.mapTriangleRotateIso.hom.app T =
      F.mapTriangleRotateIso.hom.app T ≫ (mapTrianglesNatTrans τ).app T.rotate := by
  ext : 1
  · change τ.app T.obj₂ ≫ 𝟙 _ = 𝟙 _ ≫ τ.app T.obj₂
    rw [Category.comp_id, Category.id_comp]
  · change τ.app T.obj₃ ≫ 𝟙 _ = 𝟙 _ ≫ τ.app T.obj₃
    rw [Category.comp_id, Category.id_comp]
  · change (τ.app T.obj₁)⟦(1 : ℤ)⟧' ≫ (G.commShiftIso (1 : ℤ)).inv.app T.obj₁ =
      (F.commShiftIso (1 : ℤ)).inv.app T.obj₁ ≫ τ.app (T.obj₁⟦(1 : ℤ)⟧)
    apply (cancel_mono ((G.commShiftIso (1 : ℤ)).hom.app T.obj₁)).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.assoc,
      ← NatTrans.shift_app_comm τ, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySectionTriangleRestriction_eq (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    ordinarySectionTriangleRestriction V i =
      (Inc).mapTriangle.map ((mapTrianglesNatTrans (restrictDerivedPlus i)).app (ordinaryBoundaryTriangle V)) := by
  ext : 1 <;> rfl

/-- The rotated ordinary section triangle computes the cone on the evaluated
boundary cochains, with the connecting map from the original Book sequence. -/
def ordinarySectionConeIso [PseudoMetrizableSpace X] (V U : Opens X) [PseudoMetrizableSpace (boundarySpace V)]
    (hX : QuasiIso (sheafAugmentation X)) (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    (ordinarySectionTriangle V U).rotate ≅
      (Inc).mapTriangle.obj ((Q₊).mapTriangle.obj (boundedConeTriangle (evaluatedBoundaryRestriction V U))) :=
  (Inc).mapTriangleRotateIso.app _ ≪≫ (Inc).mapTriangle.mapIso
    ((abelianOpenSections U).rightDerivedFunctorPlus.mapTriangleRotateIso.app _ ≪≫ (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.mapIso (ordinaryBoundaryFlasqueCone V hX hA) ≪≫
      (flasqueConeEvaluationIso V U).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The ordinary cone comparison commutes with actual restriction of opens. -/
theorem ordinarySectionConeIso_natural [PseudoMetrizableSpace X] (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] {U U' : Opens X} (i : U' ≤ U)
    (hX : QuasiIso (sheafAugmentation X)) (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    (rotate _).map (ordinarySectionTriangleRestriction V i) ≫
        (ordinarySectionConeIso V U' hX hA).hom =
      (ordinarySectionConeIso V U hX hA).hom ≫ (Inc).mapTriangle.map (evaluatedBoundaryConeCut V i) := by
  let τ := restrictDerivedPlus i
  let : NatTrans.CommShift τ ℤ := restrictDerivedPlus_commShift i
  let e := (ordinaryBoundaryFlasqueCone V hX hA).hom
  let m := (mapTrianglesNatTrans τ).app (ordinaryBoundaryTriangle V)
  have h := (mapTrianglesNatTrans τ).naturality e
  have hf : (mapTrianglesNatTrans τ).app _ ≫ (flasqueConeEvaluationIso V U').inv =
      (flasqueConeEvaluationIso V U).inv ≫ evaluatedBoundaryConeCut V i := by
    apply (cancel_epi (flasqueConeEvaluationIso V U).hom).mp
    rw [← Category.assoc, ← flasqueConeEvaluationIso_natural V i]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have H : (rotate _).map m ≫ (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangleRotateIso.hom.app (ordinaryBoundaryTriangle V) ≫
      (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangle.map e ≫ (flasqueConeEvaluationIso V U').inv =
    (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangleRotateIso.hom.app (ordinaryBoundaryTriangle V) ≫
      (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.map e ≫ (flasqueConeEvaluationIso V U).inv ≫ evaluatedBoundaryConeCut V i := by
    have hr := mapTrianglesNatTrans_rotate τ (ordinaryBoundaryTriangle V)
    change (rotate _).map m ≫ _ = _ at hr
    rw [reassoc_of% hr]
    change _ ≫ (mapTrianglesNatTrans τ).app (ordinaryBoundaryTriangle V).rotate ≫
      (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangle.map e ≫ _ = _
    have he : (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.map e ≫ (mapTrianglesNatTrans τ).app _ =
        (mapTrianglesNatTrans τ).app (ordinaryBoundaryTriangle V).rotate ≫ (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangle.map e := h
    rw [← reassoc_of% he, hf]
  let ι : DerivedCategory.Plus AddCommGrpCat.{0} ⥤ DerivedCategory AddCommGrpCat.{0} := Inc
  let B := ι.mapTriangle
  let S := derivedBoundarySectionTriangle V U
  let S' := derivedBoundarySectionTriangle V U'
  let α := ι.mapTriangleRotateIso.hom
  let c := (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangleRotateIso.hom.app (ordinaryBoundaryTriangle V) ≫
      (abelianOpenSections U).rightDerivedFunctorPlus.mapTriangle.map e ≫ (flasqueConeEvaluationIso V U).inv
  let c' := (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangleRotateIso.hom.app (ordinaryBoundaryTriangle V) ≫
      (abelianOpenSections U').rightDerivedFunctorPlus.mapTriangle.map e ≫ (flasqueConeEvaluationIso V U').inv
  have hm : ordinarySectionTriangleRestriction V i = B.map m := ordinarySectionTriangleRestriction_eq V i
  rw [hm]
  change (rotate _).map (B.map m) ≫ (α.app S' ≫ B.map c') =
    (α.app S ≫ B.map c) ≫ B.map (evaluatedBoundaryConeCut V i)
  have hn : (rotate _).map (B.map m) ≫ α.app S' =
      α.app S ≫ B.map ((rotate _).map m) := α.naturality m
  have hc : (rotate _).map m ≫ c' = c ≫ evaluatedBoundaryConeCut V i := by
    simpa only [c, c', Category.assoc] using H
  rw [← Category.assoc, hn, Category.assoc, ← B.map_comp, hc, B.map_comp, Category.assoc]

private def relativeRotatedIso [PseudoMetrizableSpace X] (V U : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)]
    (hX : QuasiIso (sheafAugmentation X)) (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    (ordinarySectionTriangle V U).rotate ≅ (singularPairTriangle (literalBoundaryPair V U)).rotate :=
  ordinarySectionConeIso V U hX hA ≪≫
    (Inc).mapTriangle.mapIso (rawBoundaryConeIso V U).symm ≪≫ (singularBoundaryConeIso V U).symm

set_option backward.isDefEq.respectTransparency false in
private theorem relativeRotatedIso_natural [PseudoMetrizableSpace X] (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] {U U' : Opens X} (i : U' ≤ U)
    (hX : QuasiIso (sheafAugmentation X)) (hA : QuasiIso (sheafAugmentation (boundarySpace V))) :
    (rotate _).map (ordinarySectionTriangleRestriction V i) ≫ (relativeRotatedIso V U' hX hA).hom =
      (relativeRotatedIso V U hX hA).hom ≫
        (rotate _).map (singularPairTriangleMap (literalBoundaryPairInclusion V i)) := by
  have hr : evaluatedBoundaryConeCut V i ≫ (rawBoundaryConeIso V U').inv =
      (rawBoundaryConeIso V U).inv ≫ rawBoundaryConeCut V i := by
    apply (cancel_epi (rawBoundaryConeIso V U).hom).mp
    rw [← Category.assoc, ← rawBoundaryConeIso_natural V i]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hs : (Inc).mapTriangle.map (rawBoundaryConeCut V i) ≫ (singularBoundaryConeIso V U').inv =
      (singularBoundaryConeIso V U).inv ≫ (rotate _).map
        (singularPairTriangleMap (literalBoundaryPairInclusion V i)) := by
    apply (cancel_epi (singularBoundaryConeIso V U).hom).mp
    rw [← Category.assoc, ← singularBoundaryConeIso_natural V i]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [relativeRotatedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% ordinarySectionConeIso_natural V i hX hA, ← Functor.map_comp_assoc, hr,
    Functor.map_comp, Category.assoc, hs]

/-- A coherent comparison on the full diagram of literal boundary pairs.
Its connecting morphism is the one attached to the original short exact sequences. -/
def naturalSectionComparison [PseudoMetrizableSpace X] (V : Opens X)
    [PseudoMetrizableSpace (boundarySpace V)] (hX : QuasiIso (sheafAugmentation X))
    (hA : QuasiIso (sheafAugmentation (boundarySpace V))) : NaturalSectionTriangleComparison V where
  map U := ((rotate _).preimageIso (relativeRotatedIso V U hX hA)).hom
  ambient_isIso U :=
    show IsIso ((Triangle.π₂.mapIso ((rotate _).preimageIso (relativeRotatedIso V U hX hA))).hom) from inferInstance
  boundary_isIso U :=
    show IsIso ((Triangle.π₃.mapIso ((rotate _).preimageIso (relativeRotatedIso V U hX hA))).hom) from inferInstance
  naturality {U U'} i := by
    let P := rotate (DerivedCategory AddCommGrpCat.{0})
    have hp (W : Opens X) : P.map (P.preimage (relativeRotatedIso V W hX hA).hom) =
        (relativeRotatedIso V W hX hA).hom := Functor.map_preimage P _
    apply P.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    change P.map (ordinarySectionTriangleRestriction V i) ≫ P.map
        (P.preimage (relativeRotatedIso V U' hX hA).hom) =
      P.map (P.preimage (relativeRotatedIso V U hX hA).hom) ≫
        P.map (singularPairTriangleMap (literalBoundaryPairInclusion V i))
    rw [hp, hp]
    exact relativeRotatedIso_natural V i hX hA

end HigherToposTheory.SingularCochainSheaf
