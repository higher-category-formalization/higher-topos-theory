module

public import HigherToposTheory.Chapter6.DerivedProperBaseChange.BoundedConeEvaluation
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.ShortExactSecondCone
public import HigherToposTheory.Chapter6.DerivedProperBaseChange.RawDerivedBoundary

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.RawDerivedBoundary
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.DerivedBoundaryCochains
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison

public noncomputable section

open CochainComplex.mappingCone
open CategoryTheory HomologicalComplex TopologicalSpace Opposite Pretriangulated
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero

namespace HigherToposTheory.SingularCochainSheaf

variable {X : TopCat.{0}}

local instance rawConeGroupDerived : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
local instance rawConeSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf AddCommGrpCat.{0}) := HasDerivedCategory.standard _
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "emb" => ComplexShape.embeddingUpNat
local instance rawConeOpenSectionsAdditive (U : Opens X) : (abelianOpenSections U).Additive := abelianOpenSections_additive U

abbrev evaluatedBoundaryRestriction (V U : Opens X) :=
  (abelianOpenSections U).mapCochainComplexPlus.map (boundaryCochainsRestrictionPlus V)

private abbrev actualOpenRestriction {U U' : Opens X} (i : U' ≤ U) :
    abelianOpenSections U ⟶ abelianOpenSections U' :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
    (homOfLE i).op

/-- The triangle map on evaluated boundary cochains for a shrinking of opens. -/
def evaluatedBoundaryConeCut (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    (Q₊).mapTriangle.obj (boundedConeTriangle (evaluatedBoundaryRestriction V U)) ⟶
      (Q₊).mapTriangle.obj (boundedConeTriangle (evaluatedBoundaryRestriction V U')) :=
  (Q₊).mapTriangle.map (boundedConeTriangleMap
    ((restrictComplexPlus i).app (singularCochainComplexPlus X))
    ((restrictComplexPlus i).app (pushedBoundaryCochainsPlus V))
    ((restrictComplexPlus i).naturality (boundaryCochainsRestrictionPlus V)))

set_option maxHeartbeats 700000 in
private theorem rawBoundaryCut_square (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    rawBoundaryRestrictionPlus V U ≫
        restrictRawCochainsPlus ((Opens.map (boundaryInclusion V)).monotone i) =
      restrictRawCochainsPlus i ≫ rawBoundaryRestrictionPlus V U' := by
  apply ObjectProperty.hom_ext
  change extendMap (cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op) emb ≫
      extendMap (cochainFunctor.map ((Opens.toTopCat _).map _).op) emb =
    extendMap (cochainFunctor.map ((Opens.toTopCat _).map _).op) emb ≫
      extendMap (cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U').op) emb
  rw [← extendMap_comp, ← extendMap_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  let f := boundaryInclusion V
  let A := boundarySpace V
  let j : boundaryOpen V U' ⟶ boundaryOpen V U := (Opens.map f).map (homOfLE i)
  have he : (Opens.toTopCat A).map j ≫ preimageOpenMap f U =
      preimageOpenMap f U' ≫ (Opens.toTopCat X).map (homOfLE i) :=
    preimageOpenMap_naturality f (homOfLE i)
  change extendMap (cochainFunctor.map ((Opens.toTopCat A).map j ≫ preimageOpenMap f U).op) emb =
    extendMap (cochainFunctor.map (preimageOpenMap f U' ≫ (Opens.toTopCat X).map (homOfLE i)).op) emb
  rw [he]

/-- The cone map of the strict raw singular restriction square on the literal
open and its intersection with the boundary. -/
def rawBoundaryConeCut (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    (Q₊).mapTriangle.obj (boundedConeTriangle (rawBoundaryRestrictionPlus V U)) ⟶
      (Q₊).mapTriangle.obj (boundedConeTriangle (rawBoundaryRestrictionPlus V U')) :=
  (Q₊).mapTriangle.map (boundedConeTriangleMap (restrictRawCochainsPlus i)
    (restrictRawCochainsPlus ((Opens.map (boundaryInclusion V)).monotone i))
    (rawBoundaryCut_square V i))

/-- The objectwise singular quasi-isomorphisms give an isomorphism of the
whole cone triangles, with the raw and sheaf section maps on the first two vertices. -/
def rawBoundaryConeIso (V U : Opens X) [PseudoMetrizableSpace X] [PseudoMetrizableSpace (boundarySpace V)] :
    (Q₊).mapTriangle.obj (boundedConeTriangle (rawBoundaryRestrictionPlus V U)) ≅
      (Q₊).mapTriangle.obj (boundedConeTriangle (evaluatedBoundaryRestriction V U)) :=
  boundedDerivedConeMapIso (rawAmbientSectionMap U) (rawBoundarySectionMap V U)
    (rawBoundarySection_square V U).symm (rawAmbientSectionMap_quasiIso U)
    (rawBoundarySectionMap_quasiIso V U)

private theorem congrConeMap {K L K' L' : CochainComplex.Plus AddCommGrpCat.{0}}
    {f : K ⟶ L} {g : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (ha : a = a') (hb : b = b') (h : f ≫ b = a ≫ g) (h' : f ≫ b' = a' ≫ g) :
    boundedConeTriangleMap a b h = boundedConeTriangleMap a' b' h' := by
  subst a'
  subst b'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphisms comparing the entire raw and sheaf-section cones commute
with the actual shrinking squares. -/
theorem rawBoundaryConeIso_natural (V : Opens X) [PseudoMetrizableSpace X]
    [PseudoMetrizableSpace (boundarySpace V)] {U U' : Opens X} (i : U' ≤ U) :
    rawBoundaryConeCut V i ≫ (rawBoundaryConeIso V U').hom =
      (rawBoundaryConeIso V U).hom ≫ evaluatedBoundaryConeCut V i := by
  simp only [rawBoundaryConeIso, boundedDerivedConeMapIso, asIso_hom, rawBoundaryConeCut,
    evaluatedBoundaryConeCut, ← Functor.map_comp]
  rw [boundedConeTriangleMap_comp, boundedConeTriangleMap_comp]
  apply congrArg Q₊.mapTriangle.map
  exact congrConeMap (rawAmbientSectionMap_natural i) (rawBoundarySectionMap_natural V i) _ _

private abbrev pairCochainArrow (V U : Opens X) :=
  extendPlus.map (singularPairCochainSequence (literalBoundaryPair V U)).g

private def rawToPairBoundary (V U : Opens X) :
    rawOpenCochainsPlus (boundaryOpen V U) ⟶
      extendPlus.obj (singularPairCochainSequence (literalBoundaryPair V U)).X₃ :=
  extendPlus.map (singularBoundaryCochainsIso V U).hom

set_option backward.isDefEq.respectTransparency false in
private theorem rawToPairBoundary_square (V U : Opens X) :
    rawBoundaryRestrictionPlus V U ≫ rawToPairBoundary V U =
      𝟙 (rawOpenCochainsPlus U) ≫ pairCochainArrow V U := by
  rw [Category.id_comp]
  change extendPlus.map (cochainFunctor.map (preimageOpenMap (boundaryInclusion V) U).op) ≫
    extendPlus.map (singularBoundaryCochainsIso V U).hom =
      extendPlus.map (singularPairCochainSequence (literalBoundaryPair V U)).g
  rw [← Functor.map_comp, singularBoundaryCochainsIso_restriction]

set_option backward.isDefEq.respectTransparency false in
private def rawToPairConeIso (V U : Opens X) :
    (Q₊).mapTriangle.obj (boundedConeTriangle (rawBoundaryRestrictionPlus V U)) ≅
      (Q₊).mapTriangle.obj (boundedConeTriangle (pairCochainArrow V U)) :=
  boundedDerivedConeMapIso (𝟙 _) (rawToPairBoundary V U) (rawToPairBoundary_square V U)
    (by change QuasiIso (𝟙 _); infer_instance) (by
      change QuasiIso (extendMap (singularBoundaryCochainsIso V U).hom emb)
      exact (quasiIso_extendMap_iff _ _).2 (quasiIso_of_isIso _))

/-- The raw cone for the preimage boundary identifies with the rotated
singular triangle of the literal relative pair. -/
def singularBoundaryConeIso (V U : Opens X) :
    (singularPairTriangle (literalBoundaryPair V U)).rotate ≅
      DerivedCategory.Plus.ι.mapTriangle.obj
        ((Q₊).mapTriangle.obj (boundedConeTriangle (rawBoundaryRestrictionPlus V U))) :=
  rotateShortExactConeIso (singularPairCochainSequenceZ_shortExact (literalBoundaryPair V U)) ≪≫
    (boundedDerivedConeForget (pairCochainArrow V U)).symm ≪≫
    DerivedCategory.Plus.ι.mapTriangle.mapIso (rawToPairConeIso V U).symm

private abbrev pairCochainCut (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :=
  singularPairCochainSequenceMap (literalBoundaryPairInclusion V i)

set_option backward.isDefEq.respectTransparency false in
private theorem rawToPairBoundary_natural (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    restrictRawCochainsPlus ((Opens.map (boundaryInclusion V)).monotone i) ≫ rawToPairBoundary V U' =
      rawToPairBoundary V U ≫ extendPlus.map (pairCochainCut V i).τ₃ := by
  change extendPlus.map (cochainFunctor.map ((Opens.toTopCat _).map _).op) ≫
    extendPlus.map (singularBoundaryCochainsIso V U').hom =
      extendPlus.map (singularBoundaryCochainsIso V U).hom ≫ extendPlus.map (pairCochainCut V i).τ₃
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg extendPlus.map
  change cochainFunctor.map ((Opens.toTopCat _).map _).op ≫
      cochainFunctor.map (TopCat.isoOfHomeo (literalBoundaryPairHomeomorph V U')).hom.op =
    cochainFunctor.map (TopCat.isoOfHomeo (literalBoundaryPairHomeomorph V U)).hom.op ≫
      cochainFunctor.map (literalBoundaryPairInclusion V i).hom.left.op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem rawToPairConeIso_natural (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    rawBoundaryConeCut V i ≫ (rawToPairConeIso V U').hom =
      (rawToPairConeIso V U).hom ≫
        Q₊.mapTriangle.map (boundedConeTriangleMap
          (extendPlus.map (pairCochainCut V i).τ₂) (extendPlus.map (pairCochainCut V i).τ₃)
          (by rw [← Functor.map_comp, ← Functor.map_comp, (pairCochainCut V i).comm₂₃])) := by
  simp only [rawBoundaryConeCut, rawToPairConeIso, boundedDerivedConeMapIso, asIso_hom,
    ← Functor.map_comp]
  rw [boundedConeTriangleMap_comp, boundedConeTriangleMap_comp]
  apply congrArg Q₊.mapTriangle.map
  refine congrConeMap ?_ (rawToPairBoundary_natural V i) _ _
  rw [Category.comp_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the full singular triangle and the raw cone respects
the singular pair map induced by shrinking the ambient open. -/
theorem singularBoundaryConeIso_natural (V : Opens X) {U U' : Opens X} (i : U' ≤ U) :
    (rotate _).map (singularPairTriangleMap (literalBoundaryPairInclusion V i)) ≫
        (singularBoundaryConeIso V U').hom =
      (singularBoundaryConeIso V U).hom ≫ DerivedCategory.Plus.ι.mapTriangle.map (rawBoundaryConeCut V i) := by
  let φ := (emb).extendFunctor AddCommGrpCat.{0} |>.mapShortComplex.map (pairCochainCut V i)
  have h₁ := rotateShortExactConeIso_natural (singularPairCochainSequenceZ_shortExact (literalBoundaryPair V U))
    (singularPairCochainSequenceZ_shortExact (literalBoundaryPair V U')) φ
  let σ := boundedConeTriangleMap (f := pairCochainArrow V U) (f' := pairCochainArrow V U')
    (extendPlus.map (pairCochainCut V i).τ₂) (extendPlus.map (pairCochainCut V i).τ₃)
    (by rw [← Functor.map_comp, ← Functor.map_comp, (pairCochainCut V i).comm₂₃])
  let B := (DerivedCategory.Plus.ι (C := AddCommGrpCat.{0})).mapTriangle
  have h₂ : DerivedCategory.Q.mapTriangle.map (triangleMap _ _ φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫
        (boundedDerivedConeForget (pairCochainArrow V U')).inv =
      (boundedDerivedConeForget (pairCochainArrow V U)).inv ≫ B.map (Q₊.mapTriangle.map σ) := by
    apply (cancel_epi (boundedDerivedConeForget (pairCochainArrow V U)).hom).mp
    have h := boundedDerivedConeForget_natural (f := pairCochainArrow V U) (g := pairCochainArrow V U')
      (extendPlus.map (pairCochainCut V i).τ₂) (extendPlus.map (pairCochainCut V i).τ₃)
      (by rw [← Functor.map_comp, ← Functor.map_comp, (pairCochainCut V i).comm₂₃])
    change B.map (Q₊.mapTriangle.map σ) ≫ _ =
      _ ≫ DerivedCategory.Q.mapTriangle.map (triangleMap _ _ φ.τ₂ φ.τ₃ φ.comm₂₃.symm) at h
    rw [← Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have h₃ : Q₊.mapTriangle.map σ ≫ (rawToPairConeIso V U').inv =
      (rawToPairConeIso V U).inv ≫ rawBoundaryConeCut V i := by
    apply (cancel_epi (rawToPairConeIso V U).hom).mp
    have h := rawToPairConeIso_natural V i
    change _ = (rawToPairConeIso V U).hom ≫ Q₊.mapTriangle.map σ at h
    rw [← Category.assoc, ← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [singularBoundaryConeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  change (rotate _).map (singularPairTriangleMap (literalBoundaryPairInclusion V i)) ≫
      (rotateShortExactConeIso _).hom = _ at h₁
  let c := DerivedCategory.Q.mapTriangle.map (triangleMap
    (singularPairCochainSequenceZ (literalBoundaryPair V U)).g
    (singularPairCochainSequenceZ (literalBoundaryPair V U')).g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)
  change c ≫ (boundedDerivedConeForget (pairCochainArrow V U')).inv = _ at h₂
  rw [← Category.assoc, h₁, Category.assoc, reassoc_of% h₂]
  rw [← B.map_comp, h₃, B.map_comp]

end HigherToposTheory.SingularCochainSheaf
