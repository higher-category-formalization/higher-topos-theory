module

public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter4.OppositeSectionSpaces
public import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.SectionSpaceFunctorOver

/-!
# Detecting limit cones by representable sections

Apply the representable colimit criterion to the opposite of the given
cone. The section-space opposite comparison carries the actual
restriction into a point undercategory to the restriction into the
corresponding point overcategory. This gives the representable limit test
used in the limits-of-spaces comparison of
[HTT Corollary 3.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev O := SSet.opFunctor.{u}

private theorem simplicialUndercategoryOpIso_projection {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialUndercategoryOpIso p).hom ≫ simplicialOvercategoryProjection (O.map p) =
      O.map (simplicialUndercategoryProjection p) := by
  rw [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← simplicialOvercategoryIsoShared_projection (O.map p), Iso.inv_hom_id_assoc,
    joinExtensionsOpIso_projection]
  change O.map (simplicialUndercategoryIsoShared p).hom ≫ O.map (joinExtensionsProjection p) = _
  rw [← O.map_comp, simplicialUndercategoryIsoShared_projection]

private def oppositePointOvercategoryIso {C : SSet.{u}} (y : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const y : Δ[0] ⟶ C)).op ≅
      simplicialOvercategory (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ C.op) := by
  let p := (SSet.const y : Δ[0] ⟶ C)
  let k := (stdSimplex.opIso.{u} ⦋0⦌).inv
  have hk : k ≫ O.map p = SSet.const (opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have := isIso_leftJoinExtensionsRestrict k (O.map p)
  exact simplicialUndercategoryOpIso p ≪≫ simplicialOvercategoryIsoShared (O.map p) ≪≫
    asIso (leftJoinExtensionsRestrict k (O.map p)) ≪≫
    (simplicialOvercategoryIsoShared (k ≫ O.map p)).symm ≪≫
    eqToIso (congrArg simplicialOvercategory hk)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePointOvercategoryIso_projection {C : SSet.{u}} (y : C _⦋0⦌) :
    (oppositePointOvercategoryIso y).hom ≫
      simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ C.op) =
      O.map (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)) := by
  let p := (SSet.const y : Δ[0] ⟶ C)
  let k := (stdSimplex.opIso.{u} ⦋0⦌).inv
  have hk : k ≫ O.map p = SSet.const (opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have ht : eqToHom (congrArg simplicialOvercategory hk) ≫ simplicialOvercategoryProjection _ =
      simplicialOvercategoryProjection (k ≫ O.map p) := by
    generalize k ≫ O.map p = f at hk ⊢
    generalize SSet.const (opObjEquiv.symm y) = g at hk ⊢
    subst g
    simp
  simp only [oppositePointOvercategoryIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, eqToIso.hom,
    Category.assoc, ht]
  rw [← simplicialOvercategoryIsoShared_projection (k ≫ O.map p), Iso.inv_hom_id_assoc,
    leftJoinExtensionsRestrict_projection, simplicialOvercategoryIsoShared_projection,
    simplicialUndercategoryOpIso_projection]

private def sectionSpacePostcomposeIso {E E' S B : SSet.{u}} {p : E ⟶ S}
    {p' : E' ⟶ S} (e : E ≅ E') (he : e.hom ≫ p' = p) (b : B ⟶ S) :
    sectionSpace p b ≅ sectionSpace p' b where
  hom := sectionSpacePostcompose p p' e.hom he b
  inv := sectionSpacePostcompose p' p e.inv (by rw [← he, Iso.inv_hom_id_assoc]) b
  hom_inv_id := by
    have heInv : e.inv ≫ p = p' := by rw [← he, Iso.inv_hom_id_assoc]
    simpa only [Iso.hom_inv_id, sectionSpacePostcompose_id] using
      sectionSpacePostcompose_comp p p' p e.hom e.inv he heInv (by simp) b
  inv_hom_id := by
    have heInv : e.inv ≫ p = p' := by rw [← he, Iso.inv_hom_id_assoc]
    simpa only [Iso.inv_hom_id, sectionSpacePostcompose_id] using
      sectionSpacePostcompose_comp p' p p' e.inv e.hom heInv he (by simp) b

private theorem geometric_sectionSpaceRestriction_iff_of_targetIso {E E' S A B : SSet.{u}}
    {p : E ⟶ S} {p' : E' ⟶ S} (e : E ≅ E') (he : e.hom ≫ p' = p) (b : B ⟶ S) (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p' b) := by
  let eA := sectionSpacePostcomposeIso e he (i ≫ b)
  let eB := sectionSpacePostcomposeIso e he b
  have h : sectionSpaceRestriction i p b ≫ eA.hom = eB.hom ≫ sectionSpaceRestriction i p' b := by
    change sectionSpaceRestriction i p b ≫ sectionSpacePostcompose p p' e.hom he (i ≫ b) =
      sectionSpacePostcompose p p' e.hom he b ≫ sectionSpaceRestriction i p' b
    exact sectionSpaceRestriction_postcompose (Over.homMk e.hom he : Over.mk p ⟶ Over.mk p') b i
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eA.hom,
    h, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

private def sectionSpaceDiagramIso {E S B B' : SSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (e : B' ≅ B) : sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestrictTo p e.hom rfl
  inv := sectionSpaceRestrictTo p e.inv (by rw [Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.inv_hom_id _ (Category.id_comp b)).trans
      (sectionSpaceRestrictTo_id p b (Category.id_comp b))
  inv_hom_id := by
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.hom_inv_id _ (Category.id_comp (e.hom ≫ b))).trans
      (sectionSpaceRestrictTo_id p _ (Category.id_comp (e.hom ≫ b)))

private theorem geometric_sectionSpaceRestriction_iff_of_shapeIso {E S A B B' : SSet.{u}}
    (p : E ⟶ S) (b : B ⟶ S) (e : B' ≅ B) (i : A ⟶ B') :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction (i ≫ e.hom) p b) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p (e.hom ≫ b)) := by
  let I := sectionSpaceDiagramIso p b e
  have hw : I.hom ≫ sectionSpaceRestriction i p (e.hom ≫ b) =
      sectionSpaceRestrictTo p (i ≫ e.hom) (Category.assoc i e.hom b) := by
    exact sectionSpaceRestrictTo_comp p e.hom i rfl rfl
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso I.hom,
    hw, sectionSpaceRestrictTo_eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private theorem hasSimplicialHomotopyInverse_iff_geometric {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm

set_option backward.isDefEq.respectTransparency false in
private theorem representableSectionRestriction_iff_op {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)) q) ↔
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K.op)
        (simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ C.op))
        (oppositeLimitConeDiagram q)) := by
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  let p' := simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ C.op)
  let i := simplicialLeftConeDiagram.app K
  let j := simplicialRightConeDiagram.app K.op
  let q' := oppositeLimitConeDiagram q
  let : C.op.Quasicategory := quasicategory_op
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' := (isRightFibration_iff_rightFibrations p').1 (isRightFibration_simplicialOvercategoryProjection _)
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp q
  let : (sectionSpace p (i ≫ q)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p' q').KanComplex := kanComplex_sectionSpace_right hp' q'
  let : (sectionSpace p' (j ≫ q')).KanComplex := kanComplex_sectionSpace_right hp' _
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction i p q) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction j p' q')
  rw [hasSimplicialHomotopyInverse_iff_geometric, hasSimplicialHomotopyInverse_iff_geometric,
    geometric_sectionSpaceRestriction_iff_op, geometric_sectionSpaceRestriction_iff_of_targetIso
      (oppositePointOvercategoryIso y) (oppositePointOvercategoryIso_projection y)]
  have h := geometric_sectionSpaceRestriction_iff_of_shapeIso p' (O.map q)
    (simplicialLeftConeOpIso K).symm j
  change simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (j ≫ (simplicialLeftConeOpIso K).inv) p' (O.map q)) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p' q') at h
  rwa [simplicialLeftConeOpIso_inv_diagram] at h

set_option backward.isDefEq.respectTransparency false in
/-- A cone in a quasicategory is limiting exactly when restricting sections
into each representable left fibration is a homotopy equivalence. -/
theorem isLimitDiagram_iff_representableSectionRestriction {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram q ↔ ∀ y : C _⦋0⦌, HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)) q) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    isColimitDiagram_iff_representableSectionRestriction (oppositeLimitConeDiagram q)]
  constructor
  · intro h y
    exact (representableSectionRestriction_iff_op q y).2 (h (opObjEquiv.symm y))
  · intro h z
    have hz := (representableSectionRestriction_iff_op q (opObjEquiv z)).1 (h (opObjEquiv z))
    rwa [Equiv.symm_apply_apply] at hz

end

end HigherToposTheory
