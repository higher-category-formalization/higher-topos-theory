module

public import HigherToposTheory.Chapter5.DiagramSliceMateTransport
import all HigherToposTheory.Chapter5.DiagramSliceMateTransport
public import HigherToposTheory.Chapter5.CartesianTriangleLifts
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.DiagramSliceAdjunction
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.CocartesianCylinderComposition

/-!
# Adjunctions on slices of diagrams

HTT Lemma 5.2.5.2 (April 2017, printed p. 354, proof on pp. 358–359).
The lower triangle gives postcomposition by the original left adjoint
and the given transformation. The upper triangle gives postcomposition by
the original right adjoint and pullback along the mate. Both triangles use
the same long relative slice.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

open CartesianIntervalCorrespondence (associatedRightCylinder correspondence)
open AssociatedRelativeOvercategory (endpointIso endpointDiagram)
open CocartesianParametrizedOvercategories (productDiagram productEndpointSliceIso productFiberIso)
open IntervalCorrespondence (intervalEdge intervalFace)
open ParametrizedFatOvercategory (obj projection changeBaseMap isPullback_changeBaseMap_over)

section UpperFaces

variable {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
  {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
  {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h)

private abbrev upperBase : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ (0 : Fin 2)

private abbrev ambientUpper (g : D ⟶ C) : SSet.{u} :=
  pullback (correspondence g).projection upperBase

private abbrev ambientUpperProjection (g : D ⟶ C) : ambientUpper g ⟶ Δ[2] :=
  pullback.snd _ _

private def MixedDiagram.upperParameter : K ⊗ Δ[2] ⟶ ambientUpper g :=
  pullback.lift d.upperTriangle.triangle (snd K Δ[2]) d.upperTriangle.over

@[reassoc]
private theorem MixedDiagram.upperParameter_fst :
    d.upperParameter ≫ pullback.fst (correspondence g).projection upperBase =
      d.upperTriangle.triangle := pullback.lift_fst ..

@[reassoc]
private theorem MixedDiagram.upperParameter_over :
    d.upperParameter ≫ ambientUpperProjection g = snd K Δ[2] := pullback.lift_snd ..

private abbrev MixedDiagram.upperSlice :=
  obj (ambientUpperProjection g) d.upperParameter

private abbrev MixedDiagram.upperProjection : d.upperSlice ⟶ Δ[2] :=
  projection (ambientUpperProjection g) d.upperParameter ≫ ambientUpperProjection g

private theorem MixedDiagram.upperProjection_cocartesian [C.Quasicategory] [D.Quasicategory] :
    IsCocartesianFibration d.upperProjection := by
  let M := correspondence g
  let : InnerFibration M.projection := (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  have hP := isCartesianFibration_of_isPullback
    (SSet.opEquivalence.{u}.functor.map_isPullback
      (IsPullback.of_hasPullback M.projection upperBase)) hM
  exact (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hP
    d.upperParameter d.upperParameter_over).1

private def upperAmbientInclusion {Y : SSet.{u}} {r : Y ⟶ Δ[1]} {u : Y ⟶ (correspondence g).total}
    (i : Fin 3) (w : u ≫ (correspondence g).projection = r ≫ stdSimplex.δ i ≫ upperBase) :
    Y ⟶ ambientUpper g := pullback.lift u (r ≫ stdSimplex.δ i) (w.trans (Category.assoc ..).symm)

@[reassoc]
private theorem upperAmbientInclusion_fst {Y : SSet.{u}} {r : Y ⟶ Δ[1]} {u : Y ⟶ (correspondence g).total}
    (i : Fin 3) (w : u ≫ (correspondence g).projection = r ≫ stdSimplex.δ i ≫ upperBase) :
    upperAmbientInclusion i w ≫ pullback.fst (correspondence g).projection upperBase = u := pullback.lift_fst ..

@[reassoc]
private theorem upperAmbientInclusion_over {Y : SSet.{u}} {r : Y ⟶ Δ[1]} {u : Y ⟶ (correspondence g).total}
    (i : Fin 3) (w : u ≫ (correspondence g).projection = r ≫ stdSimplex.δ i ≫ upperBase) :
    upperAmbientInclusion i w ≫ ambientUpperProjection g = r ≫ stdSimplex.δ i := pullback.lift_snd ..

private theorem isPullback_upperAmbientInclusion {Y : SSet.{u}} {r : Y ⟶ Δ[1]} {u : Y ⟶ (correspondence g).total}
    (i : Fin 3) (w : u ≫ (correspondence g).projection = r ≫ stdSimplex.δ i ≫ upperBase)
    (pb : IsPullback u r (correspondence g).projection (stdSimplex.δ i ≫ upperBase)) :
    IsPullback (upperAmbientInclusion i w) r (ambientUpperProjection g) (stdSimplex.δ i) := by
  apply IsPullback.of_right _ (upperAmbientInclusion_over i w)
    (IsPullback.of_hasPullback (correspondence g).projection upperBase)
  rw [upperAmbientInclusion_fst]
  exact pb

private theorem upperFace_one : stdSimplex.δ (1 : Fin 3) ≫ upperBase = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

private theorem upperFace_zero : stdSimplex.δ (0 : Fin 3) ≫ upperBase = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

private theorem upperFace_two : stdSimplex.δ (2 : Fin 3) ≫ upperBase =
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  rw [show stdSimplex.δ (2 : Fin 3) ≫ upperBase = stdSimplex.σ (0 : Fin 1) ≫
    stdSimplex.δ (1 : Fin 2) from CosimplicialObject.δ_comp_σ_of_gt stdSimplex
      (i := 1) (j := 0) (by decide), stdSimplex.δ_one_eq_const, SSet.comp_const]

private def upperFirstAmbient (g : D ⟶ C) : C ⊗ Δ[1] ⟶ ambientUpper g :=
  upperAmbientInclusion (u := fst C Δ[1] ≫ (correspondence g).sourceInclusion)
    (r := snd C Δ[1]) 2 (by
    rw [upperFace_two]
    exact ((isPullback_product_point C Δ[1]).paste_horiz (SliceAdjunction.isPullback_endpointInclusion g).1).w)

private theorem isPullback_upperFirstAmbient (g : D ⟶ C) :
    IsPullback (upperFirstAmbient g) (snd C Δ[1]) (ambientUpperProjection g) (stdSimplex.δ (2 : Fin 3)) := by
  apply isPullback_upperAmbientInclusion
  rw [upperFace_two]
  exact (isPullback_product_point C Δ[1]).paste_horiz (SliceAdjunction.isPullback_endpointInclusion g).1

private theorem upperFirstAmbient_fst (g : D ⟶ C) :
    upperFirstAmbient g ≫ pullback.fst _ upperBase =
      fst C Δ[1] ≫ (correspondence g).sourceInclusion :=
  upperAmbientInclusion_fst ..

private def upperFullAmbient (g : D ⟶ C) (i : Fin 3)
    (hi : stdSimplex.δ i ≫ upperBase = 𝟙 (Δ[1] : SSet.{u})) :
    (correspondence g).total ⟶ ambientUpper g :=
  upperAmbientInclusion (u := 𝟙 _) (r := (correspondence g).projection) i (by
    rw [hi, Category.comp_id, Category.id_comp])

private theorem isPullback_upperFullAmbient (g : D ⟶ C) (i : Fin 3)
    (hi : stdSimplex.δ i ≫ upperBase = 𝟙 (Δ[1] : SSet.{u})) :
    IsPullback (upperFullAmbient g i hi) (correspondence g).projection (ambientUpperProjection g)
      (stdSimplex.δ i) := by
  apply isPullback_upperAmbientInclusion
  rw [hi]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem upperFullAmbient_fst (g : D ⟶ C) (i : Fin 3)
    (hi : stdSimplex.δ i ≫ upperBase = 𝟙 (Δ[1] : SSet.{u})) :
    upperFullAmbient g i hi ≫ pullback.fst _ upperBase = 𝟙 _ :=
  upperAmbientInclusion_fst ..

private theorem MixedDiagram.upperFirstParameter_restrict :
    productDiagram d.mate.hom ≫ upperFirstAmbient g =
      (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ d.upperParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, upperFirstAmbient_fst, Category.assoc, d.upperParameter_fst, d.upperTriangle.first]
    exact lift_fst_assoc ..
  · change (_ ≫ _) ≫ ambientUpperProjection g = (_ ≫ _) ≫ ambientUpperProjection g
    rw [Category.assoc, Category.assoc, d.upperParameter_over, whiskerLeft_snd,
      show upperFirstAmbient g ≫ ambientUpperProjection g = snd C Δ[1] ≫ stdSimplex.δ (2 : Fin 3)
        from (isPullback_upperFirstAmbient g).w]
    exact lift_snd_assoc ..

private theorem MixedDiagram.upperLastParameter_restrict :
    rightParameter g p₁ ≫ upperFullAmbient g 0 upperFace_zero =
      (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ d.upperParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, upperFullAmbient_fst, Category.comp_id, Category.assoc, d.upperParameter_fst, d.upperTriangle.last]
  · change (rightParameter g p₁ ≫ upperFullAmbient g 0 upperFace_zero) ≫ ambientUpperProjection g =
      ((K ◁ stdSimplex.δ (0 : Fin 3)) ≫ d.upperParameter) ≫ ambientUpperProjection g
    rw [Category.assoc (rightParameter g p₁), (isPullback_upperFullAmbient g 0 upperFace_zero).w,
      ← Category.assoc (rightParameter g p₁), rightParameter_over,
      Category.assoc (K ◁ stdSimplex.δ (0 : Fin 3)), d.upperParameter_over, whiskerLeft_snd]

private theorem MixedDiagram.upperLongParameter_restrict :
    d.hom ≫ upperFullAmbient g 1 upperFace_one =
      (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ d.upperParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, upperFullAmbient_fst, Category.comp_id, Category.assoc, d.upperParameter_fst, d.upperTriangle.long]
  · change (_ ≫ _) ≫ ambientUpperProjection g = (_ ≫ _) ≫ ambientUpperProjection g
    rw [Category.assoc, Category.assoc, d.upperParameter_over, whiskerLeft_snd,
      (isPullback_upperFullAmbient g 1 upperFace_one).w, reassoc_of% d.over]

private def MixedDiagram.upperFirstSliceMap :
    obj (snd C Δ[1]) (productDiagram d.mate.hom) ⟶ d.upperSlice :=
  changeBaseMap (isPullback_upperFirstAmbient g).w d.upperFirstParameter_restrict

private def MixedDiagram.upperLastSliceMap :
    obj (correspondence g).projection (rightParameter g p₁) ⟶ d.upperSlice :=
  changeBaseMap (isPullback_upperFullAmbient g 0 upperFace_zero).w d.upperLastParameter_restrict

private def MixedDiagram.upperLongSliceMap :
    obj (correspondence g).projection d.hom ⟶ d.upperSlice :=
  changeBaseMap (isPullback_upperFullAmbient g 1 upperFace_one).w d.upperLongParameter_restrict

private theorem MixedDiagram.upperFirstSlice_pullback :
    IsPullback d.upperFirstSliceMap
      (AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram d.mate.hom))
      d.upperProjection (stdSimplex.δ (2 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_upperFirstAmbient g) d.upperFirstParameter_restrict (lift_snd _ _)

private theorem MixedDiagram.upperLastSlice_pullback :
    IsPullback d.upperLastSliceMap
      (AssociatedRelativeOvercategory.projection (correspondence g).projection (rightParameter g p₁))
      d.upperProjection (stdSimplex.δ (0 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_upperFullAmbient g 0 upperFace_zero)
    d.upperLastParameter_restrict (rightParameter_over g p₁)

private theorem MixedDiagram.upperLongSlice_pullback :
    IsPullback d.upperLongSliceMap
      (AssociatedRelativeOvercategory.projection (correspondence g).projection d.hom)
      d.upperProjection (stdSimplex.δ (1 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_upperFullAmbient g 1 upperFace_one)
    d.upperLongParameter_restrict d.over

private theorem MixedDiagram.upperLastSlice_cartesian [C.Quasicategory] [D.Quasicategory] :
    IsCartesianFibration (AssociatedRelativeOvercategory.projection (correspondence g).projection
      (rightParameter g p₁)) :=
  (AssociatedRelativeOvercategory.isCartesianFibration_projection
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g) (rightParameter g p₁)
    (rightParameter_over g p₁) (rightParameter_cartesian g p₁)).1

private theorem MixedDiagram.upperSlices_middle :
    productSliceEndpoint (b := d.mate.transformation) 1 d.mate.transformation.h₁ ≫ d.upperFirstSliceMap =
      rightParameterSource g p₁ ≫ d.upperLastSliceMap := by
  let a := fatOvercategoryComparison (p₁ ≫ g) ≫
    eqToHom (congrArg fatOvercategory d.mate.transformation.h₁.symm) ≫
    (productEndpointSliceIso d.mate.hom 1).inv
  let b := thinSliceToFat _ (rightParameter_source g p₁)
  change (endpointConeMap (productDiagram d.mate.hom) (lift_snd _ _) 1 a).left ≫ d.upperFirstSliceMap =
    (endpointConeMap (rightParameter g p₁) (rightParameter_over g p₁) 0 b).left ≫ d.upperLastSliceMap
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, upperFirstAmbient_fst, upperFullAmbient_fst, Category.comp_id]
    have hb := thinSliceToFat_extension _ (rightParameter_source g p₁) (𝟙 _)
    rw [Category.id_comp] at hb
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from productSliceEndpoint_extension
      (b := d.mate.transformation) 1 d.mate.transformation.h₁, show (fatOvercategoryHomEquiv _ _ b).val = _ from hb]
    simp only [Category.assoc]
    let I := CocartesianParametrizedOvercategories.productFiberIso C 1
    let E := fatJoinComparison (simplicialOvercategory (p₁ ≫ g)) K ≫
      (simplicialOvercategoryHomEquiv (p₁ ≫ g) _ (𝟙 _)).val
    let j := (correspondence g).sourceInclusion
    change E ≫ I.inv ≫ I.hom ≫ j = E ≫ j
    rw [I.inv_hom_id_assoc]
  · simp only [Category.assoc, (isPullback_upperFirstAmbient g).w,
      (isPullback_upperFullAmbient g 0 upperFace_zero).w,
      pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem MixedDiagram.upperSlices_source [C.Quasicategory] [D.Quasicategory] :
    productSliceEndpoint (b := d.mate.transformation) 0 d.mate.transformation.h₀ ≫ d.upperFirstSliceMap =
      d.joinCorrespondence.sourceInclusion ≫ d.upperLongSliceMap := by
  let a := fatOvercategoryComparison p₀ ≫
    eqToHom (congrArg fatOvercategory d.mate.transformation.h₀.symm) ≫
    (productEndpointSliceIso d.mate.hom 0).inv
  let b := thinSliceToFat _ d.hom_source_diagram
  change (endpointConeMap (productDiagram d.mate.hom) (lift_snd _ _) 0 a).left ≫ d.upperFirstSliceMap =
    (endpointConeMap d.hom d.over 0 b).left ≫ d.upperLongSliceMap
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, upperFirstAmbient_fst, upperFullAmbient_fst, Category.comp_id]
    have hb := thinSliceToFat_extension _ d.hom_source_diagram (𝟙 _)
    rw [Category.id_comp] at hb
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from productSliceEndpoint_extension
      (b := d.mate.transformation) 0 d.mate.transformation.h₀, show (fatOvercategoryHomEquiv _ _ b).val = _ from hb]
    simp only [Category.assoc]
    let I := CocartesianParametrizedOvercategories.productFiberIso C 0
    let E := fatJoinComparison (simplicialOvercategory p₀) K ≫
      (simplicialOvercategoryHomEquiv p₀ _ (𝟙 _)).val
    let j := (correspondence g).sourceInclusion
    change E ≫ I.inv ≫ I.hom ≫ j = E ≫ j
    rw [I.inv_hom_id_assoc]
  · simp only [Category.assoc, (isPullback_upperFirstAmbient g).w,
      (isPullback_upperFullAmbient g 1 upperFace_one).w,
      pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem MixedDiagram.upperSlices_target [C.Quasicategory] [D.Quasicategory] :
    rightParameterTarget g p₁ ≫ d.upperLastSliceMap =
      d.joinCorrespondence.targetInclusion ≫ d.upperLongSliceMap := by
  let a := thinSliceToFat _ (rightParameter_target g p₁)
  let b := thinSliceToFat _ d.hom_target_diagram
  change (endpointConeMap (rightParameter g p₁) (rightParameter_over g p₁) 1 a).left ≫ d.upperLastSliceMap =
    (endpointConeMap d.hom d.over 1 b).left ≫ d.upperLongSliceMap
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, upperFullAmbient_fst, Category.comp_id]
    have ha := thinSliceToFat_extension _ (rightParameter_target g p₁) (𝟙 _)
    have hb := thinSliceToFat_extension _ d.hom_target_diagram (𝟙 _)
    rw [Category.id_comp] at ha hb
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from ha,
      show (fatOvercategoryHomEquiv _ _ b).val = _ from hb]
  · simp only [Category.assoc, (isPullback_upperFullAmbient g 0 upperFace_zero).w,
      (isPullback_upperFullAmbient g 1 upperFace_one).w,
      pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem MixedDiagram.upperProjection_cartesian [C.Quasicategory] [D.Quasicategory]
    (B : PullbackAlong d.mate.transformation)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    IsCartesianFibration d.upperProjection :=
  d.upperProjection_cocartesian.isCartesianFibration_triangle_of_short
    d.upperFirstSlice_pullback d.upperLastSlice_pullback
    (B.limits.isCartesianFibration_productDiagram hPB) (MixedDiagram.upperLastSlice_cartesian (g := g) (p₁ := p₁))

/-- The Cartesian functor of the original mixed relative slice is `G_*`
followed by the pullback along the original mate of the given homotopy. -/
theorem MixedDiagram.isAssociatedRight_pullback [C.Quasicategory] [D.Quasicategory]
    (B : PullbackAlong d.mate.transformation)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    d.joinCorrespondence.IsAssociatedRight (simplicialOvercategoryPostcomp p₁ g ≫ B.functor) := by
  let M := d.joinCorrespondence
  let A := simplicialOvercategory p₀
  let Y := simplicialOvercategory (p₁ ≫ g)
  let Z := simplicialOvercategory p₁
  let k : Z ⟶ Y := simplicialOvercategoryPostcomp p₁ g
  let m : Y ⟶ A := B.functor
  let π := d.upperProjection
  have hπ : IsCartesianFibration π := d.upperProjection_cartesian B hPB
  let : InnerFibration π := hπ.innerFibration
  obtain ⟨J, hJ⟩ := B.isAssociatedRight_product hPB
  let F := (k ▷ Δ[1]) ≫ J.hom ≫ d.upperFirstSliceMap
  let G := rightParameterCylinder g p₁ ≫ d.upperLastSliceMap
  have hF0 : intervalFace Z 0 ≫ F = (k ≫ m) ≫ M.sourceInclusion ≫ d.upperLongSliceMap := by
    change intervalFace Z 0 ≫ (k ▷ Δ[1]) ≫ J.hom ≫ d.upperFirstSliceMap = _
    rw [face_whiskerRight_assoc, ← Category.assoc (intervalFace Y 0), J.atSource]
    simp only [Category.assoc, productJoinCorrespondence_sourceInclusion, d.upperSlices_source]
    rfl
  have hF1 : intervalFace Z 1 ≫ F = k ≫ rightParameterSource g p₁ ≫ d.upperLastSliceMap := by
    change intervalFace Z 1 ≫ (k ▷ Δ[1]) ≫ J.hom ≫ d.upperFirstSliceMap = _
    rw [face_whiskerRight_assoc, ← Category.assoc (intervalFace Y 1), J.atTarget]
    simp only [productJoinCorrespondence_targetInclusion, d.upperSlices_middle]
  have hG0 : intervalFace Z 0 ≫ G = k ≫ rightParameterSource g p₁ ≫ d.upperLastSliceMap := by
    change intervalFace Z 0 ≫ rightParameterCylinder g p₁ ≫ d.upperLastSliceMap = _
    rw [← Category.assoc, rightParameterCylinder_source, Category.assoc]
  have hG1 : intervalFace Z 1 ≫ G = M.targetInclusion ≫ d.upperLongSliceMap := by
    change intervalFace Z 1 ≫ rightParameterCylinder g p₁ ≫ d.upperLastSliceMap = _
    rw [← Category.assoc, rightParameterCylinder_target, d.upperSlices_target]
  have hFp : F ≫ π = snd Z Δ[1] ≫ stdSimplex.δ (2 : Fin 3) := by
    let P := AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram d.mate.hom)
    let j : Y ⊗ Δ[1] ⟶ obj (snd C Δ[1]) (productDiagram d.mate.hom) := J.hom
    have hj : j ≫ P = snd Y Δ[1] := J.over
    have hMap : d.upperFirstSliceMap ≫ π = P ≫ stdSimplex.δ (2 : Fin 3) :=
      d.upperFirstSlice_pullback.w
    have hJF : (j ≫ d.upperFirstSliceMap) ≫ π = snd Y Δ[1] ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [Category.assoc, hMap, ← Category.assoc, hj]
    change ((k ▷ Δ[1]) ≫ j ≫ d.upperFirstSliceMap) ≫ π = _
    rw [Category.assoc, hJF, whiskerRight_snd_assoc]
  have hGp : G ≫ π = snd Z Δ[1] ≫ stdSimplex.δ (0 : Fin 3) := by
    change (rightParameterCylinder g p₁ ≫ d.upperLastSliceMap) ≫ π = _
    rw [Category.assoc, d.upperLastSlice_pullback.w, ← Category.assoc, rightParameterCylinder_over]
  obtain ⟨T, hTp, hT2, hT0⟩ := IntervalCorrespondence.exists_triangleCylinder π (𝟙 (Δ[2] : SSet.{u}))
    F G (hF1.trans hG0.symm) (by simpa only [Category.comp_id] using hFp)
    (by simpa only [Category.comp_id] using hGp)
  let H := (Z ◁ stdSimplex.δ (1 : Fin 3)) ≫ T
  have hH : H ≫ π = snd Z Δ[1] ≫ stdSimplex.δ (1 : Fin 3) := by
    change (Z ◁ stdSimplex.δ (1 : Fin 3)) ≫ T ≫ π = _
    rw [hTp, Category.comp_id, whiskerLeft_snd]
  let pb := d.upperLongSlice_pullback
  let c := pb.lift H (snd Z Δ[1]) hH
  have hc₁ : c ≫ d.upperLongSliceMap = H := pb.lift_fst ..
  have hc₂ : c ≫ M.projection = snd Z Δ[1] := pb.lift_snd ..
  refine ⟨⟨c, hc₂, ?_, ?_⟩, fun y ↦ ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, hc₁]
      change intervalFace Z 0 ≫ (Z ◁ stdSimplex.δ (1 : Fin 3)) ≫ T =
        ((k ≫ m) ≫ M.sourceInclusion) ≫ d.upperLongSliceMap
      rw [← Category.assoc, initial_longFace, Category.assoc, hT2, hF0]
      simp only [Category.assoc]
    · change (intervalFace Z 0 ≫ c) ≫ M.projection = _ ≫ M.projection
      have hs : M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        change (M.source ≫ pullback.fst M.projection _) ≫ M.projection = _
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [Category.assoc, hc₂, lift_snd, Category.assoc, hs, SSet.comp_const]
  · apply pb.hom_ext
    · rw [Category.assoc, hc₁]
      change intervalFace Z 1 ≫ (Z ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = _
      rw [← Category.assoc, final_longFace, Category.assoc, hT0, hG1]
    · change (intervalFace Z 1 ≫ c) ≫ M.projection = _ ≫ M.projection
      have ht : M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        change (M.target ≫ pullback.fst M.projection _) ≫ M.projection = _
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [Category.assoc, hc₂, lift_snd, ht]
  · apply (hπ.isCartesianEdge_iff_of_isPullback pb _).2
    rw [Category.assoc, hc₁]
    let τ : (Δ[2] : SSet.{u}) ⟶ d.upperSlice := lift (SSet.const y) (𝟙 _) ≫ T
    have face (j : Fin 3) : stdSimplex.δ j ≫ τ = intervalEdge y ≫ (Z ◁ stdSimplex.δ j) ≫ T := by
      calc
        stdSimplex.δ j ≫ τ = lift (SSet.const y) (stdSimplex.δ j) ≫ T := by
          dsimp only [τ]
          rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        _ = _ := by
          rw [intervalEdge, ← Category.assoc]
          congr 1
    have hLast : IsCartesianEdge π (stdSimplex.δ 0 ≫ τ) := by
      rw [face, hT0]
      change IsCartesianEdge π (intervalEdge y ≫ rightParameterCylinder g p₁ ≫ d.upperLastSliceMap)
      rw [← Category.assoc]
      exact (hπ.isCartesianEdge_iff_of_isPullback d.upperLastSlice_pullback _).1
        (rightParameterCylinder_cartesian g p₁ y)
    have hFirst : IsCartesianEdge π (stdSimplex.δ 2 ≫ τ) := by
      rw [face, hT2]
      change IsCartesianEdge π (intervalEdge y ≫ (k ▷ Δ[1]) ≫ J.hom ≫ d.upperFirstSliceMap)
      rw [← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp, ← Category.assoc]
      exact (hπ.isCartesianEdge_iff_of_isPullback d.upperFirstSlice_pullback _).1 (hJ (k.app _ y))
    change IsCartesianEdge π (intervalEdge y ≫ (Z ◁ stdSimplex.δ (1 : Fin 3)) ≫ T)
    rw [← face]
    exact (hπ.isCartesianEdge_first_iff_long τ hLast).1 hFirst

/-- The original mixed relative overcategory exhibits the specified
postcomposition and pullback maps as an adjoint pair. -/
theorem MixedDiagram.isLeftAdjoint_postcomposition [C.Quasicategory] [D.Quasicategory]
    (t : Postcomposition h) (B : PullbackAlong d.mate.transformation)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryPostcomp p₀ f ≫ t.functor)
      (simplicialOvercategoryPostcomp p₁ g ≫ B.functor) :=
  ⟨⟨d.joinCorrespondence, quasicategory_simplicialOvercategory p₀, quasicategory_simplicialOvercategory p₁,
      isCartesianFibration_of_isPullback d.upperLongSlice_pullback (d.upperProjection_cartesian B hPB),
      d.isCocartesianFibration⟩, d.isAssociatedLeft_postcomposition t, d.isAssociatedRight_pullback B hPB⟩

/-- **HTT Lemma 5.2.5.2 (1–2)** (April 2017, printed p. 354, PDF p. 372).
For the specified original postcomposition map, the original right transport
and pullback along the mate give a representative of its right adjoint. -/
theorem exists_rightAdjoint_postcomposition [C.Quasicategory] [D.Quasicategory]
    (hAdj : IsQuasicategoryLeftAdjoint f g)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (hLim : HasDiagramLimits K C) (t : Postcomposition h) :
    ∃ (η : AdjunctionUnitTransformation f g) (_ : η.IsUnit) (d : MixedDiagram η h)
      (B : PullbackAlong d.mate.transformation),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryPostcomp p₀ f ≫ t.functor)
        (simplicialOvercategoryPostcomp p₁ g ≫ B.functor) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hAdj
  obtain ⟨d⟩ := exists_mixedDiagram η hη h
  obtain ⟨B⟩ := exists_pullbackAlong hPB hLim d.mate.transformation
  exact ⟨η, hη, d, B, d.isLeftAdjoint_postcomposition t B hPB⟩

end UpperFaces

end
end HigherToposTheory.DiagramSliceAdjunction
