module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Markings
import all HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.DescentBaseChange

/-! # Descending the banding of an actual gerbe

The relative sphere-group presentation and a product cone for the fixed coefficient determine the marking in the base slice.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

section

variable {X : SSet.{u}} [X.Quasicategory] {y A : X _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const y) (SSet.const A))
  (hlim : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) y}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q)

/-- The chosen product cone represents the right adjoint to the slice projection at the coefficient. -/
def sliceRightAdjointConstantIso {R : X.HomotopyCategory ⥤
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory}
    (adj : SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) ⊣ R) :
    R.obj (HomotopyCategory.mk A) ≅ HomotopyCategory.mk (overcategoryVertex p₁) := by
  let proj := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
  let coeff := HomotopyCategory.mk A
  let product := HomotopyCategory.mk (overcategoryVertex p₁)
  let π : proj.obj product ⟶ coeff := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
  let e W := constantSliceRepresentableEquiv hq hlim h₁ h₂ W
  let b := (e (R.obj coeff)).symm (adj.counit.app coeff)
  let c := adj.homEquiv product coeff π
  have hb : proj.map b ≫ π = adj.counit.app coeff := by
    simpa only [b, e, π, constantSliceRepresentableEquiv_apply] using
      (e (R.obj coeff)).apply_symm_apply (adj.counit.app coeff)
  have hc : proj.map c ≫ adj.counit.app coeff = π := by
    simpa only [c, Adjunction.homEquiv_symm_apply] using (adj.homEquiv product coeff).symm_apply_apply π
  refine ⟨b, c, ?_, ?_⟩
  · apply (adj.homEquiv (R.obj coeff) coeff).symm.injective
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hc, hb]
  · apply (e product).injective
    dsimp only [e]
    rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
    change proj.map (c ≫ b) ≫ π = proj.map (𝟙 product) ≫ π
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hb, hc]

/-- The coefficient projection of the right-adjoint comparison is the adjunction counit. -/
theorem sliceRightAdjointConstantIso_hom_projection {R : X.HomotopyCategory ⥤
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory}
    (adj : SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) ⊣ R) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (sliceRightAdjointConstantIso hq hlim h₁ h₂ adj).hom ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
      homMk p₂ = adj.counit.app (HomotopyCategory.mk A) := by
  simpa only [sliceRightAdjointConstantIso, constantSliceRepresentableEquiv_apply, Category.assoc] using
    (constantSliceRepresentableEquiv hq hlim h₁ h₂ (R.obj (HomotopyCategory.mk A))).apply_symm_apply
      (adj.counit.app (HomotopyCategory.mk A))

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The right-adjoint comparison with the constant coefficient preserves its group structure. -/
theorem isMonHom_sliceRightAdjointConstantIso
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory]
    [GrpObj (HomotopyCategory.mk A)]
    {R : X.HomotopyCategory ⥤
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory}
    (adj : SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) ⊣ R) :
    letI : PreservesLimits R := adj.rightAdjoint_preservesLimits
    letI : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts R
    letI := R.grpObjObj (G := HomotopyCategory.mk A)
    letI := constantSliceGrpObj hq hlim h₁ h₂
    IsMonHom (sliceRightAdjointConstantIso hq hlim h₁ h₂ adj).hom := by
  let : PreservesLimits R := adj.rightAdjoint_preservesLimits
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts R
  let := R.grpObjObj (G := HomotopyCategory.mk A)
  let := constantSliceGrpObj hq hlim h₁ h₂
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
  let e := sliceRightAdjointConstantIso hq hlim h₁ h₂ adj
  let X_A := HomotopyCategory.mk A
  let X_yA := HomotopyCategory.mk (overcategoryVertex p₁)
  let π : J.obj X_yA ⟶ X_A := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
  have hπ : J.map e.hom ≫ π = adj.counit.app X_A :=
    sliceRightAdjointConstantIso_hom_projection hq hlim h₁ h₂ adj
  refine isMonHom_of_comp_mul e fun {W} a b ↦ ?_
  let repr := constantSliceRepresentableEquiv hq hlim h₁ h₂ W
  let hom := adj.homEquiv W X_A
  have hMul (u v : W ⟶ X_yA) : repr (u * v) = repr u * repr v := by
    exact constantSliceGrpObj_mul_comp hq hlim h₁ h₂ u v
  have hIso (u : W ⟶ R.obj X_A) : repr (u ≫ e.hom) = hom.symm u := by
    change J.map (u ≫ e.hom) ≫ π = J.map u ≫ adj.counit.app X_A
    rw [J.map_comp, Category.assoc, hπ]
  have hHom_mul (u v : J.obj W ⟶ X_A) : hom (u * v) = hom u * hom v := by
    change adj.unit.app W ≫ R.map (u * v) =
      (adj.unit.app W ≫ R.map u) * (adj.unit.app W ≫ R.map v)
    rw [R.map_mul, MonObj.comp_mul]
  apply repr.injective
  rw [hIso, hMul, hIso, hIso]
  apply hom.injective
  rw [Equiv.apply_symm_apply, hHom_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

/-- The existing comparison of sphere truncations, applied to two presentations
of the same relative homotopy group. -/
private def sphereGroupPresentationIso {C : SSet.{u + 1}} [C.Quasicategory]
    {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
    (a b : SphereHomotopyGroupData hC m y) :
    HomotopyCategory.mk a.t ≅ HomotopyCategory.mk b.t :=
  truncationComparisonIso a.hq a.hlim b.hq b.hlim (boundaryLastVertex (m + 1))
    a.τ b.τ a.hτ b.hτ

private theorem homMk_comp_sphereGroupPresentationIso {C : SSet.{u + 1}} [C.Quasicategory]
    {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
    (a b : SphereHomotopyGroupData hC m y) :
    homMk a.τ ≫ (sphereGroupPresentationIso a b).hom =
      homMk (b.transportedTruncation a.hq a.hlim) :=
  (homMk_comp_truncationComparisonIso a.hq a.hlim b.hq b.hlim (boundaryLastVertex (m + 1))
    a.τ b.τ a.hτ b.hτ).trans (b.homMk_transportedTruncation a.hq a.hlim).symm

section

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
  {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
  (D : GerbeBandDescentData hX m f)

variable [((sliceAt X D.band.base)).Quasicategory] [CartesianMonoidalCategory ((sliceAt X D.band.base)).HomotopyCategory]
  {A : (truncatedObjects 0 (sliceAt X D.band.base) : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ (sliceAt X D.band.base)}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
  (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1) (unbandedGerbeSliceVertex f) A hq hl h₁ h₂)


/-- The slice marking obtained from the actual gerbe banding and the given product cone. -/
def GerbeBandDescentData.markingOfBanding :
    HomotopyCategory.mk D.band.sliceVertex ≅ HomotopyCategory.mk A.val := by
  let compare := sphereGroupPresentationIso D.piData bnd.piData
  let coeff := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  exact D.descendMarking ((mem_fullSubcategory_obj_zero _ _).1 A.property)
    (compare ≪≫ bnd.iso ≪≫ coeff.symm)

/-- On sphere evaluations, the descended marking pulls back to the actual gerbe banding. -/
theorem GerbeBandDescentData.markingOfBanding_pullback :
    homMk D.τ ≫ D.δ.inv ≫ (SSet.mapHomotopyCategory D.r).map
      (D.markingOfBanding hq hl h₁ h₂ bnd).hom ≫ (sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj).hom =
    homMk (bnd.piData.transportedTruncation D.hq D.hlim) ≫ bnd.iso.hom := by
  let compare := sphereGroupPresentationIso D.piData bnd.piData
  let coeff := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let hA : IsTruncatedObject 0 A.val := (mem_fullSubcategory_obj_zero _ _).1 A.property
  let b := compare ≪≫ bnd.iso ≪≫ coeff.symm
  have hTrunc : homMk D.τ ≫ compare.hom =
      homMk (bnd.piData.transportedTruncation D.hq D.hlim) :=
    homMk_comp_sphereGroupPresentationIso D.piData bnd.piData
  change homMk D.τ ≫ D.δ.inv ≫ (SSet.mapHomotopyCategory D.r).map
    (D.descendMarking hA b).hom ≫ coeff.hom = _
  have hMap := D.map_descendMarking_hom hA b
  have hCoeff : b.hom ≫ coeff.hom = compare.hom ≫ bnd.iso.hom := by
    change (compare.hom ≫ bnd.iso.hom ≫ coeff.inv) ≫ coeff.hom = _
    rw [Category.assoc compare.hom, Category.assoc bnd.iso.hom, coeff.inv_hom_id, Category.comp_id]
  have hCancel : D.δ.inv ≫ D.δ.hom ≫ (b.hom ≫ coeff.hom) = b.hom ≫ coeff.hom :=
    D.δ.inv_hom_id_assoc (b.hom ≫ coeff.hom)
  have hReduce : D.δ.inv ≫ (D.δ.hom ≫ b.hom) ≫ coeff.hom = compare.hom ≫ bnd.iso.hom :=
    (congrArg (D.δ.inv ≫ ·) (Category.assoc D.δ.hom b.hom coeff.hom)).trans
      (hCancel.trans hCoeff)
  exact (congrArg (fun u ↦ homMk D.τ ≫ D.δ.inv ≫ u ≫ coeff.hom) hMap).trans
    ((congrArg (homMk D.τ ≫ ·) hReduce).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ bnd.iso.hom) hTrunc)))

/-- The descended marking composed with the total sphere truncation is the coefficient
projection of the given gerbe banding. -/
private theorem GerbeBandDescentData.markingOfBanding_totalTruncation :
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const (unbandedGerbeSliceVertex f) : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X D.band.base))
    homMk D.totalTruncationEdge ≫ (D.markingOfBanding hq hl h₁ h₂ bnd).hom =
      J.map (homMk (bnd.piData.transportedTruncation D.hq D.hlim) ≫ bnd.iso.hom) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
        homMk p₂ := by
  intro J
  let mark := (D.markingOfBanding hq hl h₁ h₂ bnd).hom
  let R := SSet.mapHomotopyCategory D.r
  let π := homMk D.τ ≫ D.δ.inv
  let e := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let b := homMk (bnd.piData.transportedTruncation D.hq D.hlim) ≫ bnd.iso.hom
  let t : J.obj (HomotopyCategory.mk (overcategoryVertex p₁)) ⟶ HomotopyCategory.mk A.val :=
    eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
  have hPull : (π ≫ R.map mark) ≫ e.hom = b := by
    simpa only [π, Category.assoc] using D.markingOfBanding_pullback hq hl h₁ h₂ bnd
  have hProj : J.map e.hom ≫ t = D.adj.counit.app (HomotopyCategory.mk A.val) :=
    sliceRightAdjointConstantIso_hom_projection hq hl h₁ h₂ D.adj
  have hMap : J.map (π ≫ R.map mark) ≫ J.map e.hom ≫ t = J.map b ≫ t :=
    ((Category.assoc _ _ t).symm).trans
      (congrArg (· ≫ t) ((J.map_comp _ _).symm.trans (congrArg J.map hPull)))
  have hStart : homMk D.totalTruncationEdge ≫ mark =
      (D.adj.homEquiv _ _).symm (π ≫ R.map mark) := by
    rw [Adjunction.homEquiv_naturality_right_symm]
    exact congrArg (· ≫ mark) D.homMk_totalTruncationEdge
  have hCompute :
      (D.adj.homEquiv _ _).symm (π ≫ R.map mark) = J.map b ≫ t :=
    (congrArg (J.map (π ≫ R.map mark) ≫ ·) hProj.symm).trans hMap
  exact hStart.trans hCompute

end

end

end HigherToposTheory.RelativeBandFunctor
