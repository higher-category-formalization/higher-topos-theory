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
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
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

/-! # Descending a fixed band marking

Descent identifies the marked band with the discrete coefficient in the base slice.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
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

/-- The comparison of a descended band with a discrete coefficient whose pullback realizes its
relative homotopy group. -/
def GerbeBandDescentData.descendMarking {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f) {A : (sliceAt X D.band.base) _⦋0⦌}
    (hA : letI : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (b : HomotopyCategory.mk D.t ≅
      (SSet.mapHomotopyCategory D.r).obj (HomotopyCategory.mk A)) :
    HomotopyCategory.mk D.band.sliceVertex ≅ HomotopyCategory.mk A := by
  let R := SSet.mapHomotopyCategory D.r
  let H := D.bijective_map_r D.band.isTruncatedObject_sliceVertex hA
  let K := D.bijective_map_r hA D.band.isTruncatedObject_sliceVertex
  let e := D.δ ≪≫ b
  let u := (Equiv.ofBijective _ H).symm e.hom
  let v := (Equiv.ofBijective _ K).symm e.inv
  have hu : R.map u = e.hom := (Equiv.ofBijective _ H).apply_symm_apply e.hom
  have hv : R.map v = e.inv := (Equiv.ofBijective _ K).apply_symm_apply e.inv
  refine ⟨u, v, ?_, ?_⟩
  · apply (D.bijective_map_r D.band.isTruncatedObject_sliceVertex
      D.band.isTruncatedObject_sliceVertex).injective
    change R.map (u ≫ v) = R.map (𝟙 _)
    rw [R.map_comp, R.map_id, hu, hv, e.hom_inv_id]
  · apply (D.bijective_map_r hA hA).injective
    change R.map (v ≫ u) = R.map (𝟙 _)
    rw [R.map_comp, R.map_id, hu, hv, e.inv_hom_id]

/-- Pulling the marking back along the gerbe recovers the given relative homotopy-group
identification. -/
theorem GerbeBandDescentData.map_descendMarking_hom {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f) {A : (sliceAt X D.band.base) _⦋0⦌}
    (hA : letI : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (b : HomotopyCategory.mk D.t ≅
      (SSet.mapHomotopyCategory D.r).obj (HomotopyCategory.mk A)) :
    (SSet.mapHomotopyCategory D.r).map (D.descendMarking hA b).hom = D.δ.hom ≫ b.hom :=
  (Equiv.ofBijective _ (D.bijective_map_r D.band.isTruncatedObject_sliceVertex hA)).apply_symm_apply _


/-- Equality of maps out of the descended band can be checked in the source gerbe's slice,
after the sphere truncation. -/
theorem GerbeBandDescentData.eq_iff_pullback_after_truncation {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f) {A : (sliceAt X D.band.base) _⦋0⦌}
    (hA : letI : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    {p q : HomotopyCategory.mk D.band.sliceVertex ⟶ HomotopyCategory.mk A} :
    p = q ↔
      homMk D.τ ≫ D.δ.inv ≫ (SSet.mapHomotopyCategory D.r).map p =
      homMk D.τ ≫ D.δ.inv ≫ (SSet.mapHomotopyCategory D.r).map q := by
  constructor
  · rintro rfl
    rfl
  · intro hpq
    let : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
    let rD := SSet.mapHomotopyCategory D.r
    have hR := isTruncatedObject_sliceRightAdjoint D.r D.hrAdj 0 _ hA
    apply (D.bijective_map_r D.band.isTruncatedObject_sliceVertex hA).injective
    change rD.map p = rD.map q
    apply (cancel_epi D.δ.inv).1
    exact (((isLocalizationMorphism_zero_iff_bijective D.τ).1 D.hτ).2 _ hR).injective hpq

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- A monoidal marking in the gerbe's slice descends to a monoidal marking of its band. -/
private theorem GerbeBandDescentData.isMonHom_descendMarking {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (D : GerbeBandDescentData hX m f) {A : (sliceAt X D.band.base) _⦋0⦌}
    (hA : letI : (sliceAt X D.band.base).Quasicategory := quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 A)
    (mA : letI := sliceHomotopyCart hX D.band.base; MonObj (HomotopyCategory.mk A))
    (b : HomotopyCategory.mk D.t ≅
      (SSet.mapHomotopyCategory D.r).obj (HomotopyCategory.mk A))
    (hb :
      letI := sliceHomotopyCart hX D.band.base
      letI := D.piData.cartSlice
      letI : PreservesLimits (SSet.mapHomotopyCategory D.r) := D.adj.rightAdjoint_preservesLimits
      letI : (SSet.mapHomotopyCategory D.r).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := mA
      let mRA := (SSet.mapHomotopyCategory D.r).monObjObj (X := HomotopyCategory.mk A)
      @IsMonHom _ _ _ _ _ D.grpObj.toMonObj mRA b.hom) :
    letI := sliceHomotopyCart hX D.band.base
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj mA (D.descendMarking hA b).hom := by
  let := sliceHomotopyCart hX D.band.base
  let := D.piData.cartSlice
  let R := SSet.mapHomotopyCategory D.r
  let : PreservesLimits R := D.adj.rightAdjoint_preservesLimits
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := mA
  let := D.band.sliceGrpObj
  let mRB := R.monObjObj (X := HomotopyCategory.mk D.band.sliceVertex)
  let mRA := R.monObjObj (X := HomotopyCategory.mk A)
  apply D.isMonHom_of_map_r hA mA _
  change @IsMonHom _ _ _ _ _ mRB mRA (R.map (D.descendMarking hA b).hom)
  rw [D.map_descendMarking_hom hA b]
  exact @isMonHom_comp' _ _ _ _ _ _ mRB D.grpObj.toMonObj mRA _ _ D.hδ_mon hb


end

end HigherToposTheory.RelativeBandFunctor
