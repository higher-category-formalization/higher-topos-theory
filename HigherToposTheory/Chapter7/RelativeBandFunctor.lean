module

public import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
public import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Relative band category, fixed band category, relative band functor, and banded mapping spaces

This module formalizes [HTT Notation 7.2.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749)
(April 9, 2017, printed pp. 731–732), the relative band functor `χ : Gerb_n(X) ⟶ N(Band(X))` and
fixed-band pullback `Gerb^A_n(X) := Gerb_n(X) ×_{N(Band(X))} N(Band_A(X))` following
[HTT Remark 7.2.2.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=749), and the exact
3-level mapping-space comparison for
[HTT Lemma 7.2.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=751) (printed pp. 733–734),
honoring the source erratum and 3-way component separation recorded on Hub `#3662`:

1. Ambient mapping space in `Fun(Δ¹, X)` (`leftMappingSpace f_arr g_arr`),
2. Unbanded gerbe mapping space in `Gerb_n(X)` (`leftMappingSpace f_u g_u`, the pullback-square
   component summand of Level 1),
3. Fixed-band gerbe mapping space in `Gerb^A_n(X)` (`leftMappingSpace f_A g_A`, the identity-band
   component summand `Z''` of Level 2 and Level 1).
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
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

/-! ## Section 1: Relative band category `Band(X)` (HTT Notation 7.2.2.22) -/

section RelativeBandCategory

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- Shorthand for the slice `∞`-topos `X_{/U}` over a vertex `U : X _⦋0⦌`. -/
abbrev sliceAt (X : SSet.{u + 1}) (U : X _⦋0⦌) : SSet.{u + 1} :=
  simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)

/-- Chosen Cartesian monoidal structure on `h(X_{/U})` for any `∞`-topos `X`. -/
@[instance_reducible]
def sliceHomotopyCart (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    CartesianMonoidalCategory (sliceAt X U).HomotopyCategory :=
  letI : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
  letI : HasFiniteProducts (sliceAt X U).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory hX U).hasFiniteProducts_homotopyCategory
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- Chosen Cartesian monoidal structure on `Disc(X_{/U})` for any `∞`-topos `X`. -/
@[instance_reducible]
def discSliceCart (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X U)) :=
  letI : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
  letI : HasFiniteProducts (discreteObjectsCategory (sliceAt X U)) :=
    (isInfinityTopos_simplicialOvercategory hX U).hasFiniteProducts_discreteObjectsCategory
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- Chosen braided structure on `Disc(X_{/U})` (unique by `Subsingleton (BraidedCategory _)`). -/
@[instance_reducible]
def discSliceBraided (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    letI := discSliceCart hX U
    BraidedCategory (discreteObjectsCategory (sliceAt X U)) :=
  letI := discSliceCart hX U
  BraidedCategory.ofCartesianMonoidalCategory

/-- The subcategory `O^(2)_X ⊆ Fun(Δ¹, X)` of `0`-truncated arrows and pullback squares. -/
abbrev discreteArrowCart (X : SSet.{u + 1}) [X.Quasicategory] : SSet.{u + 1} :=
  truncatedArrowPullbackSubcategory X 2

/-- Inclusion `O^(2)_X ⟶ Fun(Δ¹, X)`. -/
@[expose] def discreteArrowCartIncl (X : SSet.{u + 1}) [X.Quasicategory] :
    discreteArrowCart X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (truncatedArrowPullbackSubcategory X 2).ι ≫ (truncatedArrowFullSubcategory X 2).ι

/-- Target projection `O^(2)_X ⟶ X`. -/
@[expose] def discreteArrowCartTarget (X : SSet.{u + 1}) [X.Quasicategory] :
    discreteArrowCart X ⟶ X :=
  arrowClassPullbackTarget (truncatedArrows X 2)

theorem discreteArrowCartTarget_eq (X : SSet.{u + 1}) [X.Quasicategory] :
    discreteArrowCartTarget X = discreteArrowCartIncl X ≫ arrowEndpoint X 1 :=
  (Category.assoc _ _ _).symm

/-- Target projection `O^(2)_X ⟶ X` is a right fibration in every `∞`-topos. -/
theorem isRightFibration_discreteArrowCartTarget (hX : IsInfinityTopos.{u, u + 1} X) :
    IsRightFibration (discreteArrowCartTarget X) :=
  isRightFibration_truncatedArrowPullbackTarget 2 fun p ↦ by
    obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
    exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩

/-- `O^(2)_X` is a quasicategory in every `∞`-topos. -/
theorem quasicategory_discreteArrowCart (hX : IsInfinityTopos.{u, u + 1} X) :
    (discreteArrowCart X).Quasicategory := by
  have := (isRightFibration_discreteArrowCartTarget hX).innerFibration
  exact SSet.quasicategory_of_innerFibration (discreteArrowCartTarget X)

/-- **Objects of `Band(X)` (HTT Notation 7.2.2.22(1)).**
Pairs `(U, A)` where `U ∈ X` and `A` is an abelian group object of `Disc(X_{/U})`. -/
structure RelativeBand (hX : IsInfinityTopos.{u, u + 1} X) where
  base : X _⦋0⦌
  group :
    letI := discSliceCart hX base
    letI := discSliceBraided hX base
    CommGrp (discreteObjectsCategory (sliceAt X base))

/-- The underlying `0`-truncated vertex of `X_{/U}` for `(U, A) : RelativeBand hX`. -/
@[expose] def RelativeBand.discVertex {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    (truncatedObjects 0 (sliceAt X a.base) : SSet.{u + 1}) _⦋0⦌ :=
  letI := discSliceCart hX a.base
  letI := discSliceBraided hX a.base
  HomotopyCategory.objEquiv a.group.X

/-- The underlying vertex of `X_{/U}` for `(U, A) : RelativeBand hX`. -/
@[expose] def RelativeBand.sliceVertex {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    (sliceAt X a.base) _⦋0⦌ :=
  a.discVertex.val

omit [X.Quasicategory] in
theorem RelativeBand.isTruncatedObject_sliceVertex {hX : IsInfinityTopos.{u, u + 1} X}
    (a : RelativeBand hX) :
    letI : X.Quasicategory := hX.quasicategory_ambient
    letI : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 a.sliceVertex :=
  letI : X.Quasicategory := hX.quasicategory_ambient
  letI : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  (mem_fullSubcategory_obj_zero _ _).1 a.discVertex.property

/-- The underlying `GrpObj` structure on `a.sliceVertex` in `h(X_{/U})`. -/
@[instance_reducible]
def RelativeBand.sliceGrpObj {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    letI := sliceHomotopyCart hX a.base
    GrpObj (HomotopyCategory.mk a.sliceVertex) :=
  letI : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  letI := sliceHomotopyCart hX a.base
  letI := discSliceCart hX a.base
  letI := discSliceBraided hX a.base
  letI : PreservesFiniteProducts (discreteObjectsInclusion (sliceAt X a.base)) :=
    preservesFiniteProducts_discreteObjectsInclusion
      (isInfinityTopos_simplicialOvercategory hX a.base).connectivityAmbient.admitsFiniteColimits_op
  letI : (discreteObjectsInclusion (sliceAt X a.base)).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI : GrpObj ((discreteObjectsInclusion (sliceAt X a.base)).obj a.group.X) :=
    (discreteObjectsInclusion (sliceAt X a.base)).grpObjObj
  grpObjOfIso (eqToIso (show (discreteObjectsInclusion (sliceAt X a.base)).obj a.group.X =
      HomotopyCategory.mk a.sliceVertex by
    rw [← HomotopyCategory.objEquiv.symm_apply_apply a.group.X]
    rfl))

/-- The underlying vertex of `O^(2)_X` representing `(U, A) : RelativeBand hX`. -/
def RelativeBand.arrowVertex {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    (discreteArrowCart X) _⦋0⦌ :=
  letI : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let v := (overcategoryArrow (SSet.const a.base : (Δ[0] : SSet.{u + 1}) ⟶ X)).app (op ⦋0⦌)
    a.sliceVertex
  have hv : v ∈ (truncatedArrowFullSubcategory X 2).obj (op ⦋0⦌) := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, mem_truncatedArrowFullSubcategory_coe_zero]
    have htr : IsTruncatedMorphism (0 : ℤ) (overVertexEdgeStruct a.base a.sliceVertex) := by
      rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
        overcategoryVertex_overVertexEdgeStruct]
      exact a.isTruncatedObject_sliceVertex
    have hedge : (arrowVertexEdge v).edge = (overVertexEdgeStruct a.base a.sliceVertex).edge :=
      arrowVertexEdge_overcategoryArrow a.sliceVertex
    have h2 : ((2 : ℕ) : ℤ) - 2 = 0 := by norm_num
    rw [h2]
    exact (isTruncatedMorphism_iff_of_edge_eq hedge.symm).1 htr
  ⟨⟨v, hv⟩, mem_truncatedArrowPullbackSubcategory_zero 2 ⟨v, hv⟩⟩

@[simp]
theorem RelativeBand.discreteArrowCartIncl_arrowVertex {hX : IsInfinityTopos.{u, u + 1} X}
    (a : RelativeBand hX) :
    (discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex =
      (overcategoryArrow (SSet.const a.base : (Δ[0] : SSet.{u + 1}) ⟶ X)).app (op ⦋0⦌)
        a.sliceVertex := by
  rfl

private theorem const_app_zero {C D : SSet.{u}} (x : D _⦋0⦌) (y : C _⦋0⦌) :
    (SSet.const x : C ⟶ D).app (op ⦋0⦌) y = x := by
  have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm y) (SSet.const x : C ⟶ D)
  rw [SSet.comp_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem RelativeBand.discreteArrowCartTarget_arrowVertex {hX : IsInfinityTopos.{u, u + 1} X}
    (a : RelativeBand hX) :
    (discreteArrowCartTarget X).app (op ⦋0⦌) a.arrowVertex = a.base := by
  change ((overcategoryArrow (SSet.const a.base : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
      arrowEndpoint X 1).app (op ⦋0⦌) a.sliceVertex = a.base
  have h : overcategoryArrow (SSet.const a.base : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
      arrowEndpoint X 1 = SSet.const a.base := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  rw [h]
  exact const_app_zero a.base a.sliceVertex

/-- Lift an edge `s : Edge a.arrowVertex b.arrowVertex` of `O^(2)_X` to an edge of `ArrowsOver`
over its target edge `e : Edge a.base b.base`. -/
def liftEdgeToArrowsOver {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX}
    (s : Edge a.arrowVertex b.arrowVertex) :
    let e : Edge a.base b.base :=
      (s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b.sliceVertex) := by
  intro e
  let sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.yonedaEquiv.symm s.edge ≫ discreteArrowCartIncl X
  have hsArr : sArr ≫ arrowEndpoint X 1 = 𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [Category.id_comp, Category.assoc, ← discreteArrowCartTarget_eq]
    exact SSet.yonedaEquiv_symm_comp s.edge (discreteArrowCartTarget X)
  let m : (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e := pullback.lift sArr (𝟙 Δ[1]) hsArr
  refine Edge.mk (SSet.yonedaEquiv m) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.src_eq,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      have hsrc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌)) a.sliceVertex
      exact congrArg SSet.yonedaEquiv.symm hsrc.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have hsrc : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex) = stdSimplex.obj₀Equiv.symm 0 := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌)) a.sliceVertex
        exact h1.trans (const_app_zero _ _)
      change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const]
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.tgt_eq,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      have htgt := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌)) b.sliceVertex
      exact congrArg SSet.yonedaEquiv.symm htgt.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have htgt : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b.sliceVertex) = stdSimplex.obj₀Equiv.symm 1 := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval e) (op ⦋0⦌)) b.sliceVertex
        exact h1.trans (const_app_zero _ _)
      change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]

theorem liftEdgeToArrowsOver_map_toArrow {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} (s : Edge a.arrowVertex b.arrowVertex) :
    ((liftEdgeToArrowsOver s).map (ArrowsOver.toArrow _)).edge =
      (s.map (discreteArrowCartIncl X)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply, pullback.lift_fst, Edge.map_edge, SSet.yonedaEquiv_symm_comp]

/-- The slice morphism `a.sliceVertex ⟶ P.functor b.sliceVertex` in `h(X_{/a.base})` obtained by
factoring `liftEdgeToArrowsOver s` through a slice pullback `P` along the target edge of `s`. -/
def sliceMapOfEdge {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX}
    (s : Edge a.arrowVertex b.arrowVertex)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)) :
    HomotopyCategory.mk a.sliceVertex ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex) :=
  P.factorOverEdge (homMk (liftEdgeToArrowsOver s))

/-- A morphism `α : a.arrowVertex ⟶ b.arrowVertex` in `h(O^(2)_X)` is a **group pullback
morphism** if some (equivalently every) representative edge `s` and slice pullback `P` induce a
group homomorphism `a.sliceVertex ⟶ P.functor b.sliceVertex` in `h(X_{/a.base})`. -/
def IsGroupPullbackHom (hX : IsInfinityTopos.{u, u + 1} X) (a b : RelativeBand hX)
    (α : HomotopyCategory.mk a.arrowVertex ⟶ HomotopyCategory.mk b.arrowVertex) : Prop :=
  ∃ (s : Edge a.arrowVertex b.arrowVertex) (_ : homMk s = α)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)),
    letI := sliceHomotopyCart hX a.base
    letI := sliceHomotopyCart hX b.base
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := a.sliceGrpObj
    letI := b.sliceGrpObj
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
    IsMonHom (sliceMapOfEdge s P)

/-- `IsMonHom` for `SlicePullback.idIso` on any monoid object in `h(X_{/U})`. -/
private theorem isMonHom_idIso_inv (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌}
    (P : SlicePullback (SSet.const U) (SSet.const U) (SSet.yonedaEquiv.symm (Edge.id U).edge))
    (v : (sliceAt X U) _⦋0⦌)
    [letI := sliceHomotopyCart hX U; MonObj (HomotopyCategory.mk v)] :
    letI := sliceHomotopyCart hX U
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk v)
    IsMonHom (P.idIso v).inv := by
  let : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX U
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P
  let : (SSet.mapHomotopyCategory P.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let h := ((Functor.mapMonIdIso (C := (sliceAt X U).HomotopyCategory)).inv.app
      (Mon.mk (HomotopyCategory.mk v)) ≫
    ((SSet.mapHomotopyCategory P.functor).mapMonNatIso (idNatIso P)).inv.app
      (Mon.mk (HomotopyCategory.mk v))).isMonHom_hom
  have hEq : (𝟙 (HomotopyCategory.mk v) ≫ (P.idIso v).inv) = (P.idIso v).inv :=
    Category.id_comp _
  exact hEq ▸ h

/-- `IsMonHom` for `SlicePullback.compIso` on any monoid object in `h(X_{/z})`. -/
private theorem isMonHom_compIso_hom (hX : IsInfinityTopos.{u, u + 1} X) {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    (v : (sliceAt X z) _⦋0⦌)
    [letI := sliceHomotopyCart hX z; MonObj (HomotopyCategory.mk v)] :
    letI := sliceHomotopyCart hX x
    letI := sliceHomotopyCart hX y
    letI := sliceHomotopyCart hX z
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pf.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pf
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pg.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pg
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Ph.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Ph
    letI : (SSet.mapHomotopyCategory Pf.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : (SSet.mapHomotopyCategory Pg.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : (SSet.mapHomotopyCategory Ph.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj (HomotopyCategory.mk (Pg.functor.app (op ⦋0⦌) v)) :=
      (SSet.mapHomotopyCategory Pg.functor).monObjObj (HomotopyCategory.mk v)
    letI : MonObj (HomotopyCategory.mk
        (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))) :=
      (SSet.mapHomotopyCategory Pf.functor).monObjObj
        (HomotopyCategory.mk (Pg.functor.app (op ⦋0⦌) v))
    letI : MonObj (HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) v)) :=
      (SSet.mapHomotopyCategory Ph.functor).monObjObj (HomotopyCategory.mk v)
    IsMonHom (SlicePullback.compIso α Pf Pg Ph v).hom := by
  let : (sliceAt X x).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X z).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX x
  let := sliceHomotopyCart hX y
  let := sliceHomotopyCart hX z
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pf.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pf
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pg.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pg
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Ph.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Ph
  let : (SSet.mapHomotopyCategory Pf.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pg.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Ph.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  have h1 := ((Functor.mapMonCompIso
      (F := SSet.mapHomotopyCategory Pg.functor)
      (G := SSet.mapHomotopyCategory Pf.functor)).inv.app (Mon.mk (HomotopyCategory.mk v)) ≫
    ((SSet.mapHomotopyCategory Pg.functor ⋙ SSet.mapHomotopyCategory Pf.functor).mapMonNatIso
      (compNatIso α Pf Pg Ph)).hom.app (Mon.mk (HomotopyCategory.mk v))).isMonHom_hom
  have hEq : (𝟙 _ ≫ (SlicePullback.compIso α Pf Pg Ph v).hom) =
      (SlicePullback.compIso α Pf Pg Ph v).hom := Category.id_comp _
  exact hEq ▸ h1

private theorem homMk_ofEq_aux {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Composition formula for `sliceMapOfEdge` on a `2`-simplex `σ` of `O^(2)_X`. -/
theorem sliceMapOfEdge_comp {hX : IsInfinityTopos.{u, u + 1} X} {a b c : RelativeBand hX}
    {s₁ : Edge a.arrowVertex b.arrowVertex} {s₂ : Edge b.arrowVertex c.arrowVertex}
    {s₁₂ : Edge a.arrowVertex c.arrowVertex} (σ : Edge.CompStruct s₁ s₂ s₁₂)
    (P₁ : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s₁.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge))
    (P₂ : SlicePullback (SSet.const b.base) (SSet.const c.base)
      (SSet.yonedaEquiv.symm ((s₂.map (discreteArrowCartTarget X)).ofEq
        b.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex).edge))
    (P₁₂ : SlicePullback (SSet.const a.base) (SSet.const c.base)
      (SSet.yonedaEquiv.symm ((s₁₂.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex).edge)) :
    let e₁ : Edge a.base b.base := (s₁.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
    let e₂ : Edge b.base c.base := (s₂.map (discreteArrowCartTarget X)).ofEq
      b.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let e₁₂ : Edge a.base c.base := (s₁₂.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let α : Edge.CompStruct e₁ e₂ e₁₂ :=
      Edge.CompStruct.mk ((discreteArrowCartTarget X).app (op ⦋2⦌) σ.simplex)
        (by
          rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 2, σ.d₂]; rfl)
        (by
          rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 0, σ.d₀]; rfl)
        (by
          rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 1, σ.d₁]; rfl)
    sliceMapOfEdge s₁ P₁ ≫
        homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂) ≫
        (SlicePullback.compIso α P₁ P₂ P₁₂ c.sliceVertex).hom =
      sliceMapOfEdge s₁₂ P₁₂ := by
  intro e₁ e₂ e₁₂ α
  let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle α) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 this))
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌)
        (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) c.sliceVertex) :=
    ((P₁₂.overEdge c.sliceVertex).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have heh_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eh.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((P₁₂.overEdge c.sliceVertex).map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, P₁₂.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact P₁₂.isCartesianEdge_square c.sliceVertex
  have hB : Function.Bijective fun χ : HomotopyCategory.mk a.sliceVertex ⟶
      HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex) ↦
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk eh :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      heh_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α a.sliceVertex _)
  have heh_eq : homMk eh = ArrowsOverTriangle.map₀₂ α (homMk (P₁₂.overEdge c.sliceVertex)) := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_aux, homotopyCategoryMap_homMk]
  refine hB.1 ?_
  dsimp only
  rw [heh_eq, homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    SlicePullback.compIso_hom_spec α P₁ P₂ P₁₂ c.sliceVertex]
  have hnat : homotopyCategoryMap (ArrowsOver.ofSource e₁)
        (homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂)) ≫
      homMk (P₁.overEdge (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) =
      homMk (P₁.overEdge b.sliceVertex) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e₁) (sliceMapOfEdge s₂ P₂) := by
    obtain ⟨eg, heg⟩ : ∃ eg : Edge b.sliceVertex (P₂.functor.app (op ⦋0⦌) c.sliceVertex),
        homMk eg = sliceMapOfEdge s₂ P₂ :=
      exists_edge_of_homotopyCategory_hom (sliceMapOfEdge s₂ P₂)
    rw [← heg, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (P₁.homMk_overEdge_naturality eg).symm
  rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α)
      (homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂))),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, hnat, ArrowsOverTriangle.map₀₁_comp_ofTarget,
    ← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (sliceMapOfEdge s₁ P₁)),
    ← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (sliceMapOfEdge s₁ P₁)),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, sliceMapOfEdge, P₁.factorOverEdge_spec,
    Category.assoc, ← ArrowsOverTriangle.map₁₂_comp_ofSource, sliceMapOfEdge, P₂.factorOverEdge_spec,
    ← ArrowsOverTriangle.map₀₂_comp_ofSource, sliceMapOfEdge, P₁₂.factorOverEdge_spec]
  -- Compare the lifted 2-simplex `σ` directly in `ArrowsOverTriangle α`.
  let σArr : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.yonedaEquiv.symm σ.simplex ≫ discreteArrowCartIncl X
  have hσArr : σArr ≫ arrowEndpoint X 1 = 𝟙 Δ[2] ≫ SSet.yonedaEquiv.symm α.simplex := by
    rw [Category.id_comp, Category.assoc, ← discreteArrowCartTarget_eq]
    exact SSet.yonedaEquiv_symm_comp σ.simplex (discreteArrowCartTarget X)
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle α := pullback.lift σArr (𝟙 Δ[2]) hσArr
  have hτ_d₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₁).edge ≫ ArrowsOverTriangle.ofEdge₀₁ α := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        σ.d₂, Category.assoc, ArrowsOverTriangle.ofEdge₀₁_toArrow,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, ← Edge.map_edge,
        liftEdgeToArrowsOver_map_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toTriangle, ← Category.assoc]
      have h1 : SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₁).edge ≫ ArrowsOver.toInterval e₁ =
          𝟙 Δ[1] := by
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
      rw [h1, Category.id_comp]
  have hτ_d₀ : stdSimplex.δ (0 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₂).edge ≫ ArrowsOverTriangle.ofEdge₁₂ α := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        σ.d₀, Category.assoc, ArrowsOverTriangle.ofEdge₁₂_toArrow,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, ← Edge.map_edge,
        liftEdgeToArrowsOver_map_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, ← Category.assoc]
      have h1 : SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₂).edge ≫ ArrowsOver.toInterval e₂ =
          𝟙 Δ[1] := by
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
      rw [h1, Category.id_comp]
  have hτ_d₁ : stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₁₂).edge ≫ ArrowsOverTriangle.ofEdge₀₂ α := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        σ.d₁, Category.assoc, ArrowsOverTriangle.ofEdge₀₂_toArrow,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, ← Edge.map_edge,
        liftEdgeToArrowsOver_map_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, ← Category.assoc]
      have h1 : SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s₁₂).edge ≫ ArrowsOver.toInterval e₁₂ =
          𝟙 Δ[1] := by
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
      rw [h1, Category.id_comp]
  let f₀₁ : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) b.sliceVertex) :=
    ((liftEdgeToArrowsOver s₁).map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
  let f₁₂ : Edge ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) b.sliceVertex)
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) c.sliceVertex) :=
    ((liftEdgeToArrowsOver s₂).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
  let f₀₂ : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) c.sliceVertex) :=
    ((liftEdgeToArrowsOver s₁₂).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hcomp : homMk f₀₁ ≫ homMk f₁₂ = homMk f₀₂ :=
    HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ_d₂, SSet.yonedaEquiv_symm_comp,
          Equiv.apply_symm_apply]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ_d₀, SSet.yonedaEquiv_symm_comp,
          Equiv.apply_symm_apply]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ_d₁, SSet.yonedaEquiv_symm_comp,
          Equiv.apply_symm_apply]; rfl))
  have h01 : ArrowsOverTriangle.map₀₁ α (homMk (liftEdgeToArrowsOver s₁)) = homMk f₀₁ := by
    dsimp only [f₀₁, ArrowsOverTriangle.map₀₁]
    rw [homMk_ofEq_aux, homotopyCategoryMap_homMk]
  have h12 : ArrowsOverTriangle.map₁₂ α (homMk (liftEdgeToArrowsOver s₂)) = homMk f₁₂ := by
    dsimp only [f₁₂, ArrowsOverTriangle.map₁₂]
    rw [homMk_ofEq_aux, homotopyCategoryMap_homMk]
  have h02 : ArrowsOverTriangle.map₀₂ α (homMk (liftEdgeToArrowsOver s₁₂)) = homMk f₀₂ := by
    dsimp only [f₀₂, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_aux, homotopyCategoryMap_homMk]
  rw [h01, h12, h02, hcomp]

private theorem targetEdge_id_eq {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX) :
    ((Edge.id a.arrowVertex).map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex a.discreteArrowCartTarget_arrowVertex =
      Edge.id a.base := by
  apply Edge.ext
  have hσ : (discreteArrowCartTarget X).app (op ⦋1⦌) ((discreteArrowCart X).σ 0 a.arrowVertex) =
      X.σ 0 ((discreteArrowCartTarget X).app (op ⦋0⦌) a.arrowVertex) :=
    SSet.σ_naturality_apply (discreteArrowCartTarget X) (0 : Fin 1) a.arrowVertex
  exact hσ.trans (congrArg (X.σ 0) a.discreteArrowCartTarget_arrowVertex)

/-- For `Edge.id a.arrowVertex` and any slice pullback `P` along its target edge,
`sliceMapOfEdge (Edge.id a.arrowVertex) P` is a monoid homomorphism. -/
private theorem isMonHom_sliceMapOfEdge_id {hX : IsInfinityTopos.{u, u + 1} X} (a : RelativeBand hX)
    (P : SlicePullback (SSet.const a.base) (SSet.const a.base)
      (SSet.yonedaEquiv.symm (((Edge.id a.arrowVertex).map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex a.discreteArrowCartTarget_arrowVertex).edge)) :
    letI := sliceHomotopyCart hX a.base
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := a.sliceGrpObj
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) a.sliceVertex)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk a.sliceVertex)
    IsMonHom (sliceMapOfEdge (Edge.id a.arrowVertex) P) := by
  let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX a.base
  let := a.sliceGrpObj
  have hGen : ∀ (e : Edge a.base a.base) (he : e = Edge.id a.base)
      (Pe : SlicePullback (SSet.const a.base) (SSet.const a.base) (SSet.yonedaEquiv.symm e.edge))
      (s : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex)
            ((ArrowsOver.ofTarget e).app (op ⦋0⦌) a.sliceVertex)),
      (s.map (ArrowsOver.toArrow e)).edge =
        ((idArrowOverId a.base a.sliceVertex).map (ArrowsOver.toArrow (Edge.id a.base))).edge →
      (s.map (ArrowsOver.toInterval e)).edge =
        ((idArrowOverId a.base a.sliceVertex).map (ArrowsOver.toInterval (Edge.id a.base))).edge →
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pe.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX Pe
      letI : (SSet.mapHomotopyCategory Pe.functor).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI : MonObj (HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) a.sliceVertex)) :=
        (SSet.mapHomotopyCategory Pe.functor).monObjObj (HomotopyCategory.mk a.sliceVertex)
      IsMonHom (Pe.factorOverEdge (homMk s)) := by
    rintro _ rfl Pe s hs₁ hs₂
    have hEq : Pe.factorOverEdge (homMk s) = (Pe.idIso a.sliceVertex).inv := by
      symm
      refine Pe.eq_factorOverEdge (homMk s) ?_
      refine (Pe.idIso_inv_comp_overEdge a.sliceVertex).trans (congrArg homMk (Edge.ext ?_))
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, SSet.yonedaEquiv_symm_comp,
          ← Edge.map_edge, hs₁]
      · rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, SSet.yonedaEquiv_symm_comp,
          ← Edge.map_edge, hs₂]
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pe.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pe
    let : (SSet.mapHomotopyCategory Pe.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : MonObj (HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) a.sliceVertex)) :=
      (SSet.mapHomotopyCategory Pe.functor).monObjObj (HomotopyCategory.mk a.sliceVertex)
    rw [hEq]
    exact isMonHom_idIso_inv hX Pe a.sliceVertex
  refine hGen _ (targetEdge_id_eq a) P (liftEdgeToArrowsOver (Edge.id a.arrowVertex)) ?_ ?_
  · rw [liftEdgeToArrowsOver_map_toArrow, idArrowOverId_map_toArrow]
    have hσ : (discreteArrowCartIncl X).app (op ⦋1⦌) ((discreteArrowCart X).σ 0 a.arrowVertex) =
        ((ihom (Δ[1] : SSet.{u + 1})).obj X).σ 0
          ((discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex) :=
      SSet.σ_naturality_apply (discreteArrowCartIncl X) (0 : Fin 1) a.arrowVertex
    exact hσ
  · apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ =
      SSet.yonedaEquiv.symm (idArrowOverId a.base a.sliceVertex).edge ≫ _
    rw [Equiv.symm_apply_apply, pullback.lift_snd, yonedaEquiv_symm_idArrowOverId,
      Category.assoc, constOverId, pullback.lift_snd]
    exact (lift_snd (SSet.const a.sliceVertex) (𝟙 (Δ[1] : SSet.{u + 1}))).symm

/-- `IsGroupPullbackHom` holds for the identity morphism in `h(O^(2)_X)`. -/
theorem isGroupPullbackHom_id (hX : IsInfinityTopos.{u, u + 1} X) (a : RelativeBand hX) :
    IsGroupPullbackHom hX a a (𝟙 (HomotopyCategory.mk a.arrowVertex)) := by
  let e : Edge a.base a.base :=
    ((Edge.id a.arrowVertex).map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex a.discreteArrowCartTarget_arrowVertex
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e
  exact ⟨Edge.id a.arrowVertex, HomotopyCategory.homMk_id _, P, isMonHom_sliceMapOfEdge_id a P⟩

private theorem isMonHom_inv_of_iso {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y : C} [MonObj X] [MonObj Y] (e : X ≅ Y) (hf : IsMonHom e.hom) :
    IsMonHom e.inv where
  one_hom := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, hf.one_hom]
  mul_hom := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, hf.mul_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, e.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]

private theorem isMonHom_comp' {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y Z : C} [MonObj X] [MonObj Y] [MonObj Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsMonHom f) (hg : IsMonHom g) : IsMonHom (f ≫ g) where
  one_hom := by rw [← Category.assoc, hf.one_hom, hg.one_hom]
  mul_hom := by
    rw [← Category.assoc, hf.mul_hom, Category.assoc, hg.mul_hom, ← Category.assoc,
      ← MonoidalCategory.tensorHom_comp_tensorHom]

set_option backward.isDefEq.respectTransparency false in
/-- `IsGroupPullbackHom` is closed under composition in `h(O^(2)_X)`. -/
theorem isGroupPullbackHom_comp (hX : IsInfinityTopos.{u, u + 1} X) {a b c : RelativeBand hX}
    {α : HomotopyCategory.mk a.arrowVertex ⟶ HomotopyCategory.mk b.arrowVertex}
    {β : HomotopyCategory.mk b.arrowVertex ⟶ HomotopyCategory.mk c.arrowVertex}
    (hα : IsGroupPullbackHom hX a b α) (hβ : IsGroupPullbackHom hX b c β) :
    IsGroupPullbackHom hX a c (α ≫ β) := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨s₁, hs₁, P₁, hmon₁⟩ := hα
  obtain ⟨s₂, hs₂, P₂, hmon₂⟩ := hβ
  obtain ⟨s₁₂, hs₁₂⟩ : ∃ s : Edge a.arrowVertex c.arrowVertex, homMk s = α ≫ β :=
    exists_edge_of_homotopyCategory_hom (α ≫ β)
  have hcomp : homMk s₁ ≫ homMk s₂ = homMk s₁₂ := by rw [hs₁, hs₂, hs₁₂]
  obtain ⟨σ⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let e₁₂ : Edge a.base c.base :=
    (s₁₂.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
  obtain ⟨P₁₂⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e₁₂
  refine ⟨s₁₂, hs₁₂, P₁₂, ?_⟩
  let := sliceHomotopyCart hX a.base
  let := sliceHomotopyCart hX b.base
  let := sliceHomotopyCart hX c.base
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₁
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₂.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₂
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁₂.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₁₂
  let : (SSet.mapHomotopyCategory P₁.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory P₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory P₁₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := a.sliceGrpObj
  let := b.sliceGrpObj
  let := c.sliceGrpObj
  let mC2 : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
    (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
  let mB1 : MonObj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex)) :=
    (SSet.mapHomotopyCategory P₁.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
  let mC12 : MonObj (HomotopyCategory.mk
      (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex))) :=
    (SSet.mapHomotopyCategory P₁.functor).monObjObj
      (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
  let mC12' : MonObj (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
    (SSet.mapHomotopyCategory P₁₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
  let e₁ : Edge a.base b.base := (s₁.map (discreteArrowCartTarget X)).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  let e₂ : Edge b.base c.base := (s₂.map (discreteArrowCartTarget X)).ofEq
    b.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
  let αBase : Edge.CompStruct e₁ e₂ e₁₂ :=
    Edge.CompStruct.mk ((discreteArrowCartTarget X).app (op ⦋2⦌) σ.simplex)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 2, σ.d₂]; rfl)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 0, σ.d₀]; rfl)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 1, σ.d₁]; rfl)
  rw [← sliceMapOfEdge_comp σ P₁ P₂ P₁₂]
  have h1 : @IsMonHom _ _ _ (HomotopyCategory.mk a.sliceVertex)
      (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex)) _ mB1 (sliceMapOfEdge s₁ P₁) :=
    hmon₁
  have h2 : @IsMonHom _ _ _ (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex))
      (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
      mB1 mC12 (homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂)) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P₁.functor) _
      (HomotopyCategory.mk b.sliceVertex)
      (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
      _ mC2 (sliceMapOfEdge s₂ P₂) hmon₂
  have h3 : @IsMonHom _ _ _
      (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
      (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
      mC12 mC12' (SlicePullback.compIso αBase P₁ P₂ P₁₂ c.sliceVertex).hom :=
    isMonHom_compIso_hom hX αBase P₁ P₂ P₁₂ c.sliceVertex
  exact isMonHom_comp' h1 (isMonHom_comp' h2 h3)

/-- **Morphisms of `Band(X)` (HTT Notation 7.2.2.22(2)).** -/
@[ext]
structure RelativeBand.Hom {hX : IsInfinityTopos.{u, u + 1} X} (a b : RelativeBand hX) where
  hom : HomotopyCategory.mk a.arrowVertex ⟶ HomotopyCategory.mk b.arrowVertex
  isGroupHom : IsGroupPullbackHom hX a b hom

instance instCategoryRelativeBand (hX : IsInfinityTopos.{u, u + 1} X) :
    Category.{u + 1} (RelativeBand hX) where
  Hom a b := RelativeBand.Hom a b
  id a := ⟨𝟙 _, isGroupPullbackHom_id hX a⟩
  comp f g := ⟨f.hom ≫ g.hom, isGroupPullbackHom_comp hX f.isGroupHom g.isGroupHom⟩
  id_comp f := RelativeBand.Hom.ext (Category.id_comp f.hom)
  comp_id f := RelativeBand.Hom.ext (Category.comp_id f.hom)
  assoc f g h := RelativeBand.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The forgetful functor `Band(X) ⥤ h(O^(2)_X)`. -/
def relativeBandToDiscreteArrows (hX : IsInfinityTopos.{u, u + 1} X) :
    RelativeBand hX ⥤ (discreteArrowCart X).HomotopyCategory where
  obj a := HomotopyCategory.mk a.arrowVertex
  map f := f.hom

private theorem eqToHom_conj_comp {C : Type*} [Category* C]
    {x x' y y' z z' : C} (hx : x' = x) (hy : y = y') (hz : z = z')
    (f : x ⟶ y) (g : y ⟶ z) :
    eqToHom hx ≫ (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx ≫ f ≫ eqToHom hy) ≫ (eqToHom hy.symm ≫ g ≫ eqToHom hz) := by
  subst hx hy hz
  simp

private theorem eqToHom_conj_cancel {C : Type*} [Category* C]
    {x x' y y' : C} (hx : x' = x) (hy : y = y') {f g : x ⟶ y}
    (h : eqToHom hx ≫ f ≫ eqToHom hy = eqToHom hx ≫ g ≫ eqToHom hy) : f = g := by
  subst hx hy
  simpa using h

/-- Object equation for `SSet.mapHomotopyCategory (discreteArrowCartTarget X)` on `a.arrowVertex`. -/
theorem RelativeBand.mapTarget_obj_arrowVertex {hX : IsInfinityTopos.{u, u + 1} X}
    (a : RelativeBand hX) :
    (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).obj (HomotopyCategory.mk a.arrowVertex) =
      HomotopyCategory.mk a.base :=
  congrArg HomotopyCategory.mk a.discreteArrowCartTarget_arrowVertex

private theorem relativeBandToBase_map_id_aux {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x : C} {y : D} (h : F.obj x = y) :
    eqToHom h.symm ≫ F.map (𝟙 x) ≫ eqToHom h = 𝟙 y := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private theorem relativeBandToBase_map_comp_aux {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x y z : C} {x' y' z' : D}
    (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z')
    (f : x ⟶ y) (g : y ⟶ z) :
    eqToHom hx.symm ≫ F.map (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx.symm ≫ F.map f ≫ eqToHom hy) ≫ (eqToHom hy.symm ≫ F.map g ≫ eqToHom hz) := by
  rw [CategoryTheory.Functor.map_comp]
  exact eqToHom_conj_comp hx.symm hy hz (F.map f) (F.map g)

/-- The forgetful functor `Band(X) ⥤ hX` sending `(U, A) ↦ U` (HTT Notation 7.2.2.22). -/
def relativeBandToBase (hX : IsInfinityTopos.{u, u + 1} X) :
    RelativeBand hX ⥤ X.HomotopyCategory where
  obj a := HomotopyCategory.mk a.base
  map {a b} f :=
    eqToHom a.mapTarget_obj_arrowVertex.symm ≫
      (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map f.hom ≫
      eqToHom b.mapTarget_obj_arrowVertex
  map_id a :=
    relativeBandToBase_map_id_aux (SSet.mapHomotopyCategory (discreteArrowCartTarget X))
      a.mapTarget_obj_arrowVertex
  map_comp {a b c} f g :=
    relativeBandToBase_map_comp_aux (SSet.mapHomotopyCategory (discreteArrowCartTarget X))
      a.mapTarget_obj_arrowVertex b.mapTarget_obj_arrowVertex c.mapTarget_obj_arrowVertex
      f.hom g.hom

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism in `RelativeBand hX` induces a monoid isomorphism on EVERY representative edge
`s` and EVERY slice pullback `P`. -/
theorem isMonHom_sliceMapOfEdge_of_isGroupPullbackHom {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} {α : HomotopyCategory.mk a.arrowVertex ⟶ HomotopyCategory.mk b.arrowVertex}
    (hα : IsGroupPullbackHom hX a b α)
    (s : Edge a.arrowVertex b.arrowVertex) (hs : homMk s = α)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)) :
    letI := sliceHomotopyCart hX a.base
    letI := sliceHomotopyCart hX b.base
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := a.sliceGrpObj
    letI := b.sliceGrpObj
    letI : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) :=
      (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
    IsMonHom (sliceMapOfEdge s P) := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨s₀, hs₀, P₀, hmon₀⟩ := hα
  have hcomp : homMk s₀ ≫ homMk (Edge.id b.arrowVertex) = homMk s := by
    rw [hs₀, HomotopyCategory.homMk_id, Category.comp_id, hs]
  obtain ⟨σ⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  obtain ⟨Pid⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
    (((Edge.id b.arrowVertex).map (discreteArrowCartTarget X)).ofEq
      b.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex)
  let := sliceHomotopyCart hX a.base
  let := sliceHomotopyCart hX b.base
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₀.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P₀
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pid.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pid
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P
  let : (SSet.mapHomotopyCategory P₀.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory Pid.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := a.sliceGrpObj
  let := b.sliceGrpObj
  let mBid : MonObj (HomotopyCategory.mk (Pid.functor.app (op ⦋0⦌) b.sliceVertex)) :=
    (SSet.mapHomotopyCategory Pid.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
  let mB0 : MonObj (HomotopyCategory.mk (P₀.functor.app (op ⦋0⦌) b.sliceVertex)) :=
    (SSet.mapHomotopyCategory P₀.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
  let mB0id : MonObj (HomotopyCategory.mk
      (P₀.functor.app (op ⦋0⦌) (Pid.functor.app (op ⦋0⦌) b.sliceVertex))) :=
    (SSet.mapHomotopyCategory P₀.functor).monObjObj
      (HomotopyCategory.mk (Pid.functor.app (op ⦋0⦌) b.sliceVertex))
  let mBP : MonObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) :=
    (SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
  let e₀ : Edge a.base b.base := (s₀.map (discreteArrowCartTarget X)).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  let eid : Edge b.base b.base := ((Edge.id b.arrowVertex).map (discreteArrowCartTarget X)).ofEq
    b.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  let e : Edge a.base b.base := (s.map (discreteArrowCartTarget X)).ofEq
    a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  let αBase : Edge.CompStruct e₀ eid e :=
    Edge.CompStruct.mk ((discreteArrowCartTarget X).app (op ⦋2⦌) σ.simplex)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 2, σ.d₂]; rfl)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 0, σ.d₀]; rfl)
      (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 1, σ.d₁]; rfl)
  rw [← sliceMapOfEdge_comp σ P₀ Pid P]
  have h1 : @IsMonHom _ _ _ (HomotopyCategory.mk a.sliceVertex)
      (HomotopyCategory.mk (P₀.functor.app (op ⦋0⦌) b.sliceVertex)) _ mB0 (sliceMapOfEdge s₀ P₀) :=
    hmon₀
  have hIdMon : @IsMonHom _ _ _ (HomotopyCategory.mk b.sliceVertex)
      (HomotopyCategory.mk (Pid.functor.app (op ⦋0⦌) b.sliceVertex)) _ mBid
      (sliceMapOfEdge (Edge.id b.arrowVertex) Pid) :=
    isMonHom_sliceMapOfEdge_id b Pid
  have h2 : @IsMonHom _ _ _ (HomotopyCategory.mk (P₀.functor.app (op ⦋0⦌) b.sliceVertex))
      (HomotopyCategory.mk (P₀.functor.app (op ⦋0⦌) (Pid.functor.app (op ⦋0⦌) b.sliceVertex)))
      mB0 mB0id
      (homotopyCategoryMap P₀.functor (sliceMapOfEdge (Edge.id b.arrowVertex) Pid)) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P₀.functor) _
      (HomotopyCategory.mk b.sliceVertex)
      (HomotopyCategory.mk (Pid.functor.app (op ⦋0⦌) b.sliceVertex))
      _ mBid _ hIdMon
  have h3 : @IsMonHom _ _ _
      (HomotopyCategory.mk (P₀.functor.app (op ⦋0⦌) (Pid.functor.app (op ⦋0⦌) b.sliceVertex)))
      (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex))
      mB0id mBP (SlicePullback.compIso αBase P₀ Pid P b.sliceVertex).hom :=
    isMonHom_compIso_hom hX αBase P₀ Pid P b.sliceVertex
  exact isMonHom_comp' h1 (isMonHom_comp' h2 h3)

/-- Every `sliceMapOfEdge s P` is an isomorphism in `h(X_{/a.base})` (because edges of `O^(2)_X`
are pullback squares in `X`, hence Cartesian over the target). -/
theorem isIso_sliceMapOfEdge {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX}
    (s : Edge a.arrowVertex b.arrowVertex)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge)) :
    IsIso (sliceMapOfEdge s P) := by
  let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
  let e : Edge a.base b.base :=
    (s.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
  have hsCart : IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm s.edge ≫ discreteArrowCartIncl X) := by
    have hmem := (mem_truncatedArrowPullbackSubcategory_iff 2 (fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩) s.edge.val).1 s.edge.property
    have hlim := hmem (𝟙 Δ[1])
    rw [Category.id_comp] at hlim
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have heq : SSet.yonedaEquiv.symm s.edge ≫ discreteArrowCartIncl X =
        SSet.yonedaEquiv.symm s.edge.val ≫ (truncatedArrowFullSubcategory X 2).ι := by
      rw [discreteArrowCartIncl, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    rwa [heq]
  have hOverCart : IsCartesianEdge (ArrowsOver.toInterval e)
      (SSet.yonedaEquiv.symm (liftEdgeToArrowsOver s).edge) := by
    have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, liftEdgeToArrowsOver_map_toArrow,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact hsCart
  have hB₁ := (ArrowsOver.bijective_comp (liftEdgeToArrowsOver s) hOverCart
    (ArrowsOver.ofSource_app_toInterval e _ _)).comp
    (ArrowsOver.bijective_map_ofSource (P.functor.app (op ⦋0⦌) b.sliceVertex) a.sliceVertex)
  obtain ⟨g, hg⟩ := hB₁.2 (homMk (P.overEdge b.sliceVertex))
  change homotopyCategoryMap (ArrowsOver.ofSource e) g ≫ homMk (liftEdgeToArrowsOver s) =
    homMk (P.overEdge b.sliceVertex) at hg
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply ((ArrowsOver.bijective_comp (liftEdgeToArrowsOver s) hOverCart
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource a.sliceVertex a.sliceVertex)).1
    change homotopyCategoryMap (ArrowsOver.ofSource e) (sliceMapOfEdge s P ≫ g) ≫
        homMk (liftEdgeToArrowsOver s) =
      homotopyCategoryMap (ArrowsOver.ofSource e) (𝟙 (HomotopyCategory.mk a.sliceVertex)) ≫
        homMk (liftEdgeToArrowsOver s)
    rw [homotopyCategoryMap_comp, Category.assoc, hg, sliceMapOfEdge, P.factorOverEdge_spec]
    have hId : homotopyCategoryMap (ArrowsOver.ofSource e) (𝟙 (HomotopyCategory.mk a.sliceVertex)) =
        𝟙 _ := (SSet.mapHomotopyCategory (ArrowsOver.ofSource e)).map_id _
    rw [hId, Category.id_comp]
  · apply ((ArrowsOver.bijective_comp (P.overEdge b.sliceVertex)
      (P.isCartesianEdge_overEdge b.sliceVertex) (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource (P.functor.app (op ⦋0⦌) b.sliceVertex)
        (P.functor.app (op ⦋0⦌) b.sliceVertex))).1
    change homotopyCategoryMap (ArrowsOver.ofSource e) (g ≫ sliceMapOfEdge s P) ≫
        homMk (P.overEdge b.sliceVertex) =
      homotopyCategoryMap (ArrowsOver.ofSource e)
        (𝟙 (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex))) ≫
        homMk (P.overEdge b.sliceVertex)
    rw [homotopyCategoryMap_comp, Category.assoc, sliceMapOfEdge, P.factorOverEdge_spec, hg]
    have hId : homotopyCategoryMap (ArrowsOver.ofSource e)
        (𝟙 (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex))) = 𝟙 _ :=
      (SSet.mapHomotopyCategory (ArrowsOver.ofSource e)).map_id _
    rw [hId, Category.id_comp]

end RelativeBandCategory

/-! ## Section 2: Fixed band category `Band_A(X)` and fibration in groupoids `φ` -/

section FixedBandCategory

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **General fact:** For any category `C` (with `C : Type u`, `[Category.{u} C]`) and any object
`c : C`, the forgetful functor `Over.forget c : Over c ⥤ C` is fibered in groupoids. -/
theorem fiberedInGroupoids_over_forget {C : Type u} [Category.{u} C] (c : C) :
    FiberedInGroupoids (Over.forget c) := by
  rw [FiberedInGroupoids, CofiberedInGroupoids]
  constructor
  · intro x y f
    refine ⟨op (Over.mk (f.unop ≫ x.unop.hom)),
      (CategoryTheory.Over.homMk f.unop rfl).op, rfl, ?_⟩
    simp [eqToHom_refl]
  · intro x y f z
    constructor
    · intro k₁ k₂ hk
      have hfst : (nerveArrowFactorizationMap (Over.forget c).op f z k₁).val.2 =
          (nerveArrowFactorizationMap (Over.forget c).op f z k₂).val.2 :=
        congrArg (fun p ↦ p.val.2) hk
      change (Over.forget c).op.map k₁ = (Over.forget c).op.map k₂ at hfst
      exact Quiver.Hom.unop_inj (Over.OverMorphism.ext (congrArg Quiver.Hom.unop hfst))
    · rintro ⟨⟨g, h⟩, hgh⟩
      have hcomm : h.unop ≫ y.unop.hom = z.unop.hom := by
        have h1 : h.unop ≫ f.unop.left = g.unop.left := by
          have := congrArg Quiver.Hom.unop hgh
          simpa [Functor.op_map] using this
        calc h.unop ≫ y.unop.hom
            = h.unop ≫ (f.unop.left ≫ x.unop.hom) := by rw [Over.w f.unop]
          _ = (h.unop ≫ f.unop.left) ≫ x.unop.hom := (Category.assoc _ _ _).symm
          _ = g.unop.left ≫ x.unop.hom := by rw [h1]
          _ = z.unop.hom := Over.w g.unop
      refine ⟨(CategoryTheory.Over.homMk h.unop hcomm).op, Subtype.ext (Prod.ext ?_ rfl)⟩
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      have h1 : h.unop ≫ f.unop.left = g.unop.left := by
        have := congrArg Quiver.Hom.unop hgh
        simpa [Functor.op_map] using this
      exact h1

/-- Transport `A : CommGrp (discreteObjectsCategory X)` along the equivalence `Disc(X_{/t}) ≃ Disc(X)`
induced by `simplicialOvercategoryProjection (const t)` for a final vertex `t`. -/
def finalBandObjectGroup (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    letI := discSliceCart hX t
    letI := discSliceBraided hX t
    CommGrp (discreteObjectsCategory (sliceAt X t)) := by
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  let := discSliceCart hX t
  let := discSliceBraided hX t
  have htriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have htriv_cat : categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  have hproj_trunc : ∀ v : (sliceAt X t) _⦋0⦌, IsTruncatedObject 0 v →
      IsTruncatedObject 0 ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) :=
    fun v hv ↦ (isTruncatedObject_iff_of_categoricalEquivalence htriv_cat v).2 hv
  let πDisc : discreteObjectsCategory (sliceAt X t) ⥤ discreteObjectsCategory X :=
    SSet.mapHomotopyCategory
      (truncatedObjectsMap (simplicialOvercategoryProjection (SSet.const t)) 0 hproj_trunc)
  let πProj : (sliceAt X t).HomotopyCategory ⥤ X.HomotopyCategory :=
    SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hEqvProj : πProj.IsEquivalence :=
    (isCategoricalEquivalence_sliceProjection_of_isFinal ht).isEquivalence_mapHomotopyCategory
  have hπ_eqv : πDisc.IsEquivalence := by
    let ffT := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (sliceAt X t))).ordinary.some
    let ffX := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some
    have hcomp : πDisc ⋙ discreteObjectsInclusion X =
        discreteObjectsInclusion (sliceAt X t) ⋙ πProj := by
      have h1 : ∀ {A B D : SSet.{u + 1}} (p : A ⟶ B) (q : B ⟶ D),
          SSet.mapHomotopyCategory p ⋙ SSet.mapHomotopyCategory q =
            SSet.mapHomotopyCategory (p ≫ q) := fun p q ↦
        congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p q).symm
      dsimp only [πDisc, πProj, discreteObjectsInclusion]
      rw [h1, h1, truncatedObjectsMap_ι]
    have : (discreteObjectsInclusion X).Full := ffX.full
    have : (discreteObjectsInclusion X).Faithful := ffX.faithful
    have : (discreteObjectsInclusion (sliceAt X t)).Full := ffT.full
    have : (discreteObjectsInclusion (sliceAt X t)).Faithful := ffT.faithful
    have : πDisc.Full := by
      refine ⟨fun {a b} f ↦ ?_⟩
      let f' : (discreteObjectsInclusion (sliceAt X t)).obj a ⟶
          (discreteObjectsInclusion (sliceAt X t)).obj b :=
        (Functor.FullyFaithful.ofFullyFaithful πProj).preimage
          (eqToHom (Functor.congr_obj hcomp.symm a) ≫ (discreteObjectsInclusion X).map f ≫
            eqToHom (Functor.congr_obj hcomp b))
      refine ⟨ffT.preimage f', (discreteObjectsInclusion X).map_injective ?_⟩
      have h1 := Functor.congr_hom hcomp (ffT.preimage f')
      have h2 : (discreteObjectsInclusion (sliceAt X t)).map (ffT.preimage f') = f' :=
        ffT.map_preimage f'
      have h3 : πProj.map f' =
          eqToHom (Functor.congr_obj hcomp.symm a) ≫ (discreteObjectsInclusion X).map f ≫
            eqToHom (Functor.congr_obj hcomp b) :=
        (Functor.FullyFaithful.ofFullyFaithful πProj).map_preimage _
      dsimp only [Functor.comp_map] at h1
      rw [h2, h3] at h1
      exact h1.trans (by
        rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    have : πDisc.Faithful := by
      refine ⟨fun {a b} f₁ f₂ hf ↦ ffT.map_injective ?_⟩
      apply πProj.map_injective
      have h1 := Functor.congr_hom hcomp f₁
      have h2 := Functor.congr_hom hcomp f₂
      dsimp only [Functor.comp_map] at h1 h2
      rw [hf] at h1
      exact eqToHom_conj_cancel (Functor.congr_obj hcomp a) (Functor.congr_obj hcomp.symm b)
        (h1.symm.trans h2)
    have : πDisc.EssSurj := by
      refine ⟨fun y ↦ ?_⟩
      let yv : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv y
      obtain ⟨v0, ⟨hv0⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ πProj inferInstance
        (HomotopyCategory.mk (X := X) yv.val)
      let v : (sliceAt X t) _⦋0⦌ := HomotopyCategory.objEquiv v0
      have hv0Eq : HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) =
          πProj.obj v0 :=
        congrArg πProj.obj (HomotopyCategory.objEquiv.symm_apply_apply v0)
      have hv_trunc : IsTruncatedObject 0 v := by
        have htr : IsTruncatedObject 0
            ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) :=
          (isTruncatedObject_iff_of_iso (eqToIso hv0Eq ≪≫ hv0).symm 0).1
            ((mem_fullSubcategory_obj_zero _ _).1 yv.property)
        exact (isTruncatedObject_iff_of_categoricalEquivalence htriv_cat v).1 htr
      let vt : (truncatedObjects 0 (sliceAt X t) : SSet.{u + 1}) _⦋0⦌ :=
        ⟨v, (mem_fullSubcategory_obj_zero _ _).2 hv_trunc⟩
      have hvtEq : (discreteObjectsInclusion X).obj (πDisc.obj (HomotopyCategory.mk vt)) =
          HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) :=
        Functor.congr_obj hcomp (HomotopyCategory.mk vt)
      have hiso : (discreteObjectsInclusion X).obj (πDisc.obj (HomotopyCategory.mk vt)) ≅
          (discreteObjectsInclusion X).obj y :=
        eqToIso hvtEq ≪≫ eqToIso hv0Eq ≪≫ hv0 ≪≫
        eqToIso (show HomotopyCategory.mk yv.val = (discreteObjectsInclusion X).obj y by
          rw [← HomotopyCategory.objEquiv.symm_apply_apply y]
          rfl)
      exact ⟨HomotopyCategory.mk vt, ⟨ffX.preimageIso hiso⟩⟩
    exact {}
  let : PreservesFiniteProducts πDisc.inv := inferInstance
  let : πDisc.inv.Monoidal := Functor.Monoidal.ofChosenFiniteProducts πDisc.inv
  let : πDisc.inv.Braided := Functor.Braided.ofChosenFiniteProducts πDisc.inv
  exact πDisc.inv.mapCommGrp.obj A

/-- Transport an abelian group object `A : CommGrp (discreteObjectsCategory X)` across the
equivalence `X_{/t} ≃ X` (for a final object `t`) to an object of `Band(X)` over `t`. -/
@[expose] def finalBandObject (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    RelativeBand hX :=
  ⟨t, finalBandObjectGroup hX ht A⟩

@[simp]
theorem finalBandObject_base (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (finalBandObject hX ht A).base = t :=
  rfl

/-- **The fixed-band category `Band_A(X)` (HTT Notation 7.2.2.22, printed pp. 731–732).**
Defined canonically as the overcategory `Over (finalBandObject hX ht A)` of `Band(X)`:
objects are triples `(U, A_U, φ_U)` where `U ∈ X`, `A_U ∈ CommGrp(Disc(X_{/U}))`, and
`φ_U : (U, A_U) ⟶ (1_X, A)` is a group pullback morphism inducing `A_U ≅ U × A`. -/
abbrev FixedBand (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    Type (u + 1) :=
  Over (finalBandObject hX ht A)

/-- The forgetful functor `φ : Band_A(X) ⥤ Band(X)` (HTT Notation 7.2.2.22 & Theorem 7.2.2.26(1)). -/
def fixedBandForget (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    FixedBand hX ht A ⥤ RelativeBand hX :=
  Over.forget (finalBandObject hX ht A)

/-- **HTT Theorem 7.2.2.26(1) groupoid-fibration step:**
The forgetful functor `φ : Band_A(X) ⥤ Band(X)` is fibered in groupoids. -/
theorem fiberedInGroupoids_fixedBandForget (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    FiberedInGroupoids (fixedBandForget hX ht A) :=
  fiberedInGroupoids_over_forget (finalBandObject hX ht A)

/-- The composite forgetful functor `Band_A(X) ⥤ Band(X) ⥤ hX`. -/
def fixedBandToBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    FixedBand hX ht A ⥤ X.HomotopyCategory :=
  fixedBandForget hX ht A ⋙ relativeBandToBase hX

set_option maxHeartbeats 400000 in
private theorem injective_pair_of_isRightFibration_finalTarget {E : SSet.{u}} [E.Quasicategory]
    {B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsRightFibration p)
    {c : E _⦋0⦌} (hc : IsFinal B (p.app (op ⦋0⦌) c))
    (a b : E _⦋0⦌) (φb : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    Function.Injective fun α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      ((SSet.mapHomotopyCategory p).map α, α ≫ φb) := by
  obtain ⟨eb, heb⟩ : ∃ e : Edge b c, homMk e = φb := exists_edge_of_homotopyCategory_hom φb
  subst heb
  intro α₁ α₂ hEq
  have hBase : (SSet.mapHomotopyCategory p).map α₁ = (SSet.mapHomotopyCategory p).map α₂ :=
    congrArg Prod.fst hEq
  have hComp : α₁ ≫ homMk eb = α₂ ≫ homMk eb := congrArg Prod.snd hEq
  obtain ⟨e₁, he₁⟩ : ∃ e : Edge a b, homMk e = α₁ := exists_edge_of_homotopyCategory_hom α₁
  obtain ⟨e₂, he₂⟩ : ∃ e : Edge a b, homMk e = α₂ := exists_edge_of_homotopyCategory_hom α₂
  subst he₁ he₂
  obtain ⟨ea, hea⟩ : ∃ e : Edge a c, homMk e = homMk e₁ ≫ homMk eb :=
    exists_edge_of_homotopyCategory_hom (homMk e₁ ≫ homMk eb)
  obtain ⟨s₁⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hea.symm
  obtain ⟨s₂⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (hComp.symm.trans hea.symm)
  have hBase' : homMk (e₁.map p) ≫ homMk (Edge.id (p.app (op ⦋0⦌) b)) = homMk (e₂.map p) := by
    rw [HomotopyCategory.homMk_id, Category.comp_id]
    exact hBase
  obtain ⟨τ⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hBase'
  let fB : Fin 4 → ((Δ[2] : SSet.{u}) ⟶ B) := fun j ↦
    match j.val with
    | 0 => stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (eb.map p).edge
    | 1 => SSet.yonedaEquiv.symm s₂.simplex ≫ p
    | 2 => SSet.yonedaEquiv.symm s₁.simplex ≫ p
    | _ => SSet.yonedaEquiv.symm τ.simplex
  have hδ₀σ₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] :=
    CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  have hδ₁σ₀ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] :=
    CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have hδ₂σ₀ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
    CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  have hface_id : stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm (eb.map p).edge =
      SSet.yonedaEquiv.symm (Edge.id (p.app (op ⦋0⦌) b)).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, (eb.map p).src_eq,
      stdSimplex.σ_comp_yonedaEquiv_symm, Edge.id_edge]
  have hcompatB : ∀ (i j : Fin 4), True → True → ∀ (hij : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ fB i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ fB j := by
    intro i j _ _ hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    rw [Fin.lt_def] at hij
    dsimp only at hij
    interval_cases i <;> interval_cases j
    · change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫
          SSet.yonedaEquiv.symm (eb.map p).edge =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s₂.simplex ≫ p
      rw [← Category.assoc, hδ₀σ₀, Category.id_comp, ← Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, s₂.d₀, SSet.yonedaEquiv_symm_comp, Edge.map_edge]
    · change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫
          SSet.yonedaEquiv.symm (eb.map p).edge =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s₁.simplex ≫ p
      rw [← Category.assoc, hδ₁σ₀, Category.id_comp, ← Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, s₁.d₀, SSet.yonedaEquiv_symm_comp, Edge.map_edge]
    · change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫
          SSet.yonedaEquiv.symm (eb.map p).edge =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex
      rw [← Category.assoc, hδ₂σ₀, Category.assoc, hface_id,
        stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm s₂.simplex ≫ p =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm s₁.simplex ≫ p
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s₂.d₁,
        ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s₁.d₁]
    · change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm s₂.simplex ≫ p =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s₂.d₂,
        SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁, Edge.map_edge]
    · change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm s₁.simplex ≫ p =
        stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s₁.d₂,
        SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂, Edge.map_edge]
  have hcovBdry : ∀ {n : ℕ} (x : (∂Δ[3] : SSet.{u}) _⦋n⦌),
      ∃ i : Fin 4, True ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x ↦ by
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
    exact ⟨i, trivial, hi⟩
  let gB : (∂Δ[3] : SSet.{u}) ⟶ B :=
    GerbeCohomologyClassification.subcomplexDescFaces (boundary 3) (fun _ ↦ True) hcovBdry fB
      hcompatB
  have hgB_face (i : Fin 4) : boundary.ι i ≫ gB = fB i :=
    GerbeCohomologyClassification.subcomplexDescFaces_comp _ _ hcovBdry fB hcompatB i trivial
      (boundary.ι i) (boundary.ι_ι i)
  have hgB_last : gB.app (op ⦋0⦌) (boundaryLastVertex 2) = p.app (op ⦋0⦌) c := by
    have hv : boundaryLastVertex (2 : ℕ) =
        (boundary.ι (0 : Fin 4)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) := by
      apply Subtype.ext
      apply stdSimplex.ext
      intro k
      fin_cases k
      rfl
    rw [hv]
    have hfac := ConcreteCategory.congr_hom (congr_app (hgB_face 0) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 2)
    change gB.app (op ⦋0⦌) ((boundary.ι (0 : Fin 4)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2)) =
      (fB 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) at hfac
    rw [hfac]
    change (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (eb.map p).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 2) = p.app (op ⦋0⦌) c
    have h2 : (stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) =
        stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.ext; intro k; fin_cases k; rfl
    dsimp only [NatTrans.comp_app, types_comp_apply]
    rw [h2]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (eb.map p).edge =
        SSet.const (p.app (op ⦋0⦌) c) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, (eb.map p).tgt_eq, SSet.yonedaEquiv_symm_zero]
    have := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    change (SSet.yonedaEquiv.symm (eb.map p).edge).app (op ⦋0⦌)
        ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      (SSet.const (p.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ B).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) at this
    have hδ0 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [hδ0, const_app_zero] at this
    exact this
  obtain ⟨W, hW⟩ := hc 2 gB hgB_last
  let fE (j : Fin 4) (_ : j ≠ 3) : (Δ[2] : SSet.{u}) ⟶ E :=
    match j.val with
    | 0 => stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge
    | 1 => SSet.yonedaEquiv.symm s₂.simplex
    | _ => SSet.yonedaEquiv.symm s₁.simplex
  have hcompatE : horn.IsCompatible (i := (3 : Fin 4)) fE := by
    intro j k hj hk hjk
    rcases j with ⟨j, hjl⟩
    rcases k with ⟨k, hkl⟩
    have hj3 : j ≠ 3 := fun h ↦ hj (Fin.ext h)
    have hk3 : k ≠ 3 := fun h ↦ hk (Fin.ext h)
    have hjl' : j < 3 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hjl) hj3
    have hkl' : k < 3 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hkl) hk3
    have hjk' : j < k := hjk
    interval_cases j <;> interval_cases k
    · change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s₂.simplex
      rw [← Category.assoc, hδ₀σ₀, Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm, s₂.d₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s₁.simplex
      rw [← Category.assoc, hδ₁σ₀, Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm, s₁.d₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm s₂.simplex =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm s₁.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s₂.d₁, stdSimplex.δ_comp_yonedaEquiv_symm, s₁.d₁]
  have hsq : hcompatE.desc ≫ p = (horn 3 (3 : Fin 4)).ι ≫ W := by
    apply horn.hom_ext'
    intro j hj
    have hfp : fE j hj ≫ p = fB j := by
      match j with
      | ⟨0, _⟩ =>
        change (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge) ≫ p =
          stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (eb.map p).edge
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp, Edge.map_edge]
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => exact (hj rfl).elim
    calc horn.ι (3 : Fin 4) j hj ≫ hcompatE.desc ≫ p
        = (horn.ι (3 : Fin 4) j hj ≫ hcompatE.desc) ≫ p := (Category.assoc _ _ _).symm
      _ = fE j hj ≫ p := by rw [hcompatE.ι_desc j hj]
      _ = fB j := hfp
      _ = boundary.ι j ≫ gB := (hgB_face j).symm
      _ = boundary.ι j ≫ (boundary 3).ι ≫ W := by rw [hW]
      _ = stdSimplex.δ j ≫ W := by rw [← Category.assoc, boundary.ι_ι]
      _ = horn.ι (3 : Fin 4) j hj ≫ (horn 3 (3 : Fin 4)).ι ≫ W := by
        rw [← Category.assoc, horn.ι_ι (3 : Fin 4) j hj]
  have hlift : HasLiftingProperty (horn 3 (3 : Fin 4)).ι p := hp 2 3 (by decide)
  obtain ⟨L⟩ := (hlift.sq_hasLift ⟨hsq⟩).exists_lift
  let topFace : (Δ[2] : SSet.{u}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ L.l
  have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ topFace = SSet.yonedaEquiv.symm e₁.edge := by
    have hδ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      have := SimplexCategory.δ_comp_δ (n := 1) (i := (2 : Fin 3)) (j := 2) le_rfl
      exact (stdSimplex.map_comp _ _).symm.trans
        ((congrArg stdSimplex.map this).trans (stdSimplex.map_comp _ _))
    dsimp only [topFace]
    rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (3 : Fin 4) 2 (by decide),
      Category.assoc, L.fac_left, hcompatE.ι_desc 2 (by decide)]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm s₁.d₂)
  have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ topFace = SSet.yonedaEquiv.symm e₂.edge := by
    have hδ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
      have := SimplexCategory.δ_comp_δ (n := 1) (i := (1 : Fin 3)) (j := 2) (by decide)
      exact (stdSimplex.map_comp _ _).symm.trans
        ((congrArg stdSimplex.map this).trans (stdSimplex.map_comp _ _))
    dsimp only [topFace]
    rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (3 : Fin 4) 1 (by decide),
      Category.assoc, L.fac_left, hcompatE.ι_desc 1 (by decide)]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm s₂.d₂)
  have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ topFace = SSet.yonedaEquiv.symm (Edge.id b).edge := by
    have hδ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
      have := SimplexCategory.δ_comp_δ (n := 1) (i := (0 : Fin 3)) (j := 2) (by decide)
      exact (stdSimplex.map_comp _ _).symm.trans
        ((congrArg stdSimplex.map this).trans (stdSimplex.map_comp _ _))
    dsimp only [topFace]
    rw [← Category.assoc, hδ, Category.assoc, ← horn.ι_ι (3 : Fin 4) 0 (by decide),
      Category.assoc, L.fac_left, hcompatE.ι_desc 0 (by decide)]
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge = _
    rw [← Category.assoc, hδ₂σ₀, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, eb.src_eq,
      stdSimplex.σ_comp_yonedaEquiv_symm, Edge.id_edge]
  have hcompE : homMk e₁ ≫ homMk (Edge.id b) = homMk e₂ :=
    HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv topFace)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd₂, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd₀, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd₁, Equiv.apply_symm_apply]))
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hcompE

private theorem surjective_pair_of_isRightFibration_finalTarget {E : SSet.{u}} [E.Quasicategory]
    {B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsRightFibration p)
    {c : E _⦋0⦌} (hc : IsFinal B (p.app (op ⦋0⦌) c))
    (a b : E _⦋0⦌) (φb : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    Function.Surjective fun α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      ((SSet.mapHomotopyCategory p).map α, α ≫ φb) := by
  obtain ⟨eb, heb⟩ : ∃ e : Edge b c, homMk e = φb := exists_edge_of_homotopyCategory_hom φb
  subst heb
  rintro ⟨uBase, φa⟩
  obtain ⟨e, he⟩ : ∃ e : Edge (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) b), homMk e = uBase :=
    exists_edge_of_homotopyCategory_hom uBase
  obtain ⟨ea, hea⟩ : ∃ e : Edge a c, homMk e = φa :=
    exists_edge_of_homotopyCategory_hom φa
  subst he hea
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hc)).isTerminal_homotopyCategory
  have hcompB : homMk e ≫ homMk (eb.map p) = homMk (ea.map p) := hterm.hom_ext _ _
  obtain ⟨σ⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcompB
  let fE (j : Fin 3) (_ : j ≠ 2) : (Δ[1] : SSet.{u}) ⟶ E :=
    match j.val with
    | 0 => SSet.yonedaEquiv.symm eb.edge
    | _ => SSet.yonedaEquiv.symm ea.edge
  have hcompatE : horn.IsCompatible (i := (2 : Fin 3)) fE := by
    intro j k hj hk hjk
    rcases j with ⟨j, hjl⟩
    rcases k with ⟨k, hkl⟩
    have hj2 : j ≠ 2 := fun h ↦ hj (Fin.ext h)
    have hk2 : k ≠ 2 := fun h ↦ hk (Fin.ext h)
    have hjl' : j < 2 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hjl) hj2
    have hkl' : k < 2 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hkl) hk2
    have hjk' : j < k := hjk
    interval_cases j <;> interval_cases k
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eb.edge =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ea.edge
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, eb.tgt_eq,
      stdSimplex.δ_comp_yonedaEquiv_symm, ea.tgt_eq]
  have hsq : hcompatE.desc ≫ p = (horn 2 (2 : Fin 3)).ι ≫ SSet.yonedaEquiv.symm σ.simplex := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompatE.ι_desc j hj, ← Category.assoc, horn.ι_ι]
    match j with
    | ⟨0, _⟩ =>
      change SSet.yonedaEquiv.symm eb.edge ≫ p = stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ.simplex
      rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀, Edge.map_edge]
    | ⟨1, _⟩ =>
      change SSet.yonedaEquiv.symm ea.edge ≫ p = stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ.simplex
      rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁, Edge.map_edge]
    | ⟨2, _⟩ => exact (hj rfl).elim
  have hlift : HasLiftingProperty (horn 2 (2 : Fin 3)).ι p := hp 1 2 (by decide)
  obtain ⟨L⟩ := (hlift.sq_hasLift ⟨hsq⟩).exists_lift
  have hL0 : stdSimplex.δ (0 : Fin 3) ≫ L.l = SSet.yonedaEquiv.symm eb.edge := by
    rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, L.fac_left,
      hcompatE.ι_desc 0 (by decide)]
    rfl
  have hL1 : stdSimplex.δ (1 : Fin 3) ≫ L.l = SSet.yonedaEquiv.symm ea.edge := by
    rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, L.fac_left,
      hcompatE.ι_desc 1 (by decide)]
    rfl
  let αe : Edge a b := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ L.l))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, hL1, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
        ea.src_eq])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, hL0, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
        eb.src_eq])
  refine ⟨homMk αe, Prod.ext ?_ ?_⟩
  · change homMk (αe.map p) = homMk e
    congr 1
    apply Edge.ext
    change p.app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ L.l)) = e.edge
    rw [← SSet.yonedaEquiv_comp, Category.assoc, L.fac_right,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, σ.d₂]
  · exact HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv L.l)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hL0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hL1, Equiv.apply_symm_apply]))

/-- In a right fibration `p : E ⟶ B`, if `c : E _⦋0⦌` lies over a final object `p(c)` of `B`,
then for any `a b : E _⦋0⦌` and any morphism `φb : b ⟶ c` in `hE`, the map
`α ↦ (p(α), α ≫ φb)` is a bijection `(a ⟶ b) ≃ (p(a) ⟶ p(b)) × (a ⟶ c)`. -/
theorem bijective_pair_of_isRightFibration_finalTarget {E : SSet.{u}} [E.Quasicategory]
    {B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsRightFibration p)
    {c : E _⦋0⦌} (hc : IsFinal B (p.app (op ⦋0⦌) c))
    (a b : E _⦋0⦌) (φb : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    Function.Bijective fun α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      ((SSet.mapHomotopyCategory p).map α, α ≫ φb) :=
  ⟨injective_pair_of_isRightFibration_finalTarget p hp hc a b φb,
    surjective_pair_of_isRightFibration_finalTarget p hp hc a b φb⟩

set_option backward.isDefEq.respectTransparency false in
private theorem full_fixedBandToBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (fixedBandToBase hX ht A).Full := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  let c := finalBandObject hX ht A
  have hcFinal : IsFinal X ((discreteArrowCartTarget X).app (op ⦋0⦌) c.arrowVertex) := by
    rw [c.discreteArrowCartTarget_arrowVertex, finalBandObject_base]
    exact ht
  refine ⟨fun {x y} uBase ↦ ?_⟩
  let uBase' : (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).obj
        (HomotopyCategory.mk x.left.arrowVertex) ⟶
      (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).obj
        (HomotopyCategory.mk y.left.arrowVertex) :=
    eqToHom x.left.mapTarget_obj_arrowVertex ≫
      uBase ≫
      eqToHom y.left.mapTarget_obj_arrowVertex.symm
  have hbij := bijective_pair_of_isRightFibration_finalTarget (discreteArrowCartTarget X)
    (isRightFibration_discreteArrowCartTarget hX) hcFinal x.left.arrowVertex y.left.arrowVertex
    y.hom.hom
  obtain ⟨α, hα⟩ := hbij.2 (uBase', x.hom.hom)
  have hα_base : (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map α = uBase' :=
    congrArg Prod.fst hα
  have hα_comp : α ≫ y.hom.hom = x.hom.hom := congrArg Prod.snd hα
  have hgrp : IsGroupPullbackHom hX x.left y.left α := by
    let : (sliceAt X x.left.base).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X y.left.base).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨s₁, hs₁⟩ : ∃ s : Edge x.left.arrowVertex y.left.arrowVertex, homMk s = α :=
      exists_edge_of_homotopyCategory_hom α
    obtain ⟨s₂, hs₂⟩ : ∃ s : Edge y.left.arrowVertex c.arrowVertex, homMk s = y.hom.hom :=
      exists_edge_of_homotopyCategory_hom y.hom.hom
    obtain ⟨s₁₂, hs₁₂⟩ : ∃ s : Edge x.left.arrowVertex c.arrowVertex, homMk s = x.hom.hom :=
      exists_edge_of_homotopyCategory_hom x.hom.hom
    have htri : homMk s₁ ≫ homMk s₂ = homMk s₁₂ := by rw [hs₁, hs₂, hs₁₂, hα_comp]
    obtain ⟨σ⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq htri
    obtain ⟨P₁⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₁.map (discreteArrowCartTarget X)).ofEq
        x.left.discreteArrowCartTarget_arrowVertex y.left.discreteArrowCartTarget_arrowVertex)
    obtain ⟨P₂⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₂.map (discreteArrowCartTarget X)).ofEq
        y.left.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex)
    obtain ⟨P₁₂⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₁₂.map (discreteArrowCartTarget X)).ofEq
        x.left.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex)
    refine ⟨s₁, hs₁, P₁, ?_⟩
    let := sliceHomotopyCart hX x.left.base
    let := sliceHomotopyCart hX y.left.base
    let := sliceHomotopyCart hX c.base
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₁
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₂.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₂
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁₂.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₁₂
    let : (SSet.mapHomotopyCategory P₁.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : (SSet.mapHomotopyCategory P₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : (SSet.mapHomotopyCategory P₁₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let := x.left.sliceGrpObj
    let := y.left.sliceGrpObj
    let := c.sliceGrpObj
    let mC2 : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
    let mY1 : MonObj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) y.left.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₁.functor).monObjObj (HomotopyCategory.mk y.left.sliceVertex)
    let mC12 : MonObj (HomotopyCategory.mk
        (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex))) :=
      (SSet.mapHomotopyCategory P₁.functor).monObjObj
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
    let mC12' : MonObj (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₁₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
    have hmon₂ : @IsMonHom _ _ _ (HomotopyCategory.mk y.left.sliceVertex)
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) _ mC2
        (sliceMapOfEdge s₂ P₂) :=
      isMonHom_sliceMapOfEdge_of_isGroupPullbackHom y.hom.isGroupHom s₂ hs₂ P₂
    have hmon₁₂ : @IsMonHom _ _ _ (HomotopyCategory.mk x.left.sliceVertex)
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex)) _ mC12'
        (sliceMapOfEdge s₁₂ P₁₂) :=
      isMonHom_sliceMapOfEdge_of_isGroupPullbackHom x.hom.isGroupHom s₁₂ hs₁₂ P₁₂
    have hEqComp := sliceMapOfEdge_comp σ P₁ P₂ P₁₂
    have : IsIso (sliceMapOfEdge s₂ P₂) := isIso_sliceMapOfEdge s₂ P₂
    let e₁ : Edge x.left.base y.left.base := (s₁.map (discreteArrowCartTarget X)).ofEq
      x.left.discreteArrowCartTarget_arrowVertex y.left.discreteArrowCartTarget_arrowVertex
    let e₂ : Edge y.left.base c.base := (s₂.map (discreteArrowCartTarget X)).ofEq
      y.left.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let e₁₂ : Edge x.left.base c.base := (s₁₂.map (discreteArrowCartTarget X)).ofEq
      x.left.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let αBase : Edge.CompStruct e₁ e₂ e₁₂ :=
      Edge.CompStruct.mk ((discreteArrowCartTarget X).app (op ⦋2⦌) σ.simplex)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 2, σ.d₂]; rfl)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 0, σ.d₀]; rfl)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 1, σ.d₁]; rfl)
    let rightIso : HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) y.left.sliceVertex) ≅
        HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex) :=
      (SSet.mapHomotopyCategory P₁.functor).mapIso (asIso (sliceMapOfEdge s₂ P₂)) ≪≫
        SlicePullback.compIso αBase P₁ P₂ P₁₂ c.sliceVertex
    have hmon2' : @IsMonHom _ _ _ (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) y.left.sliceVertex))
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
        mY1 mC12 (homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂)) :=
      @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P₁.functor) _
        (HomotopyCategory.mk y.left.sliceVertex)
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
        _ mC2 (sliceMapOfEdge s₂ P₂) hmon₂
    have hmon3 : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        mC12 mC12' (SlicePullback.compIso αBase P₁ P₂ P₁₂ c.sliceVertex).hom :=
      isMonHom_compIso_hom hX αBase P₁ P₂ P₁₂ c.sliceVertex
    have hRightMon : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) y.left.sliceVertex))
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        mY1 mC12' rightIso.hom :=
      @isMonHom_comp' _ _ _ _ _ _ mY1 mC12 mC12' _ _ hmon2' hmon3
    have hRightInv : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) y.left.sliceVertex))
        mC12' mY1 rightIso.inv :=
      @isMonHom_inv_of_iso _ _ _ _ _ _ _ rightIso hRightMon
    have hfact : sliceMapOfEdge s₁ P₁ = sliceMapOfEdge s₁₂ P₁₂ ≫ rightIso.inv := by
      rw [← hEqComp, Category.assoc]
      change sliceMapOfEdge s₁ P₁ = sliceMapOfEdge s₁ P₁ ≫ (rightIso.hom ≫ rightIso.inv)
      rw [Iso.hom_inv_id, Category.comp_id]
    rw [hfact]
    exact @isMonHom_comp' _ _ _ _ _ _ _ mC12' mY1 _ _ hmon₁₂ hRightInv
  refine ⟨CategoryTheory.Over.homMk ⟨α, hgrp⟩ (RelativeBand.Hom.ext hα_comp), ?_⟩
  change eqToHom x.left.mapTarget_obj_arrowVertex.symm ≫
      (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map α ≫
      eqToHom y.left.mapTarget_obj_arrowVertex = uBase
  rw [hα_base]
  dsimp only [uBase']
  rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
    Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem faithful_fixedBandToBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (fixedBandToBase hX ht A).Faithful := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  let c := finalBandObject hX ht A
  have hcFinal : IsFinal X ((discreteArrowCartTarget X).app (op ⦋0⦌) c.arrowVertex) := by
    rw [c.discreteArrowCartTarget_arrowVertex, finalBandObject_base]
    exact ht
  refine ⟨fun {x y} f₁ f₂ hEq ↦ ?_⟩
  have hbij := bijective_pair_of_isRightFibration_finalTarget (discreteArrowCartTarget X)
    (isRightFibration_discreteArrowCartTarget hX) hcFinal x.left.arrowVertex y.left.arrowVertex
    y.hom.hom
  have hbase : (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map f₁.left.hom =
      (SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map f₂.left.hom :=
    eqToHom_conj_cancel
      x.left.mapTarget_obj_arrowVertex.symm
      y.left.mapTarget_obj_arrowVertex hEq
  have hcomp : f₁.left.hom ≫ y.hom.hom = f₂.left.hom ≫ y.hom.hom := by
    have h1 : (f₁.left ≫ y.hom).hom = x.hom.hom := congrArg RelativeBand.Hom.hom (Over.w f₁)
    have h2 : (f₂.left ≫ y.hom).hom = x.hom.hom := congrArg RelativeBand.Hom.hom (Over.w f₂)
    exact h1.trans h2.symm
  exact Over.OverMorphism.ext (RelativeBand.Hom.ext (hbij.1 (Prod.ext hbase hcomp)))

private def isLimit_of_functor_comp_eq {C D E J : Type*} [Category* C] [Category* D]
    [Category* E] [Category* J] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (h : F ⋙ G = H)
    {K : J ⥤ C} {cone : Cone K} (hLim : IsLimit (H.mapCone cone)) :
    IsLimit (G.mapCone (F.mapCone cone)) := by
  subst h
  exact hLim

private theorem eq_rec_symm_self {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem eqToHom_comp_eqToHom_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b : D} {x y : C} (h1 : a = b) (h2 : b = F.obj x) (h3 : x = y) :
    eqToHom h1 ≫ eqToHom h2 ≫ F.map (eqToHom h3) =
      eqToHom (h1.trans (h2.trans (congrArg F.obj h3))) := by
  subst h1 h3
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Slice pullback along any edge `e : U ⟶ V` preserves finite products on discrete objects. -/
private theorem preservesFiniteProducts_discSlicePullback (hX : IsInfinityTopos.{u, u + 1} X)
    {U V : X _⦋0⦌} {e : Edge U V}
    (P : SlicePullback (SSet.const U) (SSet.const V) (SSet.yonedaEquiv.symm e.edge)) :
    letI : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (sliceAt X V).Quasicategory := quasicategory_simplicialOvercategory _
    PreservesFiniteProducts (SSet.mapHomotopyCategory
      (truncatedObjectsMap P.functor 0 fun _ hv ↦ isTruncatedObject_functor P hv)) := by
  let : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X V).Quasicategory := quasicategory_simplicialOvercategory _
  let Pdisc : discreteObjectsCategory (sliceAt X V) ⥤ discreteObjectsCategory (sliceAt X U) :=
    SSet.mapHomotopyCategory (truncatedObjectsMap P.functor 0 fun _ hv ↦
      isTruncatedObject_functor P hv)
  have hcomp_eq : Pdisc ⋙ discreteObjectsInclusion (sliceAt X U) =
      discreteObjectsInclusion (sliceAt X V) ⋙ SSet.mapHomotopyCategory P.functor := by
    have h1 : ∀ {A B D : SSet.{u + 1}} (p : A ⟶ B) (q : B ⟶ D),
        SSet.mapHomotopyCategory p ⋙ SSet.mapHomotopyCategory q =
          SSet.mapHomotopyCategory (p ≫ q) := fun p q ↦
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p q).symm
    dsimp only [Pdisc, discreteObjectsInclusion]
    rw [h1, h1, truncatedObjectsMap_ι]
  have : PreservesFiniteProducts (discreteObjectsInclusion (sliceAt X V)) :=
    preservesFiniteProducts_discreteObjectsInclusion
      (isInfinityTopos_simplicialOvercategory hX V).connectivityAmbient.admitsFiniteColimits_op
  have : PreservesFiniteProducts (discreteObjectsInclusion (sliceAt X U)) :=
    preservesFiniteProducts_discreteObjectsInclusion
      (isInfinityTopos_simplicialOvercategory hX U).connectivityAmbient.admitsFiniteColimits_op
  have : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX P
  refine ⟨fun n ↦ ⟨fun {K} ↦ ⟨fun {cone} hcone ↦ ?_⟩⟩⟩
  let ff := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 (sliceAt X U))).ordinary.some
  have hLim : IsLimit
      ((discreteObjectsInclusion (sliceAt X V) ⋙ SSet.mapHomotopyCategory P.functor).mapCone
        cone) :=
    isLimitOfPreserves (SSet.mapHomotopyCategory P.functor)
      (isLimitOfPreserves (discreteObjectsInclusion (sliceAt X V)) hcone)
  have hI : IsLimit ((discreteObjectsInclusion (sliceAt X U)).mapCone (Pdisc.mapCone cone)) :=
    isLimit_of_functor_comp_eq hcomp_eq hLim
  exact ⟨IsLimit.mk
    (fun s ↦ ff.preimage (hI.lift ((discreteObjectsInclusion (sliceAt X U)).mapCone s)))
    (fun s j ↦ ff.map_injective (by
      rw [CategoryTheory.Functor.map_comp, ff.map_preimage]
      exact hI.fac ((discreteObjectsInclusion (sliceAt X U)).mapCone s) j))
    (fun s m hm ↦ ff.map_injective (by
      rw [ff.map_preimage]
      exact hI.uniq ((discreteObjectsInclusion (sliceAt X U)).mapCone s) _ fun j ↦ by
        change (discreteObjectsInclusion (sliceAt X U)).map m ≫
            (discreteObjectsInclusion (sliceAt X U)).map ((Pdisc.mapCone cone).π.app j) =
          (discreteObjectsInclusion (sliceAt X U)).map (s.π.app j)
        rw [← CategoryTheory.Functor.map_comp, hm j]))⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem essSurj_fixedBandToBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (fixedBandToBase hX ht A).EssSurj := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  let c : RelativeBand hX := ⟨t, finalBandObjectGroup hX ht A⟩
  refine ⟨fun Uobj ↦ ?_⟩
  let U : X _⦋0⦌ := HomotopyCategory.objEquiv Uobj
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  obtain ⟨bang, _⟩ : ∃ b : Edge U t, homMk b = hterm.from (HomotopyCategory.mk U) :=
    exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk U))
  obtain ⟨Pbang⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration bang
  let : (sliceAt X U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  let := discSliceCart hX U
  let := discSliceBraided hX U
  let := discSliceCart hX t
  let := discSliceBraided hX t
  let Pdisc : discreteObjectsCategory (sliceAt X t) ⥤ discreteObjectsCategory (sliceAt X U) :=
    SSet.mapHomotopyCategory (truncatedObjectsMap Pbang.functor 0 fun v hv ↦
      isTruncatedObject_functor Pbang hv)
  have hcomp_eq : Pdisc ⋙ discreteObjectsInclusion (sliceAt X U) =
      discreteObjectsInclusion (sliceAt X t) ⋙ SSet.mapHomotopyCategory Pbang.functor := by
    have h1 : ∀ {A B D : SSet.{u + 1}} (p : A ⟶ B) (q : B ⟶ D),
        SSet.mapHomotopyCategory p ⋙ SSet.mapHomotopyCategory q =
          SSet.mapHomotopyCategory (p ≫ q) := fun p q ↦
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p q).symm
    dsimp only [Pdisc, discreteObjectsInclusion]
    rw [h1, h1, truncatedObjectsMap_ι]
  let : PreservesFiniteProducts Pdisc := preservesFiniteProducts_discSlicePullback hX Pbang
  let : Pdisc.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Pdisc
  let : Pdisc.Braided := Functor.Braided.ofChosenFiniteProducts Pdisc
  let aU : RelativeBand hX := ⟨U, Pdisc.mapCommGrp.obj c.group⟩
  have haU_slice : Pbang.functor.app (op ⦋0⦌) c.sliceVertex = aU.sliceVertex := by
    change Pbang.functor.app (op ⦋0⦌) c.sliceVertex =
      ((truncatedObjectsMap Pbang.functor 0 fun v hv ↦
        isTruncatedObject_functor Pbang hv).app (op ⦋0⦌) c.discVertex).val
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (truncatedObjectsMap_ι Pbang.functor 0 _) (op ⦋0⦌)) c.discVertex).symm
  let eArr : Edge ((discreteArrowCartIncl X).app (op ⦋0⦌) aU.arrowVertex)
      ((discreteArrowCartIncl X).app (op ⦋0⦌) c.arrowVertex) :=
    ((Pbang.overEdge c.sliceVertex).map (ArrowsOver.toArrow bang)).ofEq
      ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toArrow bang) (op ⦋0⦌))
        (Pbang.functor.app (op ⦋0⦌) c.sliceVertex)).trans
        (congrArg ((overcategoryArrow (SSet.const U)).app (op ⦋0⦌)) haU_slice))
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow bang) (op ⦋0⦌)) c.sliceVertex)
  have heCart : IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm eArr.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((Pbang.overEdge c.sliceVertex).map (ArrowsOver.toArrow bang)).edge)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Pbang.yonedaEquiv_symm_overEdge,
      Category.assoc, SlicePullback.overMap, pullback.lift_fst]
    exact Pbang.isCartesianEdge_square c.sliceVertex
  have hMemFull : eArr.edge ∈ (truncatedArrowFullSubcategory X 2).obj (op ⦋1⦌) := by
    change eArr.edge ∈ (fullSubcategory _ _).obj (op ⦋1⦌)
    rw [mem_fullSubcategory_obj]
    intro v
    have hv : v = SimplexCategory.δ (0 : Fin 2) ∨ v = SimplexCategory.δ (1 : Fin 2) := by
      by_cases h0 : v.toOrderHom 0 = 0
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h0)
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_one_of_ne_zero _ h0))
    rcases hv with rfl | rfl
    · have htgt : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (0 : Fin 2)).op eArr.edge =
          (discreteArrowCartIncl X).app (op ⦋0⦌) c.arrowVertex := eArr.tgt_eq
      rw [htgt]
      exact (mem_fullSubcategory_obj_zero _ _).1 c.arrowVertex.val.property
    · have hsrc : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (1 : Fin 2)).op eArr.edge =
          (discreteArrowCartIncl X).app (op ⦋0⦌) aU.arrowVertex := eArr.src_eq
      rw [hsrc]
      exact (mem_fullSubcategory_obj_zero _ _).1 aU.arrowVertex.val.property
  have hMemCart : (⟨eArr.edge, hMemFull⟩ : (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋1⦌) ∈
      (truncatedArrowPullbackSubcategory X 2).obj (op ⦋1⦌) := by
    rw [mem_truncatedArrowPullbackSubcategory_iff 2 (fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩)]
    intro a1
    let fa : Fin 2 →o Fin 2 := stdSimplex.asOrderHom (SSet.yonedaEquiv a1)
    have hconst_of (c₀ : Fin 2) (h0 : fa 0 = c₀) (h1 : fa 1 = c₀) :
        a1 = SSet.const (stdSimplex.obj₀Equiv.symm c₀) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      fin_cases k
      · exact h0
      · exact h1
    have hmono : fa 0 ≤ fa 1 := fa.monotone (show (0 : Fin 2) ≤ 1 by decide)
    match h0 : fa 0, h1 : fa 1 with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [hconst_of 0 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hid : a1 = 𝟙 Δ[1] := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro k
        fin_cases k
        · exact h0
        · exact h1
      rw [hid, Category.id_comp]
      exact heCart
    | ⟨1, _⟩, ⟨0, _⟩ =>
      exfalso
      have : (1 : ℕ) ≤ 0 := by simpa [h0, h1] using Fin.le_iff_val_le_val.1 hmono
      omega
    | ⟨1, _⟩, ⟨1, _⟩ =>
      rw [hconst_of 1 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
  let sEdge : Edge aU.arrowVertex c.arrowVertex :=
    Edge.mk ⟨⟨eArr.edge, hMemFull⟩, hMemCart⟩
      (Subtype.ext (Subtype.ext eArr.src_eq))
      (Subtype.ext (Subtype.ext eArr.tgt_eq))
  have hTgtEq : ((sEdge.map (discreteArrowCartTarget X)).ofEq
      aU.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex) = bang := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (eArr.map (arrowEndpoint X 1)).edge = SSet.yonedaEquiv.symm bang.edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm ((Pbang.overEdge c.sliceVertex).map (ArrowsOver.toArrow bang)).edge ≫
      arrowEndpoint X 1 = _
    have hcond : ArrowsOver.toArrow bang ≫ arrowEndpoint X 1 =
        ArrowsOver.toInterval bang ≫ SSet.yonedaEquiv.symm bang.edge := pullback.condition
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Pbang.yonedaEquiv_symm_overEdge,
      Category.assoc, SlicePullback.overMap, Category.assoc, hcond,
      ← Category.assoc (pullback.lift _ _ _), pullback.lift_snd]
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
  have hGrp : IsGroupPullbackHom hX aU c (homMk sEdge) := by
    refine ⟨sEdge, rfl, hTgtEq.symm ▸ Pbang, ?_⟩
    let := sliceHomotopyCart hX U
    let := sliceHomotopyCart hX t
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pbang.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pbang
    let : (SSet.mapHomotopyCategory Pbang.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let := aU.sliceGrpObj
    let := c.sliceGrpObj
    let mTgt : MonObj (HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) c.sliceVertex)) :=
      (SSet.mapHomotopyCategory Pbang.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
    have hMonId : @IsMonHom _ _ _ (HomotopyCategory.mk aU.sliceVertex)
        (HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) c.sliceVertex)) _ mTgt
        (eqToHom (congrArg HomotopyCategory.mk haU_slice.symm)) := by
      let : PreservesFiniteProducts (discreteObjectsInclusion (sliceAt X t)) :=
        preservesFiniteProducts_discreteObjectsInclusion
          (isInfinityTopos_simplicialOvercategory hX t).connectivityAmbient.admitsFiniteColimits_op
      let : PreservesFiniteProducts (discreteObjectsInclusion (sliceAt X U)) :=
        preservesFiniteProducts_discreteObjectsInclusion
          (isInfinityTopos_simplicialOvercategory hX U).connectivityAmbient.admitsFiniteColimits_op
      let : (discreteObjectsInclusion (sliceAt X t)).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      let : (discreteObjectsInclusion (sliceAt X U)).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      let mPdisc : MonObj (Pdisc.obj c.group.X) := Pdisc.monObjObj c.group.X
      let mU : MonObj ((discreteObjectsInclusion (sliceAt X U)).obj (Pdisc.obj c.group.X)) :=
        @Functor.monObjObj _ _ _ _ _ _ (discreteObjectsInclusion (sliceAt X U)) _
          (Pdisc.obj c.group.X) mPdisc
      let mIt : MonObj ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X) :=
        (discreteObjectsInclusion (sliceAt X t)).monObjObj c.group.X
      let mPIt : MonObj ((SSet.mapHomotopyCategory Pbang.functor).obj
          ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X)) :=
        @Functor.monObjObj _ _ _ _ _ _ (SSet.mapHomotopyCategory Pbang.functor) _ _ mIt
      let F2 := Pdisc ⋙ discreteObjectsInclusion (sliceAt X U)
      have hmon : @IsMonHom _ _ _
          ((discreteObjectsInclusion (sliceAt X U)).obj (Pdisc.obj c.group.X))
          ((SSet.mapHomotopyCategory Pbang.functor).obj
            ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X))
          mU mPIt (eqToHom (Functor.congr_obj hcomp_eq c.group.X)) := by
        let φMon :=
          (Functor.mapMonCompIso (F := Pdisc)
            (G := discreteObjectsInclusion (sliceAt X U))).inv.app (Mon.mk c.group.X) ≫
          (F2.mapMonNatIso (eqToIso hcomp_eq)).hom.app (Mon.mk c.group.X) ≫
          (Functor.mapMonCompIso (F := discreteObjectsInclusion (sliceAt X t))
            (G := SSet.mapHomotopyCategory Pbang.functor)).hom.app (Mon.mk c.group.X)
        have h1 : @IsMonHom _ _ _ _ _ mU mPIt φMon.hom := φMon.isMonHom_hom
        have heq' : φMon.hom = eqToHom (Functor.congr_obj hcomp_eq c.group.X) := by
          dsimp only [φMon]
          simp
          exact (Category.id_comp _).trans (Category.comp_id _)
        exact heq' ▸ h1
      have hEq1Obj : (discreteObjectsInclusion (sliceAt X U)).obj (Pdisc.obj c.group.X) =
          HomotopyCategory.mk aU.sliceVertex := by
        change (discreteObjectsInclusion (sliceAt X U)).obj aU.group.X =
          HomotopyCategory.mk aU.sliceVertex
        rw [← HomotopyCategory.objEquiv.symm_apply_apply aU.group.X]; rfl
      have hIso1 : @IsMonHom _ _ _ (HomotopyCategory.mk aU.sliceVertex)
          ((discreteObjectsInclusion (sliceAt X U)).obj (Pdisc.obj c.group.X)) _ mU
          (eqToHom hEq1Obj.symm) := by
        let e1 : (discreteObjectsInclusion (sliceAt X U)).obj aU.group.X ≅
            HomotopyCategory.mk aU.sliceVertex := eqToIso hEq1Obj
        let : GrpObj ((discreteObjectsInclusion (sliceAt X U)).obj aU.group.X) :=
          (discreteObjectsInclusion (sliceAt X U)).grpObjObj
        have h1 : @IsMonHom _ _ _ _ _ mU _ e1.hom := isMonHom_grpObjOfIso e1
        exact @isMonHom_inv_of_iso _ _ _ _ _ mU _ e1 h1
      have hEq2Obj : (discreteObjectsInclusion (sliceAt X t)).obj c.group.X =
          HomotopyCategory.mk c.sliceVertex := by
        rw [← HomotopyCategory.objEquiv.symm_apply_apply c.group.X]; rfl
      have hIso2 : @IsMonHom _ _ _
          ((SSet.mapHomotopyCategory Pbang.functor).obj
            ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X))
          (HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) c.sliceVertex))
          mPIt mTgt ((SSet.mapHomotopyCategory Pbang.functor).map (eqToHom hEq2Obj)) := by
        let e2 : (discreteObjectsInclusion (sliceAt X t)).obj c.group.X ≅
            HomotopyCategory.mk c.sliceVertex := eqToIso hEq2Obj
        let : GrpObj ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X) :=
          (discreteObjectsInclusion (sliceAt X t)).grpObjObj
        have h2 : @IsMonHom _ _ _ _ _ mIt _ e2.hom := isMonHom_grpObjOfIso e2
        exact @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory Pbang.functor) _
          ((discreteObjectsInclusion (sliceAt X t)).obj c.group.X)
          (HomotopyCategory.mk c.sliceVertex) mIt _ e2.hom h2
      have hcompMon := @isMonHom_comp' _ _ _ _ _ _ _ mU mTgt _ _ hIso1
        (@isMonHom_comp' _ _ _ _ _ _ mU mPIt mTgt _ _ hmon hIso2)
      have hIdEq : eqToHom hEq1Obj.symm ≫
          eqToHom (Functor.congr_obj hcomp_eq c.group.X) ≫
          (SSet.mapHomotopyCategory Pbang.functor).map (eqToHom hEq2Obj) =
          eqToHom (show HomotopyCategory.mk aU.sliceVertex =
            (SSet.mapHomotopyCategory Pbang.functor).obj (HomotopyCategory.mk c.sliceVertex) from
            congrArg HomotopyCategory.mk haU_slice.symm) :=
        eqToHom_comp_eqToHom_map (SSet.mapHomotopyCategory Pbang.functor)
          hEq1Obj.symm (Functor.congr_obj hcomp_eq c.group.X) hEq2Obj
      exact hIdEq ▸ hcompMon
    have hGoal : ∀ (e : Edge U t) (he : e = bang)
        (Pe : SlicePullback (SSet.const U) (SSet.const t) (SSet.yonedaEquiv.symm e.edge))
        (hPe : he ▸ Pe = Pbang)
        (sO : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) aU.sliceVertex)
          ((ArrowsOver.ofTarget e).app (op ⦋0⦌) c.sliceVertex)),
        (sO.map (ArrowsOver.toArrow e)).edge =
          ((Pbang.overEdge c.sliceVertex).map (ArrowsOver.toArrow bang)).edge →
        (sO.map (ArrowsOver.toInterval e)).edge =
          ((Pbang.overEdge c.sliceVertex).map (ArrowsOver.toInterval bang)).edge →
        letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pe.functor) :=
          preservesFiniteProducts_slicePullbackFunctor hX Pe
        letI : (SSet.mapHomotopyCategory Pe.functor).Monoidal :=
          Functor.Monoidal.ofChosenFiniteProducts _
        letI : MonObj (HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) c.sliceVertex)) :=
          (SSet.mapHomotopyCategory Pe.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
        IsMonHom (Pe.factorOverEdge (homMk sO)) := by
      intro e he Pe hPe sO hsO₁ hsO₂
      cases he
      cases hPe
      have hEq1 : Pe.factorOverEdge (homMk sO) =
          eqToHom (congrArg HomotopyCategory.mk haU_slice.symm) := by
        symm
        refine Pe.eq_factorOverEdge (homMk sO) ?_
        have hEdgeEq : sO = (Pe.overEdge c.sliceVertex).ofEq
            (congrArg ((ArrowsOver.ofSource bang).app (op ⦋0⦌)) haU_slice) rfl := by
          apply Edge.ext
          apply SSet.yonedaEquiv.symm.injective
          apply pullback.hom_ext
          · rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, SSet.yonedaEquiv_symm_comp,
              ← Edge.map_edge, hsO₁]
            rfl
          · rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, SSet.yonedaEquiv_symm_comp,
              ← Edge.map_edge, hsO₂]
            rfl
        rw [hEdgeEq, homMk_ofEq_aux, eqToHom_refl, Category.comp_id]
        change (SSet.mapHomotopyCategory (ArrowsOver.ofSource bang)).map (eqToHom _) ≫ _ = _
        rw [eqToHom_map]
      exact hEq1.symm ▸ hMonId
    have hRes := hGoal
      ((sEdge.map (discreteArrowCartTarget X)).ofEq
        aU.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex)
      hTgtEq (hTgtEq.symm ▸ Pbang)
      (eq_rec_symm_self
        (P := fun e : Edge U t ↦ SlicePullback (SSet.const U) (SSet.const t)
          (SSet.yonedaEquiv.symm e.edge))
        hTgtEq Pbang)
      (liftEdgeToArrowsOver sEdge)
      (by rw [liftEdgeToArrowsOver_map_toArrow]; rfl)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.map_edge,
          ← SSet.yonedaEquiv_symm_comp, Pbang.yonedaEquiv_symm_overEdge, Category.assoc,
          SlicePullback.overMap, pullback.lift_snd]
        change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ =
          IntervalCorrespondence.intervalEdge c.sliceVertex ≫
            CartesianMonoidalCategory.snd (simplicialOvercategory (SSet.const t)) Δ[1]
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
        exact (lift_snd _ _).symm)
    exact hRes
  exact ⟨Over.mk ⟨homMk sEdge, hGrp⟩,
    ⟨eqToIso (HomotopyCategory.objEquiv.symm_apply_apply Uobj)⟩⟩

/-- **HTT Notation 7.2.2.22 (printed p. 732):** The composite forgetful functor
`Band_A(X) ⥤ Band(X) ⥤ hX` is an equivalence of categories. -/
theorem isEquivalence_fixedBandToBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X)) :
    (fixedBandToBase hX ht A).IsEquivalence := by
  have : (fixedBandToBase hX ht A).Full := full_fixedBandToBase hX ht A
  have : (fixedBandToBase hX ht A).Faithful := faithful_fixedBandToBase hX ht A
  have : (fixedBandToBase hX ht A).EssSurj := essSurj_fixedBandToBase hX ht A
  exact {}

end FixedBandCategory

/-! ## Section 3: Exact 3-level mapping-space comparison (Hub `#3662` & HTT Lemma 7.2.2.25) -/

section ThreeLevelMappingSpaces

/-! ### Component subcomplexes, pullbacks, and trivial Kan fibrations -/

/-- Every `componentSubcomplex P` is a component summand in the sense of
`GerbeCohomologyClassification.IsComponentSummand`. -/
theorem isComponentSummand_componentSubcomplex {Z : SSet.{u}} (P : π₀ Z → Prop) :
    IsComponentSummand (componentSubcomplex P) where
  mem_of_vertex σ v hv :=
    (mem_componentSubcomplex_iff P σ (SimplexCategory.const ⦋0⦌ _ v)).2
      ((mem_componentSubcomplex_obj_zero P _).1 hv)

/-- Pulling back a component subcomplex along any simplicial map `h : M ⟶ N` yields the
component subcomplex selected by `P ∘ mapπ₀ h`. -/
theorem isPullback_componentSubcomplexMap {M N : SSet.{u}} (h : M ⟶ N) (P : π₀ N → Prop) :
    IsPullback
      (componentSubcomplex (fun c : π₀ M ↦ P (mapπ₀ h c))).ι
      (componentSubcomplexMap h (fun c : π₀ M ↦ P (mapπ₀ h c)) P fun _ hc ↦ hc)
      h (componentSubcomplex P).ι := by
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux'
      (PullbackCone.mk (componentSubcomplex (fun c : π₀ M ↦ P (mapπ₀ h c))).ι
        (componentSubcomplexMap h (fun c : π₀ M ↦ P (mapπ₀ h c)) P fun _ hc ↦ hc)
        (componentSubcomplexMap_ι h _ _ _).symm)
      fun s ↦ ?_)
  have hfac : ∀ v : s.pt _⦋0⦌, P (mapπ₀ h (π₀.mk (s.fst.app (op ⦋0⦌) v))) := fun v ↦ by
    rw [mapπ₀_mk]
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋0⦌)) v
    change h.app (op ⦋0⦌) (s.fst.app (op ⦋0⦌) v) = (s.snd.app (op ⦋0⦌) v).val at hw
    rw [hw]
    exact (mem_componentSubcomplex_obj_zero P _).1 (s.snd.app (op ⦋0⦌) v).property
  let l : s.pt ⟶ (componentSubcomplex (fun c : π₀ M ↦ P (mapπ₀ h c)) : SSet.{u}) :=
    Subcomplex.lift s.fst (by
      rintro d _ ⟨x, rfl⟩ v
      have hv := ConcreteCategory.congr_hom (s.fst.naturality v.op) x
      change s.fst.app (op ⦋0⦌) (s.pt.map v.op x) = M.map v.op (s.fst.app d x) at hv
      exact hv ▸ hfac (s.pt.map v.op x))
  have hl : l ≫ (componentSubcomplex (fun c : π₀ M ↦ P (mapπ₀ h c))).ι = s.fst :=
    Subcomplex.lift_ι _ _
  refine ⟨l, hl, ?_, fun {m} hm₁ _ ↦ (cancel_mono (componentSubcomplex _).ι).1 (hm₁.trans hl.symm)⟩
  apply (cancel_mono (componentSubcomplex P).ι).1
  dsimp only [PullbackCone.mk_snd]
  calc l ≫ componentSubcomplexMap h (fun c ↦ P (mapπ₀ h c)) P (fun _ hc ↦ hc) ≫ (componentSubcomplex P).ι
      = l ≫ ((componentSubcomplex (fun c ↦ P (mapπ₀ h c))).ι ≫ h) :=
          congrArg (l ≫ ·) (componentSubcomplexMap_ι h _ P _)
    _ = (l ≫ (componentSubcomplex (fun c ↦ P (mapπ₀ h c))).ι) ≫ h := (Category.assoc _ _ _).symm
    _ = s.fst ≫ h := congrArg (· ≫ h) hl
    _ = s.snd ≫ (componentSubcomplex P).ι := s.condition

/-- Restricting a trivial Kan fibration `q : Z' ⟶ M` to the preimage of any component subcomplex
`componentSubcomplex P ⊆ M` yields a trivial Kan fibration. -/
theorem trivialKanFibrations_componentSubcomplexMap_of_trivialKanFibrations
    {Z' M : SSet.{u}} (q : Z' ⟶ M) (hq : trivialKanFibrations q) (P : π₀ M → Prop) :
    trivialKanFibrations
      (componentSubcomplexMap q (fun c : π₀ Z' ↦ P (mapπ₀ q c)) P fun _ hc ↦ hc) :=
  trivialKanFibrations.of_isPullback (isPullback_componentSubcomplexMap q P) hq

/-- Every trivial Kan fibration restricted to a component summand admits a simplicial homotopy
inverse (when the base is a Kan complex). -/
theorem hasSimplicialHomotopyInverse_componentSubcomplexMap_of_trivialKanFibrations
    {Z' M : SSet.{u}} [M.KanComplex] (q : Z' ⟶ M) (hq : trivialKanFibrations q) (P : π₀ M → Prop) :
    HasSimplicialHomotopyInverse
      (componentSubcomplexMap q (fun c : π₀ Z' ↦ P (mapπ₀ q c)) P fun _ hc ↦ hc) := by
  have htriv := trivialKanFibrations_componentSubcomplexMap_of_trivialKanFibrations q hq P
  have hq_rlp : (monomorphisms SSet.{u}).rlp q := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hq
  have htriv_rlp : (monomorphisms SSet.{u}).rlp
      (componentSubcomplexMap q (fun c : π₀ Z' ↦ P (mapπ₀ q c)) P fun _ hc ↦ hc) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have : (componentSubcomplex P : SSet.{u}).KanComplex := componentSubcomplex_kanComplex P
  have : Fibration q :=
    (HomotopicalAlgebra.fibration_iff q).2 fun _ _ i hi ↦
      hq_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : Z'.KanComplex := isFibrant_of_fibration q
  have : (componentSubcomplex (fun c : π₀ Z' ↦ P (mapπ₀ q c)) : SSet.{u}).KanComplex :=
    componentSubcomplex_kanComplex _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv_rlp

/-! ### Pullback preservation of `leftMappingSpace` -/

/-- `leftMappingSpace` preserves pullback squares in `SSet.{u}` strictly. -/
theorem isPullback_leftMappingSpace {A B C P : SSet.{u}}
    {fst : P ⟶ A} {snd : P ⟶ B} {χ : A ⟶ C} {ψ : B ⟶ C}
    (hpb : IsPullback fst snd χ ψ) (x y : P _⦋0⦌) :
    IsPullback
      (leftMappingSpaceMap fst x y)
      (leftMappingSpaceMap snd x y)
      (leftMappingSpaceMap χ (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) ≫
        eqToHom (congrArg₂ leftMappingSpace
          (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) y)))
      (leftMappingSpaceMap ψ (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y)) := by
  have hx : χ.app (op ⦋0⦌) (fst.app (op ⦋0⦌) x) = ψ.app (op ⦋0⦌) (snd.app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) x
  have hy : χ.app (op ⦋0⦌) (fst.app (op ⦋0⦌) y) = ψ.app (op ⦋0⦌) (snd.app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op ⦋0⦌)) y
  have heqToHom_val : ∀ {T : SSet.{u}} {c₁ c₂ d₁ d₂ : C _⦋0⦌} (hc : c₁ = c₂) (hd : d₁ = d₂)
      (g : T ⟶ leftMappingSpace c₁ d₁),
      (leftMappingSpaceHomEquiv T c₂ d₂ (g ≫ eqToHom (congrArg₂ leftMappingSpace hc hd))).val =
        (leftMappingSpaceHomEquiv T c₁ d₁ g).val := by
    rintro T c₁ c₂ d₁ d₂ rfl rfl g
    rw [eqToHom_refl, Category.comp_id]
  have hw : leftMappingSpaceMap fst x y ≫
        (leftMappingSpaceMap χ (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) ≫
          eqToHom (congrArg₂ leftMappingSpace hx hy)) =
      leftMappingSpaceMap snd x y ≫
        leftMappingSpaceMap ψ (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) := by
    apply (leftMappingSpaceHomEquiv (leftMappingSpace x y) _ _).injective
    apply Subtype.ext
    rw [← Category.assoc, heqToHom_val hx hy, leftMappingSpaceMap_homEquiv,
      ← Category.id_comp (leftMappingSpaceMap fst x y), leftMappingSpaceMap_homEquiv,
      leftMappingSpaceMap_homEquiv, ← Category.id_comp (leftMappingSpaceMap snd x y),
      leftMappingSpaceMap_homEquiv, Category.assoc, Category.assoc, hpb.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hw) fun s ↦ ?_)
  let h₁ := leftMappingSpaceHomEquiv s.pt (fst.app (op ⦋0⦌) x) (fst.app (op ⦋0⦌) y) s.fst
  let h₂ := leftMappingSpaceHomEquiv s.pt (snd.app (op ⦋0⦌) x) (snd.app (op ⦋0⦌) y) s.snd
  have hcompat : h₁.val ≫ χ = h₂.val ≫ ψ := by
    have hcond := congrArg (fun k ↦ (leftMappingSpaceHomEquiv s.pt _ _ k).val) s.condition
    dsimp only at hcond
    rw [← Category.assoc, heqToHom_val hx hy, leftMappingSpaceMap_homEquiv,
      leftMappingSpaceMap_homEquiv] at hcond
    exact hcond
  let hP : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) s.pt ⟶ P :=
    hpb.lift h₁.val h₂.val hcompat
  have hP_inl : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] s.pt ≫ hP = SSet.const x := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, h₁.property.1, SSet.const_comp]
    · rw [Category.assoc, hpb.lift_snd, h₂.property.1, SSet.const_comp]
  have hP_inr : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] s.pt ≫ hP = SSet.const y := by
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, h₁.property.2, SSet.const_comp]
    · rw [Category.assoc, hpb.lift_snd, h₂.property.2, SSet.const_comp]
  let l : s.pt ⟶ leftMappingSpace x y := (leftMappingSpaceHomEquiv s.pt x y).symm ⟨hP, hP_inl, hP_inr⟩
  refine ⟨l, ?_, ?_, fun {m} hm₁ hm₂ ↦ ?_⟩
  · apply (leftMappingSpaceHomEquiv s.pt _ _).injective
    apply Subtype.ext
    dsimp only [PullbackCone.mk_fst]
    rw [leftMappingSpaceMap_homEquiv]
    have hl_val : (leftMappingSpaceHomEquiv s.pt x y l).val = hP :=
      congrArg Subtype.val ((leftMappingSpaceHomEquiv s.pt x y).apply_symm_apply _)
    rw [hl_val]
    exact hpb.lift_fst h₁.val h₂.val hcompat
  · apply (leftMappingSpaceHomEquiv s.pt _ _).injective
    apply Subtype.ext
    dsimp only [PullbackCone.mk_snd]
    rw [leftMappingSpaceMap_homEquiv]
    have hl_val : (leftMappingSpaceHomEquiv s.pt x y l).val = hP :=
      congrArg Subtype.val ((leftMappingSpaceHomEquiv s.pt x y).apply_symm_apply _)
    rw [hl_val]
    exact hpb.lift_snd h₁.val h₂.val hcompat
  · dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm₁ hm₂
    apply (leftMappingSpaceHomEquiv s.pt x y).injective
    apply Subtype.ext
    have hl_val : (leftMappingSpaceHomEquiv s.pt x y l).val = hP :=
      congrArg Subtype.val ((leftMappingSpaceHomEquiv s.pt x y).apply_symm_apply _)
    rw [hl_val]
    apply hpb.hom_ext
    · rw [← leftMappingSpaceMap_homEquiv, hm₁, hpb.lift_fst]
    · rw [← leftMappingSpaceMap_homEquiv, hm₂, hpb.lift_snd]

/-! ### Standard-simplex coordinates and vertex-edge identification for `leftMappingSpace` -/

/-- Standard-simplex coordinates for `n`-simplices of `leftMappingSpace x y`. -/
def leftMappingSpaceStdSimplexEquiv {C : SSet.{u}} (x y : C _⦋0⦌) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) ≃
      { a : (Δ[0 + n + 1] : SSet.{u}) ⟶ C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) ≫ a = SSet.const x ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) ≫ a = SSet.const y } := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n
  refine (leftMappingSpaceHomEquiv Δ[n] x y).trans ?_
  refine (e.homCongr (Iso.refl C)).subtypeEquiv ?_
  intro f
  change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫ f = SSet.const x ∧
    LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[n] ≫ f = SSet.const y) ↔
    (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) ≫ (e.inv ≫ f ≫ 𝟙 C) = SSet.const x ∧
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) ≫ (e.inv ≫ f ≫ 𝟙 C) = SSet.const y)
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
    ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  simp only [e, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]

theorem leftMappingSpaceStdSimplexEquiv_val {C : SSet.{u}} (x y : C _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (leftMappingSpaceStdSimplexEquiv x y n f).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 n).inv ≫
        (leftMappingSpaceHomEquiv Δ[n] x y f).val := by
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 n).inv ≫
      (leftMappingSpaceHomEquiv Δ[n] x y f).val ≫ 𝟙 C = _
  rw [Category.comp_id]

theorem leftMappingSpaceStdSimplexEquiv_naturality {C : SSet.{u}} (x y : C _⦋0⦌)
    {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (leftMappingSpaceStdSimplexEquiv x y m (stdSimplex.map d ≫ f)).val =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d) ≫
        (leftMappingSpaceStdSimplexEquiv x y n f).val := by
  let j := stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d)
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map d)
  let eₘ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 m
  let eₙ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n
  have hg : (leftMappingSpaceHomEquiv Δ[m] x y (stdSimplex.map d ≫ f)).val =
      J ≫ (leftMappingSpaceHomEquiv Δ[n] x y f).val :=
    leftMappingSpaceHomEquiv_naturality x y (stdSimplex.map d) f
  have h : J ≫ eₙ.hom = eₘ.hom ≫ j := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) d
    have hId : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.map_id _
    rw [hId] at h
    exact h
  rw [leftMappingSpaceStdSimplexEquiv_val, leftMappingSpaceStdSimplexEquiv_val]
  apply (cancel_epi eₘ.hom).1
  rw [Iso.hom_inv_id_assoc, hg, ← Category.assoc, ← h]
  simp only [Category.assoc]
  change J ≫ _ = J ≫ eₙ.hom ≫ eₙ.inv ≫ _
  rw [eₙ.hom_inv_id_assoc]

/-- The edge in `C` represented by a vertex `v : (leftMappingSpace x y) _⦋0⦌`. -/
def edgeOfLeftMappingVertex {C : SSet.{u}} {x y : C _⦋0⦌} (v : (leftMappingSpace x y) _⦋0⦌) :
    Edge x y :=
  let a := leftMappingSpaceStdSimplexEquiv x y 0 (SSet.yonedaEquiv.symm v)
  Edge.mk (SSet.yonedaEquiv a.val)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hδ1 : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
        apply congrArg stdSimplex.map
        ext k; fin_cases k; rfl
      rw [hδ1, a.property.1, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hδ0 : stdSimplex.δ (0 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
        apply congrArg stdSimplex.map
        ext k; fin_cases k; rfl
      rw [hδ0, a.property.2, SSet.yonedaEquiv_const])

/-- Evaluating `leftMappingSpaceComponentsEquiv` on a vertex `v` recovers the homotopy class of
`edgeOfLeftMappingVertex v`. -/
theorem leftMappingSpaceComponentsEquiv_mk {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (v : (leftMappingSpace x y) _⦋0⦌) :
    leftMappingSpaceComponentsEquiv x y (π₀.mk v) = homMk (edgeOfLeftMappingVertex v) := by
  dsimp only [leftMappingSpaceComponentsEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
  congr 1
  let e := edgeOfLeftMappingVertex v
  let w := (leftMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) v
  apply Edge.ext
  let inc := LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion x y
  change (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge
    (inc.app _ w)).edge = e.edge
  rw [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
  change SSet.yonedaEquiv ((ρ_ (Δ[1] : SSet.{u})).inv ≫
      MonoidalClosed.uncurry ((SSet.unitHomEquiv _).symm (inc.app (op ⦋0⦌) w))) = e.edge
  have hunit : (SSet.unitHomEquiv _).symm (inc.app (op ⦋0⦌) w) =
      stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ SSet.yonedaEquiv.symm w ≫ inc := by
    rw [← Category.assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp]
    rfl
  rw [hunit, ← Category.assoc (stdSimplex.isTerminalObj₀.from _)]
  have hnat := LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality x y
    (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) (SSet.yonedaEquiv.symm w)
  rw [LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry] at hnat
  change SSet.yonedaEquiv ((ρ_ (Δ[1] : SSet.{u})).inv ≫
      MonoidalClosed.uncurry ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
        SSet.yonedaEquiv.symm w) ≫ inc)) = e.edge
  dsimp only [inc, LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion]
  rw [hnat]
  have hw_symm : SSet.yonedaEquiv.symm w =
      SSet.yonedaEquiv.symm v ≫ leftMappingSpaceToCylinderFiber x y :=
    (SSet.yonedaEquiv_symm_comp v (leftMappingSpaceToCylinderFiber x y)).symm
  rw [hw_symm, leftMappingSpaceToCylinderFiber_computation]
  have hprefix : LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{u} 0 =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
    rw [cylinderToPrefixPointJoin_zero_comp_std, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hprefix, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    ← Category.assoc (ρ_ _).inv, show (ρ_ (Δ[1] : SSet.{u})).inv ≫
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) (𝟙_ SSet.{u}) = 𝟙 (Δ[1] : SSet.{u}) by simp,
    Category.id_comp]
  change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (leftMappingSpaceHomEquiv Δ[0] x y (SSet.yonedaEquiv.symm v)).val) =
    SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv x y 0 (SSet.yonedaEquiv.symm v)).val
  rw [leftMappingSpaceStdSimplexEquiv_val]

/-! ### Left mapping spaces in a nerve and faithful functors -/

private theorem yonedaEquiv_stdSimplex_map_comp {Z : SSet.{v}} {m n : ℕ}
    (d : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{v}) ⟶ Z) :
    SSet.yonedaEquiv (stdSimplex.map d ≫ f) = Z.map d.op (SSet.yonedaEquiv f) := by
  have h := ConcreteCategory.congr_hom (f.naturality d.op) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  change f.app (op ⦋m⦌) ((Δ[n] : SSet.{v}).map d.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) =
    Z.map d.op (f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) at h
  have h1 : (Δ[n] : SSet.{v}).map d.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
      SSet.yonedaEquiv (stdSimplex.map d) := by
    change stdSimplex.objEquiv.symm (d ≫ 𝟙 ⦋n⦌) = stdSimplex.objEquiv.symm (d ≫ 𝟙 ⦋n⦌)
    rfl
  rw [h1, ← SSet.yonedaEquiv_comp] at h
  exact h

private theorem inl'_zero_val (n : ℕ) :
    ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).toOrderHom 0).val = 0 := by
  rw [AugmentedSimplexCategory.inl'_eval]
  rfl

private theorem inr'_val (n : ℕ) (j : Fin (n + 1)) :
    ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).toOrderHom j).val = 1 + j.val := by
  rw [AugmentedSimplexCategory.inr'_eval]
  simp only [Fin.val_cast, Fin.val_natAdd]

private theorem tensorHomOf_zero_val {n : ℕ} (d : ⦋0⦌ ⟶ ⦋n⦌) :
    ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d).toOrderHom 0).val = 0 := by
  have h := AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
    (x₂ := .of ⦋0⦌) (y₂ := .of ⦋n⦌) (𝟙 _) d
  change AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d =
    𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌ at h
  rw [Category.id_comp] at h
  have h0 : (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 0 := Fin.ext (inl'_zero_val 0)
  have hval := congrArg (fun f : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ ↦ (f.toOrderHom 0).val) h
  change ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d).toOrderHom
      ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0)).val = _ at hval
  rw [h0, inl'_zero_val] at hval
  exact hval

private theorem tensorHomOf_one_val {n : ℕ} (d : ⦋0⦌ ⟶ ⦋n⦌) :
    ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d).toOrderHom 1).val =
      1 + (d.toOrderHom 0).val := by
  have h := AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
    (x₂ := .of ⦋0⦌) (y₂ := .of ⦋n⦌) (𝟙 _) d
  change AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d =
    d ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌ at h
  have h1 : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 1 := Fin.ext (inr'_val 0 0)
  have hval := congrArg (fun f : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ ↦ (f.toOrderHom 0).val) h
  change ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d).toOrderHom
      ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0)).val =
    ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).toOrderHom (d.toOrderHom 0)).val at hval
  rw [h1, inr'_val] at hval
  exact hval

set_option backward.isDefEq.respectTransparency false in
/-- Every `n`-simplex of `leftMappingSpace a b` in the nerve of an ordinary category is constant. -/
theorem leftMappingSpace_nerve_simplex_eq_const {B : Type u} [Category.{v} B]
    (a b : (nerve B) _⦋0⦌) {n : ℕ} (τ : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b) :
    τ = SSet.const (τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let v₀ : (leftMappingSpace a b) _⦋0⦌ := τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  apply (leftMappingSpaceStdSimplexEquiv a b n).injective
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  let F₁ : ComposableArrows B (0 + n + 1) :=
    SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ).val
  let F₂ : ComposableArrows B (0 + n + 1) :=
    SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (SSet.const v₀)).val
  change F₁ = F₂
  let R : ⦋n⦌ ⟶ ⦋0 + n + 1⦌ := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌
  let L : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌
  have hInl (τ' : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b) :
      (SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').val).obj (L.toOrderHom 0) = a.obj 0 := by
    have h := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').property.1
    rw [yonedaEquiv_stdSimplex_map_comp, SSet.yonedaEquiv_const] at h
    exact congrArg (fun x : ComposableArrows B 0 ↦ x.obj 0) h
  have hInrObj (τ' : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b) (j : Fin (n + 1)) :
      (SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').val).obj (R.toOrderHom j) = b.obj 0 := by
    have h := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').property.2
    rw [yonedaEquiv_stdSimplex_map_comp] at h
    exact congrArg (fun x : ComposableArrows B n ↦ x.obj j) h
  have hInrMap (τ' : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b)
      {i j : Fin (n + 1)} (hij : i ≤ j) :
      (SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').val).map
          (homOfLE (R.toOrderHom.monotone hij)) =
        eqToHom ((hInrObj τ' i).trans (hInrObj τ' j).symm) := by
    let G := SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').val
    have hR := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n τ').property.2
    rw [yonedaEquiv_stdSimplex_map_comp] at hR
    have hMap := Functor.congr_hom hR (homOfLE hij)
    have hConst : (SSet.yonedaEquiv (SSet.const b : (Δ[n] : SSet.{max u v}) ⟶ nerve B)).map
        (homOfLE hij) = 𝟙 (b.obj 0) := by
      change ((nerve B).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op b).map (homOfLE hij) = 𝟙 (b.obj 0)
      exact b.map_id 0
    have h1 : ((nerve B).map R.op G).map (homOfLE hij) =
        G.map (homOfLE (R.toOrderHom.monotone hij)) := rfl
    have htr : ∀ {x y z : B} (hx : x = z) (hy : z = y),
        eqToHom hx ≫ 𝟙 z ≫ eqToHom hy = eqToHom (hx.trans hy) := by
      rintro x y z rfl rfl; simp
    rw [h1, hConst] at hMap
    exact hMap.trans (htr _ _)
  have h0le : L.toOrderHom 0 ≤ R.toOrderHom 0 := by
    change (L.toOrderHom 0).val ≤ (R.toOrderHom 0).val
    rw [inl'_zero_val, inr'_val]; omega
  have h01 : F₁.map (homOfLE h0le) =
      eqToHom ((hInl τ).trans (hInl (SSet.const v₀)).symm) ≫
        F₂.map (homOfLE h0le) ≫
        eqToHom ((hInrObj (SSet.const v₀) 0).trans (hInrObj τ 0).symm) := by
    let d0 : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
    have hτ0 : stdSimplex.map d0 ≫ τ = stdSimplex.map d0 ≫ SSet.const v₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      change τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (SSet.const v₀ : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)
      rw [const_app_zero]
    have hnat1 := leftMappingSpaceStdSimplexEquiv_naturality a b d0 τ
    have hnat2 := leftMappingSpaceStdSimplexEquiv_naturality a b d0 (SSet.const v₀)
    have hEq := congrArg (fun g ↦ SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b 0 g).val) hτ0
    rw [hnat1, hnat2, yonedaEquiv_stdSimplex_map_comp, yonedaEquiv_stdSimplex_map_comp] at hEq
    have hMap := Functor.congr_hom hEq (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    let T : ⦋0 + 0 + 1⦌ ⟶ ⦋0 + n + 1⦌ := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) d0
    have hT0 : T.toOrderHom 0 = L.toOrderHom 0 :=
      Fin.ext ((tensorHomOf_zero_val d0).trans (inl'_zero_val n).symm)
    have hT1 : T.toOrderHom 1 = R.toOrderHom 0 :=
      Fin.ext ((tensorHomOf_one_val d0).trans (inr'_val n 0).symm)
    have hF1 : ((nerve B).map T.op F₁).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
        eqToHom (congrArg F₁.obj hT0) ≫ F₁.map (homOfLE h0le) ≫
          eqToHom (congrArg F₁.obj hT1.symm) := by
      change F₁.map (homOfLE (T.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))) = _
      have : ∀ {a₁ a₂ b₁ b₂ : Fin (0 + n + 1 + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂),
          F₁.map (homOfLE h1) = eqToHom (congrArg F₁.obj ha) ≫ F₁.map (homOfLE h2) ≫
            eqToHom (congrArg F₁.obj hb.symm) := by
        rintro _ _ _ _ rfl rfl h1 h2; simp
      exact this hT0 hT1 _ _
    have hF2 : ((nerve B).map T.op F₂).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
        eqToHom (congrArg F₂.obj hT0) ≫ F₂.map (homOfLE h0le) ≫
          eqToHom (congrArg F₂.obj hT1.symm) := by
      change F₂.map (homOfLE (T.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))) = _
      have : ∀ {a₁ a₂ b₁ b₂ : Fin (0 + n + 1 + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂),
          F₂.map (homOfLE h1) = eqToHom (congrArg F₂.obj ha) ≫ F₂.map (homOfLE h2) ≫
            eqToHom (congrArg F₂.obj hb.symm) := by
        rintro _ _ _ _ rfl rfl h1 h2; simp
      exact this hT0 hT1 _ _
    rw [hF1, hF2] at hMap
    have hMap' := congrArg (fun m ↦ eqToHom (congrArg F₁.obj hT0.symm) ≫ m ≫
      eqToHom (congrArg F₁.obj hT1)) hMap
    simpa [Category.assoc] using hMap'
  have hcases : ∀ i : Fin (0 + n + 1 + 1), i = L.toOrderHom 0 ∨ ∃ j : Fin (n + 1), i = R.toOrderHom j := by
    intro i
    by_cases hi : i.val = 0
    · left; exact Fin.ext (hi.trans (inl'_zero_val n).symm)
    · right
      refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
      rw [inr'_val]
      dsimp only
      omega
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    rcases hcases i with rfl | ⟨j, rfl⟩
    · exact (hInl τ).trans (hInl (SSet.const v₀)).symm
    · exact (hInrObj τ j).trans (hInrObj (SSet.const v₀) j).symm
  · intro i j hij
    have hle : i ≤ j := leOfHom hij
    have hhom : hij = homOfLE hle := Subsingleton.elim _ _
    subst hhom
    rcases hcases i with rfl | ⟨i', rfl⟩
    · rcases hcases j with hjeq | ⟨j', rfl⟩
      · subst hjeq
        have : homOfLE (le_refl (L.toOrderHom 0)) = 𝟙 (L.toOrderHom 0) := rfl
        rw [this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        simp
      · have hfac : homOfLE hle =
            homOfLE h0le ≫ homOfLE (R.toOrderHom.monotone (Fin.zero_le j')) := Subsingleton.elim _ _
        rw [hfac, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          hInrMap τ (Fin.zero_le j'), hInrMap (SSet.const v₀) (Fin.zero_le j'), h01]
        simp [Category.assoc]
    · rcases hcases j with rfl | ⟨j', rfl⟩
      · exfalso
        have : (R.toOrderHom i').val ≤ (L.toOrderHom 0).val := hle
        rw [inl'_zero_val, inr'_val] at this
        omega
      · have hle' : i' ≤ j' := by
          have : (R.toOrderHom i').val ≤ (R.toOrderHom j').val := hle
          rw [inr'_val, inr'_val] at this
          exact Nat.le_of_add_le_add_left this
        rw [hInrMap τ hle', hInrMap (SSet.const v₀) hle']
        simp

/-- For any faithful functor `φ : B_A ⥤ B` and objects `a b : (nerve B_A) _⦋0⦌`, the induced map
on left mapping spaces is an exact simplicial isomorphism onto the component subcomplex selected
by `Set.range (mapπ₀ (leftMappingSpaceMap (nerveMap φ) a b))`. -/
def leftMappingSpaceNerveMapFactorIso {B_A B : Type u} [Category.{v} B_A] [Category.{v} B]
    (φ : B_A ⥤ B) [φ.Faithful] (a b : (nerve B_A) _⦋0⦌) :
    leftMappingSpace a b ≅
      (componentSubcomplex
        (fun c : π₀ (leftMappingSpace ((nerveMap φ).app (op ⦋0⦌) a) ((nerveMap φ).app (op ⦋0⦌) b)) ↦
          c ∈ Set.range (mapπ₀ (leftMappingSpaceMap (nerveMap φ) a b))) : SSet.{max u v}) := by
  let m := leftMappingSpaceMap (nerveMap φ) a b
  let P : π₀ (leftMappingSpace ((nerveMap φ).app (op ⦋0⦌) a) ((nerveMap φ).app (op ⦋0⦌) b)) → Prop :=
    fun c ↦ c ∈ Set.range (mapπ₀ m)
  have hMono_m : Mono m := by
    refine ⟨fun {T} f₁ f₂ hf ↦ ?_⟩
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    let gx : (Δ[n] : SSet.{max u v}) ⟶ T := SSet.yonedaEquiv.symm x
    have h12 : gx ≫ f₁ = gx ≫ f₂ := by
      apply (leftMappingSpaceStdSimplexEquiv a b n).injective
      apply Subtype.ext
      apply SSet.yonedaEquiv.injective
      let F₁ := SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₁)).val
      let F₂ := SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₂)).val
      have hφ_eq : F₁ ⋙ φ = F₂ ⋙ φ := by
        have hcomp : (gx ≫ f₁) ≫ m = (gx ≫ f₂) ≫ m := by
          rw [Category.assoc, Category.assoc, hf]
        have hval := congrArg (fun g ↦ SSet.yonedaEquiv
          (leftMappingSpaceStdSimplexEquiv _ _ n g).val) hcomp
        rw [leftMappingSpaceStdSimplexEquiv_val, leftMappingSpaceStdSimplexEquiv_val,
          leftMappingSpaceMap_homEquiv, leftMappingSpaceMap_homEquiv,
          ← Category.assoc, ← Category.assoc,
          ← leftMappingSpaceStdSimplexEquiv_val, ← leftMappingSpaceStdSimplexEquiv_val] at hval
        exact hval
      let R : ⦋n⦌ ⟶ ⦋0 + n + 1⦌ := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌
      let L : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌
      have hObj (i : Fin (0 + n + 1 + 1)) : F₁.obj i = F₂.obj i := by
        by_cases hi : i.val = 0
        · have hiL : i = L.toOrderHom 0 := Fin.ext (hi.trans (inl'_zero_val n).symm)
          rw [hiL]
          have h1 := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₁)).property.1
          have h2 := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₂)).property.1
          rw [yonedaEquiv_stdSimplex_map_comp] at h1 h2
          exact (congrArg (fun x : ComposableArrows B_A 0 ↦ x.obj 0) h1).trans
            (congrArg (fun x : ComposableArrows B_A 0 ↦ x.obj 0) h2).symm
        · let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
          have hiR : i = R.toOrderHom j := Fin.ext (by rw [inr'_val]; dsimp only [j]; omega)
          rw [hiR]
          have h1 := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₁)).property.2
          have h2 := congrArg SSet.yonedaEquiv (leftMappingSpaceStdSimplexEquiv a b n (gx ≫ f₂)).property.2
          rw [yonedaEquiv_stdSimplex_map_comp] at h1 h2
          exact (congrArg (fun x : ComposableArrows B_A n ↦ x.obj j) h1).trans
            (congrArg (fun x : ComposableArrows B_A n ↦ x.obj j) h2).symm
      change F₁ = F₂
      refine CategoryTheory.Functor.ext hObj fun i j u ↦ ?_
      apply φ.map_injective
      have h := Functor.congr_hom hφ_eq u
      change φ.map (F₁.map u) = eqToHom _ ≫ φ.map (F₂.map u) ≫ eqToHom _ at h
      simpa only [Functor.map_comp, eqToHom_map] using h
    have hApp := congrArg SSet.yonedaEquiv h12
    simpa only [gx, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hApp
  have hpi_inj : Function.Injective
      (π₀.mk (X := leftMappingSpace ((nerveMap φ).app (op ⦋0⦌) a) ((nerveMap φ).app (op ⦋0⦌) b))) := by
    intro v₁ v₂ h
    have hrel : Relation.EqvGen π₀Rel v₁ v₂ := (π₀.mk_eq_mk_iff v₁ v₂).1 h
    clear h
    induction hrel with
    | rel u w h =>
      rcases h with ⟨e⟩
      have hc := leftMappingSpace_nerve_simplex_eq_const _ _ (SSet.yonedaEquiv.symm e.edge)
      have h0 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = u := by
        have h1 := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (1 : Fin 2))
          (SSet.yonedaEquiv.symm e.edge)
        change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = _ at h1
        rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const] at h1
        exact h1.trans e.src_eq
      have h1 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
        have h2 := yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (0 : Fin 2))
          (SSet.yonedaEquiv.symm e.edge)
        change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = _ at h2
        rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const] at h2
        exact h2.trans e.tgt_eq
      have hc1 := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)
      rw [h1, const_app_zero, h0] at hc1
      exact hc1.symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let hom : leftMappingSpace a b ⟶ (componentSubcomplex P : SSet.{max u v}) :=
    Subcomplex.lift m (by
      rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩ v
      have hv := ConcreteCategory.congr_hom (m.naturality v.op) x
      dsimp only [NatTrans.comp_app, types_comp_apply] at hv
      rw [← hv]
      exact ⟨π₀.mk ((leftMappingSpace a b).map v.op x), mapπ₀_mk m _⟩)
  have hhom_ι : hom ≫ (componentSubcomplex P).ι = m := Subcomplex.lift_ι _ _
  have hMono_hom : Mono hom := mono_of_mono_fac hhom_ι
  have hSurj : ∀ (d : SimplexCategoryᵒᵖ), Function.Surjective (hom.app d) := by
    rintro ⟨⟨n⟩⟩ ⟨x, hx⟩
    let τ : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace _ _ := SSet.yonedaEquiv.symm x
    have hτ_const := leftMappingSpace_nerve_simplex_eq_const _ _ τ
    let v₀ := τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hv₀_mem : P (π₀.mk v₀) := by
      have hv : (leftMappingSpace ((nerveMap φ).app (op ⦋0⦌) a) ((nerveMap φ).app (op ⦋0⦌) b)).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x = v₀ := by
        have hnat := ConcreteCategory.congr_hom
          (τ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
          (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
        dsimp only [NatTrans.comp_app, types_comp_apply] at hnat
        have h1 : (Δ[n] : SSet.{max u v}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.ext; intro k; fin_cases k; rfl
        have h2 : τ.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = x := by
          exact Equiv.apply_symm_apply SSet.yonedaEquiv x
        rw [h1, h2] at hnat
        exact hnat.symm
      rw [← hv]
      exact (mem_componentSubcomplex_iff P x (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).1 hx
    obtain ⟨c₀, hc₀⟩ := hv₀_mem
    obtain ⟨u₀, rfl⟩ := π₀.mk_surjective c₀
    rw [mapπ₀_mk] at hc₀
    have hv₀_eq : m.app (op ⦋0⦌) u₀ = v₀ := hpi_inj hc₀
    refine ⟨SSet.yonedaEquiv (SSet.const u₀ : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b), ?_⟩
    apply Subtype.ext
    have hEq : (SSet.const u₀ : (Δ[n] : SSet.{max u v}) ⟶ leftMappingSpace a b) ≫ m = τ := by
      rw [SSet.const_comp, hv₀_eq, ← hτ_const]
    have hy := congrArg SSet.yonedaEquiv hEq
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy
    exact hy
  have : ∀ d : SimplexCategoryᵒᵖ, IsIso (hom.app d) := fun d ↦ by
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective (hom.app d)).1 inferInstance, hSurj d⟩
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact asIso hom

theorem leftMappingSpaceNerveMapFactorIso_hom_ι {B_A B : Type u} [Category.{v} B_A] [Category.{v} B]
    (φ : B_A ⥤ B) [φ.Faithful] (a b : (nerve B_A) _⦋0⦌) :
    (leftMappingSpaceNerveMapFactorIso φ a b).hom ≫ (componentSubcomplex _).ι =
      leftMappingSpaceMap (nerveMap φ) a b := by
  dsimp only [leftMappingSpaceNerveMapFactorIso, asIso_hom]
  exact Subcomplex.lift_ι _ _

/-! ### Level 1 → Level 2: `Map_{Gerb_n(X)}(f_u, g_u) ⊆ Map_{Fun(Δ¹, X)}(f_arr, g_arr)` (Hub `#3662`) -/

/-- The canonical monomorphism `Gerb_n(X) ↪ Fun(Δ¹, X)` (HTT Notation 7.2.2.22). -/
@[expose] def unbandedGerbesIncl (X : SSet.{u + 1}) [X.Quasicategory] (n : ℕ) :
    (unbandedGerbes X n : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (unbandedGerbes X n).ι ≫ (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι

/-- Predicate on `π₀ (leftMappingSpace f_arr g_arr)` cutting out the pullback-square components
(Level 2 of Hub `#3662`). -/
@[expose] def isPullbackSquareComponent {X : SSet.{u + 1}} [X.Quasicategory]
    (f_arr g_arr : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (c : π₀ (leftMappingSpace f_arr g_arr)) : Prop :=
  cartesianMorphisms (arrowEndpoint X 1) (leftMappingSpaceComponentsEquiv f_arr g_arr c)

/-- Characterization of `isPullbackSquareComponent` on any representative edge `s : Edge f_arr g_arr`. -/
theorem isPullbackSquareComponent_iff_of_homMk {X : SSet.{u + 1}} [X.Quasicategory]
    {f_arr g_arr : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (c : π₀ (leftMappingSpace f_arr g_arr)) (s : Edge f_arr g_arr)
    (hs : homMk s = leftMappingSpaceComponentsEquiv f_arr g_arr c) :
    isPullbackSquareComponent f_arr g_arr c ↔
      IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm s.edge)) := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  rw [isPullbackSquareComponent, ← hs, cartesianMorphisms_homMk_iff,
    isCartesianEdge_arrowTarget_iff_isLimitDiagram]

set_option maxHeartbeats 400000 in
/-- **Level 1 → Level 2 comparison (Hub `#3662`):** For any two relative `n`-gerbes
`f_u, g_u : (unbandedGerbes X n) _⦋0⦌`, the inclusion `Gerb_n(X) ↪ Fun(Δ¹, X)` induces an exact
simplicial isomorphism from `leftMappingSpace f_u g_u` onto the pullback-square component summand
of `leftMappingSpace f_arr g_arr`. -/
def leftMappingSpaceUnbandedGerbesIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    leftMappingSpace f_u g_u ≅
      (componentSubcomplex
        (isPullbackSquareComponent
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) : SSet.{u + 1}) := by
  let ι := unbandedGerbesIncl X n
  let f_arr := ι.app (op ⦋0⦌) f_u
  let g_arr := ι.app (op ⦋0⦌) g_u
  let P := isPullbackSquareComponent f_arr g_arr
  let m := leftMappingSpaceMap ι f_u g_u
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : Mono ι := mono_comp _ _
  have hMono_m : Mono m := by
    refine ⟨fun {T} h₁ h₂ hh ↦ ?_⟩
    apply (leftMappingSpaceHomEquiv T f_u g_u).injective
    apply Subtype.ext
    apply (cancel_mono ι).1
    rw [← leftMappingSpaceMap_homEquiv, ← leftMappingSpaceMap_homEquiv, hh]
  let hom : leftMappingSpace f_u g_u ⟶ (componentSubcomplex P : SSet.{u + 1}) :=
    Subcomplex.lift m (by
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ v
      have hv := ConcreteCategory.congr_hom (m.naturality v.op) x
      dsimp only [NatTrans.comp_app, types_comp_apply] at hv
      rw [← hv]
      let u0 := (leftMappingSpace f_u g_u).map v.op x
      let eu : Edge f_u g_u := edgeOfLeftMappingVertex u0
      have : InnerFibration (unbandedGerbesTarget X n) :=
        ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
          (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
      have : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
        quasicategory_of_innerFibration (unbandedGerbesTarget X n)
      have hcomp_eq : leftMappingSpaceComponentsEquiv f_arr g_arr
          (π₀.mk (m.app (op ⦋0⦌) u0)) = homMk (eu.map ι) := by
        rw [← mapπ₀_mk m u0, leftMappingSpaceComponentsEquiv_naturality,
          leftMappingSpaceComponentsEquiv_mk, SSet.mapHomotopyCategory_map_homMk]
      change isPullbackSquareComponent f_arr g_arr (π₀.mk (m.app (op ⦋0⦌) u0))
      rw [isPullbackSquareComponent_iff_of_homMk _ (eu.map ι) hcomp_eq.symm]
      have hmem := (mem_unbandedGerbes_iff hX n eu.edge.val).1 eu.edge.property (𝟙 Δ[1])
      rw [Category.id_comp] at hmem
      have hedge_eq : SSet.yonedaEquiv.symm (eu.map ι).edge =
          SSet.yonedaEquiv.symm eu.edge.val ≫
            (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        dsimp only [ι, unbandedGerbesIncl]
        rw [← Category.assoc]
        rfl
      rwa [hedge_eq])
  have hhom_ι : hom ≫ (componentSubcomplex P).ι = m := Subcomplex.lift_ι _ _
  have hMono_hom : Mono hom := mono_of_mono_fac hhom_ι
  have hSurj : ∀ (d : SimplexCategoryᵒᵖ), Function.Surjective (hom.app d) := by
    rintro ⟨⟨k⟩⟩ ⟨x, hx⟩
    let τ : (Δ[k] : SSet.{u + 1}) ⟶ leftMappingSpace f_arr g_arr := SSet.yonedaEquiv.symm x
    let a := leftMappingSpaceStdSimplexEquiv f_arr g_arr k τ
    have hMemFull : SSet.yonedaEquiv a.val ∈
        (arrowClassFullSubcategory (relativeNGerbeArrows X n)).obj (op ⦋0 + k + 1⦌) := by
      change SSet.yonedaEquiv a.val ∈ (fullSubcategory _ _).obj (op ⦋0 + k + 1⦌)
      rw [mem_fullSubcategory_obj]
      intro v
      let i0 : Fin (0 + k + 1 + 1) := v.toOrderHom 0
      by_cases hi0 : i0.val = 0
      · have hv_eq : v = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌ := by
          ext t; fin_cases t
          change i0.val = ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0).val
          rw [inl'_zero_val]; exact hi0
        have hmap : ((ihom Δ[1]).obj X).map v.op (SSet.yonedaEquiv a.val) = f_arr := by
          rw [hv_eq, ← yonedaEquiv_stdSimplex_map_comp, a.property.1, SSet.yonedaEquiv_const]
        rw [hmap]
        exact (mem_fullSubcategory_obj_zero _ _).1 f_u.val.property
      · let j : Fin (k + 1) := ⟨i0.val - 1, by omega⟩
        have hv_eq : v = SimplexCategory.const ⦋0⦌ ⦋k⦌ j ≫
            AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌ := by
          ext t; fin_cases t
          change i0.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌).toOrderHom j).val
          rw [inr'_val]; dsimp only [j]; omega
        have hmap : ((ihom Δ[1]).obj X).map v.op (SSet.yonedaEquiv a.val) = g_arr := by
          rw [hv_eq, ← yonedaEquiv_stdSimplex_map_comp, stdSimplex.map_comp, Category.assoc,
            a.property.2, SSet.comp_const, SSet.yonedaEquiv_const]
        rw [hmap]
        exact (mem_fullSubcategory_obj_zero _ _).1 g_u.val.property
    have hMemUnb : (⟨SSet.yonedaEquiv a.val, hMemFull⟩ :
        (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋0 + k + 1⦌) ∈
        (unbandedGerbes X n).obj (op ⦋0 + k + 1⦌) := by
      rw [mem_unbandedGerbes_iff hX n]
      intro e1
      have heq_a : SSet.yonedaEquiv.symm
          (⟨SSet.yonedaEquiv a.val, hMemFull⟩ :
            (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋0 + k + 1⦌) ≫
          (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι = a.val := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [heq_a]
      let fe : Fin 2 →o Fin (0 + k + 1 + 1) := stdSimplex.asOrderHom (SSet.yonedaEquiv e1)
      have hstd_eq : ∀ {m₁ m₂ : ℕ} (u₁ u₂ : (Δ[m₁] : SSet.{u + 1}) ⟶ Δ[m₂]),
          (∀ i : Fin (m₁ + 1), (stdSimplex.asOrderHom (SSet.yonedaEquiv u₁) i).val =
            (stdSimplex.asOrderHom (SSet.yonedaEquiv u₂) i).val) → u₁ = u₂ := by
        intro m₁ m₂ u₁ u₂ hu
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        exact Fin.ext (hu i)
      by_cases h0 : (fe 0).val = 0
      · by_cases h1 : (fe 1).val = 0
        · have he1 : e1 = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
              (Δ[1] : SSet.{u + 1}) ⟶ Δ[0]) ≫
              stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌) := by
            apply hstd_eq
            intro i; fin_cases i
            · change (fe 0).val = ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0).val
              rw [inl'_zero_val]; exact h0
            · change (fe 1).val = ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0).val
              rw [inl'_zero_val]; exact h1
          rw [he1, Category.assoc, a.property.1, SSet.comp_const,
            ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          exact isPCartesianEdge_const (arrowEndpoint X 1) f_arr
        · let j1 : Fin (k + 1) := ⟨(fe 1).val - 1, by omega⟩
          let dj : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ j1
          have he1 : e1 = stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) dj) := by
            apply hstd_eq
            intro i; fin_cases i
            · change (fe 0).val =
                ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) dj).toOrderHom 0).val
              rw [tensorHomOf_zero_val]; exact h0
            · change (fe 1).val =
                ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) dj).toOrderHom 1).val
              rw [tensorHomOf_one_val]
              change (fe 1).val = 1 + j1.val
              dsimp only [j1]; omega
          rw [he1, ← leftMappingSpaceStdSimplexEquiv_naturality f_arr g_arr dj τ]
          let vj : (leftMappingSpace f_arr g_arr) _⦋0⦌ :=
            (leftMappingSpace f_arr g_arr).map dj.op x
          have hvj_eq : stdSimplex.map dj ≫ τ = SSet.yonedaEquiv.symm vj := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp]
            change (leftMappingSpace f_arr g_arr).map dj.op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = vj
            rw [Equiv.apply_symm_apply]
          rw [hvj_eq]
          have hvj_P : P (π₀.mk vj) := (mem_componentSubcomplex_iff P x dj).1 hx
          have hEdge := (isPullbackSquareComponent_iff_of_homMk (π₀.mk vj)
            (edgeOfLeftMappingVertex vj) (leftMappingSpaceComponentsEquiv_mk vj).symm).1 hvj_P
          have heq_vj : SSet.yonedaEquiv.symm (edgeOfLeftMappingVertex vj).edge =
              (leftMappingSpaceStdSimplexEquiv f_arr g_arr 0 (SSet.yonedaEquiv.symm vj)).val := by
            change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
            rw [Equiv.symm_apply_apply]
          rwa [heq_vj] at hEdge
      · by_cases h1 : (fe 1).val = 0
        · exfalso
          have hmono : (fe 0).val ≤ (fe 1).val := fe.monotone (show (0 : Fin 2) ≤ 1 by decide)
          omega
        · let j0 : Fin (k + 1) := ⟨(fe 0).val - 1, by omega⟩
          let j1 : Fin (k + 1) := ⟨(fe 1).val - 1, by omega⟩
          let d01 : ⦋1⦌ ⟶ ⦋k⦌ :=
            SimplexCategory.mkHom
              { toFun := fun i ↦ if i = 0 then j0 else j1
                monotone' := fun a b hab ↦ by
                  have hmono : (fe a).val ≤ (fe b).val := fe.monotone hab
                  fin_cases a <;> fin_cases b
                  · exact le_rfl
                  · exact Nat.sub_le_sub_right hmono 1
                  · exact absurd hab (by decide)
                  · exact le_rfl }
          have he1 : e1 = stdSimplex.map d01 ≫
              stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌) := by
            apply hstd_eq
            intro i; fin_cases i
            · change (fe 0).val =
                ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌).toOrderHom j0).val
              rw [inr'_val]; dsimp only [j0]; omega
            · change (fe 1).val =
                ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌).toOrderHom j1).val
              rw [inr'_val]; dsimp only [j1]; omega
          rw [he1, Category.assoc, a.property.2, SSet.comp_const,
            ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          exact isPCartesianEdge_const (arrowEndpoint X 1) g_arr
    let aU : (Δ[0 + k + 1] : SSet.{u + 1}) ⟶ (unbandedGerbes X n : SSet.{u + 1}) :=
      SSet.yonedaEquiv.symm ⟨⟨SSet.yonedaEquiv a.val, hMemFull⟩, hMemUnb⟩
    have haU_ι : aU ≫ ι = a.val := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv aU).val.val = SSet.yonedaEquiv a.val
      simp [aU]
    have haU_inl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌) ≫ aU = SSet.const f_u := by
      apply (cancel_mono ι).1
      rw [Category.assoc, haU_ι, a.property.1, SSet.const_comp]
    have haU_inr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌) ≫ aU = SSet.const g_u := by
      apply (cancel_mono ι).1
      rw [Category.assoc, haU_ι, a.property.2, SSet.const_comp]
    let τU : (Δ[k] : SSet.{u + 1}) ⟶ leftMappingSpace f_u g_u :=
      (leftMappingSpaceStdSimplexEquiv f_u g_u k).symm ⟨aU, haU_inl, haU_inr⟩
    refine ⟨SSet.yonedaEquiv τU, ?_⟩
    apply Subtype.ext
    have hEq : τU ≫ m = τ := by
      apply (leftMappingSpaceStdSimplexEquiv f_arr g_arr k).injective
      apply Subtype.ext
      rw [leftMappingSpaceStdSimplexEquiv_val, leftMappingSpaceMap_homEquiv, ← Category.assoc,
        ← leftMappingSpaceStdSimplexEquiv_val, Equiv.apply_symm_apply]
      exact haU_ι
    have hy := congrArg SSet.yonedaEquiv hEq
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy
    exact hy
  have hIsoApp : ∀ d : SimplexCategoryᵒᵖ, IsIso (hom.app d) := fun d ↦ by
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective (hom.app d)).1 inferInstance, hSurj d⟩
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact asIso hom

theorem leftMappingSpaceUnbandedGerbesIso_hom_ι {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    (leftMappingSpaceUnbandedGerbesIso hX n f_u g_u).hom ≫ (componentSubcomplex _).ι =
      leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u := by
  dsimp only [leftMappingSpaceUnbandedGerbesIso, asIso_hom]
  exact Subcomplex.lift_ι _ _

/-! ### Level 2 → Level 3 & Level 1 → Level 3: `Map_{Gerb^A_n(X)}(f_A, g_A)` and `Z''` (Hub `#3662`) -/

/-- Predicate on `π₀ (leftMappingSpace f_u g_u)` cutting out the fixed-band components inside
`Gerb_n(X)` (Level 3 inside Level 2 of Hub `#3662`). -/
@[expose] def isFixedBandComponent {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B)
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    (c : π₀ (leftMappingSpace
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A))) : Prop :=
  mapπ₀ (leftMappingSpaceMap χ
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A) ≫
    eqToHom (congrArg₂ leftMappingSpace
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap φ)) (op ⦋0⦌)) f_A)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap φ)) (op ⦋0⦌)) g_A))) c ∈
    Set.range (mapπ₀ (leftMappingSpaceMap (nerveMap φ)
      ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) g_A)))

/-- **Level 2 → Level 3 comparison (Hub `#3662`):** For any band functor
`χ : Gerb_n(X) ⟶ N(B)` and any faithful functor `φ : B_A ⥤ B` (in particular
`φ = fixedBandForget hX ht A`), the projection `Gerb^A_n(X) ⟶ Gerb_n(X)` induces an exact
simplicial isomorphism from `leftMappingSpace f_A g_A` onto the fixed-band component summand
of `leftMappingSpace f_u g_u`. -/
def leftMappingSpaceBandedGerbesOverUnbandedIso {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌) :
    leftMappingSpace f_A g_A ≅
      (componentSubcomplex (isFixedBandComponent n χ φ f_A g_A) : SSet.{u + 1}) := by
  let a := (pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) f_A
  let b := (pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) g_A
  let h := leftMappingSpaceMap χ
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A) ≫
    eqToHom (congrArg₂ leftMappingSpace
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap φ)) (op ⦋0⦌)) f_A)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap φ)) (op ⦋0⦌)) g_A))
  let hpb₁ := isPullback_leftMappingSpace (IsPullback.of_hasPullback χ (nerveMap φ)) f_A g_A
  let eNerve := leftMappingSpaceNerveMapFactorIso φ a b
  let hpb₂ := isPullback_componentSubcomplexMap h
    (fun c ↦ c ∈ Set.range (mapπ₀ (leftMappingSpaceMap (nerveMap φ) a b)))
  have hpb₁' : IsPullback
      (leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A)
      (leftMappingSpaceMap (pullback.snd χ (nerveMap φ)) f_A g_A ≫ eNerve.hom)
      h (componentSubcomplex _).ι := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux'
        (PullbackCone.mk _ _ (by
          rw [Category.assoc, leftMappingSpaceNerveMapFactorIso_hom_ι]
          exact hpb₁.w))
        fun s ↦ ?_)
    refine ⟨hpb₁.lift s.fst (s.snd ≫ eNerve.inv) (by
        calc s.fst ≫ h
            = s.snd ≫ (componentSubcomplex _).ι := s.condition
          _ = s.snd ≫ (eNerve.inv ≫ eNerve.hom) ≫ (componentSubcomplex _).ι := by
                rw [Iso.inv_hom_id, Category.id_comp]
          _ = (s.snd ≫ eNerve.inv) ≫ leftMappingSpaceMap (nerveMap φ) a b := by
                rw [Category.assoc, Category.assoc, leftMappingSpaceNerveMapFactorIso_hom_ι]),
      hpb₁.lift_fst _ _ _,
      by
        dsimp only [PullbackCone.mk_snd]
        rw [← Category.assoc, hpb₁.lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id],
      fun {m} hm₁ hm₂ ↦ by
        dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm₁ hm₂
        exact hpb₁.hom_ext (hm₁.trans (hpb₁.lift_fst _ _ _).symm) (by
          rw [hpb₁.lift_snd]
          apply (cancel_mono eNerve.hom).1
          rw [Category.assoc, Category.assoc s.snd, Iso.inv_hom_id, Category.comp_id]
          exact hm₂)⟩
  exact hpb₁'.isoIsPullback _ _ hpb₂

theorem leftMappingSpaceBandedGerbesOverUnbandedIso_hom_ι {X : SSet.{u + 1}} [X.Quasicategory]
    (n : ℕ) {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌) :
    (leftMappingSpaceBandedGerbesOverUnbandedIso n χ φ f_A g_A).hom ≫ (componentSubcomplex _).ι =
      leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The `1`-functor `hA ⥤ B` associated to a simplicial map `χ : A ⟶ nerve B` via
`SSet.Truncated.HomotopyCategory.descOfTruncation`. -/
@[expose] def functorOfMapToNerve {A : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u + 1} B]
    (χ : A ⟶ nerve B) : A.HomotopyCategory ⥤ B :=
  SSet.Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map χ)

theorem functorOfMapToNerve_obj_mk {A : SSet.{u + 1}} {B : Type (u + 1)} [Category.{u + 1} B]
    (χ : A ⟶ nerve B) (u : A _⦋0⦌) :
    (functorOfMapToNerve χ).obj (HomotopyCategory.mk u) = (χ.app (op ⦋0⦌) u).obj 0 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Explicit identity-band criterion for `φ = Over.forget c` (`Band_A(X) ⥤ Band(X)`):**
a component `c` of `leftMappingSpace f_u g_u` belongs to `isFixedBandComponent` if and only if
the homotopy class `χ(c)` commutes with the fixed bandings `φ_f` and `φ_g` in `B`:
`χ(c) ≫ φ_g = φ_f`. -/
theorem isFixedBandComponent_over_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback n χ (Over.forget c₀)) _⦋0⦌)
    (c : π₀ (leftMappingSpace
      ((pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A))) :
    letI : InnerFibration (unbandedGerbesTarget X n) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
    letI : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X n)
    let f_band : Over c₀ := ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A).obj 0
    let g_band : Over c₀ := ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A).obj 0
    let hfEq : (functorOfMapToNerve χ).obj
        (HomotopyCategory.mk ((pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A)) =
        f_band.left :=
      congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
          f_A)
    let hgEq : (functorOfMapToNerve χ).obj
        (HomotopyCategory.mk ((pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A)) =
        g_band.left :=
      congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
          g_A)
    isFixedBandComponent n χ (Over.forget c₀) f_A g_A c ↔
      eqToHom hfEq.symm ≫
          (functorOfMapToNerve χ).map (leftMappingSpaceComponentsEquiv _ _ c) ≫
          eqToHom hgEq ≫ g_band.hom = f_band.hom := by
  let : InnerFibration (unbandedGerbesTarget X n) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
  let : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X n)
  let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
  let a := (pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
  let b := (pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
  let f_band : Over c₀ := a.obj 0
  let g_band : Over c₀ := b.obj 0
  let hfa : χ.app (op ⦋0⦌) f_u = (nerveMap (Over.forget c₀)).app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
      f_A
  let hgb : χ.app (op ⦋0⦌) g_u = (nerveMap (Over.forget c₀)).app (op ⦋0⦌) b :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌))
      g_A
  let hfEq : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f_u) = f_band.left :=
    congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0) hfa
  let hgEq : (functorOfMapToNerve χ).obj (HomotopyCategory.mk g_u) = g_band.left :=
    congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0) hgb
  let eqL : leftMappingSpace (χ.app (op ⦋0⦌) f_u) (χ.app (op ⦋0⦌) g_u) =
      leftMappingSpace ((nerveMap (Over.forget c₀)).app (op ⦋0⦌) a)
        ((nerveMap (Over.forget c₀)).app (op ⦋0⦌) b) := congrArg₂ leftMappingSpace hfa hgb
  let eB := leftMappingSpaceComponentsEquiv ((nerveMap (Over.forget c₀)).app (op ⦋0⦌) a)
    ((nerveMap (Over.forget c₀)).app (op ⦋0⦌) b)
  let eA := leftMappingSpaceComponentsEquiv a b
  let F_B : (nerve B).HomotopyCategory ⥤ B := functorOfMapToNerve (𝟙 (nerve B))
  let F_A : (nerve (Over c₀)).HomotopyCategory ⥤ Over c₀ := functorOfMapToNerve (𝟙 (nerve (Over c₀)))
  have hFB_homMk : ∀ {x y : (nerve B) _⦋0⦌} (e : Edge x y),
      F_B.map (homMk e) = nerve.homEquiv e := fun e ↦
    SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  have hFA_homMk : ∀ {x y : (nerve (Over c₀)) _⦋0⦌} (e : Edge x y),
      F_A.map (homMk e) = nerve.homEquiv e := fun e ↦
    SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  have hFχ_homMk : ∀ {x y : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
      (functorOfMapToNerve χ).map (homMk e) = nerve.homEquiv (e.map χ) := fun e ↦
    SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  have hFB_inj : ∀ {x y : (nerve B) _⦋0⦌} (α₁ α₂ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y),
      F_B.map α₁ = F_B.map α₂ → α₁ = α₂ := by
    intro x y α₁ α₂ h
    obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom α₁
    obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom α₂
    rw [hFB_homMk, hFB_homMk] at h
    exact congrArg homMk (nerve.homEquiv.injective h)
  have hmem_iff : mapπ₀ (leftMappingSpaceMap χ f_u g_u ≫ eqToHom eqL) c ∈
        Set.range (mapπ₀ (leftMappingSpaceMap (nerveMap (Over.forget c₀)) a b)) ↔
      ∃ α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b,
        (SSet.mapHomotopyCategory (nerveMap (Over.forget c₀))).map α =
          eB (mapπ₀ (leftMappingSpaceMap χ f_u g_u ≫ eqToHom eqL) c) := by
    constructor
    · rintro ⟨cA, hcA⟩
      refine ⟨eA cA, ?_⟩
      rw [← leftMappingSpaceComponentsEquiv_naturality, hcA]
    · rintro ⟨α, hα⟩
      refine ⟨eA.symm α, eB.injective ?_⟩
      rw [leftMappingSpaceComponentsEquiv_naturality, eA.apply_symm_apply, hα]
  rw [isFixedBandComponent, hmem_iff]
  have hEqB : F_B.map (eB (mapπ₀ (leftMappingSpaceMap χ f_u g_u ≫ eqToHom eqL) c)) =
      eqToHom hfEq.symm ≫
        (functorOfMapToNerve χ).map (leftMappingSpaceComponentsEquiv f_u g_u c) ≫
        eqToHom hgEq := by
    have htr : ∀ {x₁ x₂ y₁ y₂ : (nerve B) _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (d : π₀ (leftMappingSpace x₁ y₁)),
        F_B.map (leftMappingSpaceComponentsEquiv x₂ y₂ (mapπ₀ (eqToHom (congrArg₂ leftMappingSpace hx hy)) d)) =
          eqToHom (congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0) hx.symm) ≫
            F_B.map (leftMappingSpaceComponentsEquiv x₁ y₁ d) ≫
            eqToHom (congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0) hy) := by
      rintro x₁ x₂ y₁ y₂ rfl rfl d
      simp
    rw [mapπ₀_comp_apply, htr hfa hgb, leftMappingSpaceComponentsEquiv_naturality]
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    rw [leftMappingSpaceComponentsEquiv_mk, SSet.mapHomotopyCategory_map_homMk,
      hFB_homMk, hFχ_homMk]
  have hFB_comm : ∀ α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b,
      F_B.map ((SSet.mapHomotopyCategory (nerveMap (Over.forget c₀))).map α) =
        (Over.forget c₀).map (F_A.map α) := fun α ↦ by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom α
    rw [SSet.mapHomotopyCategory_map_homMk, hFB_homMk, hFA_homMk]
    simp [nerve.homEquiv]
    rfl
  constructor
  · rintro ⟨α, hα⟩
    have h1 := congrArg F_B.map hα
    rw [hFB_comm, hEqB] at h1
    have hw := Over.w (F_A.map α)
    change (Over.forget c₀).map (F_A.map α) ≫ g_band.hom = f_band.hom at hw
    rw [← hw, h1, Category.assoc, Category.assoc]
  · intro hcomm
    let ψ : f_band ⟶ g_band := CategoryTheory.Over.homMk
      (eqToHom hfEq.symm ≫
        (functorOfMapToNerve χ).map (leftMappingSpaceComponentsEquiv f_u g_u c) ≫
        eqToHom hgEq)
      (by simpa only [Category.assoc] using hcomm)
    let eψ : Edge a b := nerve.homEquiv.symm ψ
    refine ⟨homMk eψ, hFB_inj _ _ ?_⟩
    rw [hFB_comm, hFA_homMk, Equiv.apply_symm_apply, hEqB]
    rfl

/-- Composite inclusion `Gerb^A_n(X) ⟶ Gerb_n(X) ↪ Fun(Δ¹, X)`. -/
@[expose] def bandedGerbesIncl {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) :
    bandedGerbesPullback n χ φ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  pullback.fst χ (nerveMap φ) ≫ unbandedGerbesIncl X n

/-- Predicate on `π₀ (leftMappingSpace f_arr g_arr)` cutting out the Level 3 (banded pullback
square) components inside the Level 1 ambient mapping space `Map_{Fun(Δ¹, X)}(f_arr, g_arr)`
(Hub `#3662`). -/
@[expose] def isBandedPullbackSquareComponent {X : SSet.{u + 1}} [X.Quasicategory] (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B)
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    (c : π₀ (leftMappingSpace
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A))) : Prop :=
  ∃ c_u : π₀ (leftMappingSpace
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A)),
    mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A)) c_u = c ∧
    isFixedBandComponent n χ φ f_A g_A c_u

/-- **Level 1 → Level 3 comparison (Hub `#3662`):** The composite inclusion
`Gerb^A_n(X) ⟶ Gerb_n(X) ↪ Fun(Δ¹, X)` induces an exact simplicial isomorphism from
`leftMappingSpace f_A g_A` onto the banded pullback-square component summand inside
`leftMappingSpace f_arr g_arr`. -/
def leftMappingSpaceBandedGerbesOverArrowIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌) :
    leftMappingSpace f_A g_A ≅
      (componentSubcomplex (isBandedPullbackSquareComponent n χ φ f_A g_A) : SSet.{u + 1}) := by
  let f_u := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A
  let f_arr := (bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A
  let g_arr := (bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A
  let P_A := isBandedPullbackSquareComponent n χ φ f_A g_A
  let P_u := isFixedBandComponent n χ φ f_A g_A
  let e1 := leftMappingSpaceBandedGerbesOverUnbandedIso n χ φ f_A g_A
  let e2 := leftMappingSpaceUnbandedGerbesIso hX n f_u g_u
  let m := leftMappingSpaceMap (bandedGerbesIncl n χ φ) f_A g_A
  have hm_fac : m = e1.hom ≫ (componentSubcomplex P_u).ι ≫ e2.hom ≫ (componentSubcomplex _).ι := by
    rw [leftMappingSpaceUnbandedGerbesIso_hom_ι, ← Category.assoc e1.hom,
      leftMappingSpaceBandedGerbesOverUnbandedIso_hom_ι, ← leftMappingSpaceMap_comp]
    rfl
  have hMono_m : Mono m := by
    refine ⟨fun {T} h₁ h₂ hh ↦ ?_⟩
    rw [hm_fac] at hh
    have hh' : ((((h₁ ≫ e1.hom) ≫ (componentSubcomplex P_u).ι) ≫ e2.hom) ≫
        (componentSubcomplex (isPullbackSquareComponent
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u))).ι) =
        ((((h₂ ≫ e1.hom) ≫ (componentSubcomplex P_u).ι) ≫ e2.hom) ≫
        (componentSubcomplex (isPullbackSquareComponent
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
          ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u))).ι) := by
      dsimp only [bandedGerbesIncl, f_u, g_u] at hh ⊢
      simpa only [Category.assoc] using hh
    exact (cancel_mono e1.hom).1 ((cancel_mono (componentSubcomplex P_u).ι).1
      ((cancel_mono e2.hom).1 ((cancel_mono (componentSubcomplex _).ι).1 hh')))
  let hom : leftMappingSpace f_A g_A ⟶ (componentSubcomplex P_A : SSet.{u + 1}) :=
    Subcomplex.lift m (by
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ v
      have hv := ConcreteCategory.congr_hom (m.naturality v.op) x
      change m.app (op ⦋0⦌) ((leftMappingSpace f_A g_A).map v.op x) =
        (leftMappingSpace f_arr g_arr).map v.op (m.app (op ⦋k⦌) x) at hv
      change P_A (π₀.mk ((leftMappingSpace f_arr g_arr).map v.op (m.app (op ⦋k⦌) x)))
      rw [← hv]
      let u0 := (leftMappingSpace f_A g_A).map v.op x
      let c_u := mapπ₀ (leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A) (π₀.mk u0)
      refine ⟨c_u, ?_, ?_⟩
      · rw [← mapπ₀_comp_apply, ← leftMappingSpaceMap_comp, mapπ₀_mk]
        rfl
      · have hmem := (e1.hom.app (op ⦋0⦌) u0).property
        have heq := ConcreteCategory.congr_hom
          (NatTrans.congr_app (leftMappingSpaceBandedGerbesOverUnbandedIso_hom_ι n χ φ f_A g_A)
            (op ⦋0⦌)) u0
        change (e1.hom.app (op ⦋0⦌) u0).val =
          (leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A).app (op ⦋0⦌) u0 at heq
        dsimp only [c_u]
        rw [mapπ₀_mk, ← heq]
        exact (mem_componentSubcomplex_obj_zero P_u _).1 hmem)
  have hhom_ι : hom ≫ (componentSubcomplex P_A).ι = m := Subcomplex.lift_ι _ _
  have hMono_hom : Mono hom := mono_of_mono_fac hhom_ι
  have hSurj : ∀ (d : SimplexCategoryᵒᵖ), Function.Surjective (hom.app d) := by
    rintro ⟨⟨k⟩⟩ ⟨x, hx⟩
    have hx_P : P_A (π₀.mk ((leftMappingSpace f_arr g_arr).map
        (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x)) :=
      (mem_componentSubcomplex_iff P_A x (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0)).1 hx
    obtain ⟨c_u, hc_u, hfix⟩ := hx_P
    have hx_pb : x ∈ (componentSubcomplex (isPullbackSquareComponent f_arr g_arr)).obj (op ⦋k⦌) := by
      rw [mem_componentSubcomplex_iff _ x (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0), ← hc_u]
      obtain ⟨v_u, rfl⟩ := π₀.mk_surjective c_u
      have heq := ConcreteCategory.congr_hom
        (NatTrans.congr_app (leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u) (op ⦋0⦌)) v_u
      change (e2.hom.app (op ⦋0⦌) v_u).val =
        (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋0⦌) v_u at heq
      rw [mapπ₀_mk, ← heq]
      exact (mem_componentSubcomplex_obj_zero _ _).1 (e2.hom.app (op ⦋0⦌) v_u).property
    let y : (leftMappingSpace f_u g_u) _⦋k⦌ := e2.inv.app (op ⦋k⦌) ⟨x, hx_pb⟩
    have hy_map : (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋k⦌) y = x := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u) (op ⦋k⦌)) y
      change (e2.hom.app (op ⦋k⦌) (e2.inv.app (op ⦋k⦌) ⟨x, hx_pb⟩)).val = _ at h1
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app e2.inv_hom_id (op ⦋k⦌)) ⟨x, hx_pb⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
    have hy_P : y ∈ (componentSubcomplex P_u).obj (op ⦋k⦌) := by
      rw [mem_componentSubcomplex_iff P_u y (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0)]
      have hmap0 : mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u)
          (π₀.mk ((leftMappingSpace f_u g_u).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op y)) =
          mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u) c_u := by
        rw [hc_u, mapπ₀_mk]
        have hnat := ConcreteCategory.congr_hom
          ((leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).naturality
            (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op) y
        change (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋0⦌)
            ((leftMappingSpace f_u g_u).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op y) =
          (leftMappingSpace f_arr g_arr).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op
            ((leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋k⦌) y) at hnat
        rw [hnat, hy_map]
        rfl
      have hinj : Function.Injective
          (mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u)) := by
        intro c₁ c₂ hEq
        rw [← leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u,
          mapπ₀_comp_apply, mapπ₀_comp_apply] at hEq
        have h1 := LeanFormalizations.Quasicategories.componentSubcomplex_mapπ₀_injective _ hEq
        have h2 := congrArg (mapπ₀ e2.inv) h1
        rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, e2.hom_inv_id] at h2
        simpa only [mapπ₀_id_apply] using h2
      rw [hinj hmap0]
      exact hfix
    let z : (leftMappingSpace f_A g_A) _⦋k⦌ := e1.inv.app (op ⦋k⦌) ⟨y, hy_P⟩
    refine ⟨z, Subtype.ext ?_⟩
    have hz1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (leftMappingSpaceBandedGerbesOverUnbandedIso_hom_ι n χ φ f_A g_A)
        (op ⦋k⦌)) z
    have hz2 := ConcreteCategory.congr_hom (NatTrans.congr_app e1.inv_hom_id (op ⦋k⦌)) ⟨y, hy_P⟩
    have hz_y : (leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A).app (op ⦋k⦌) z = y :=
      hz1.symm.trans (congrArg Subtype.val hz2)
    have hcomp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (leftMappingSpaceMap_comp (pullback.fst χ (nerveMap φ))
        (unbandedGerbesIncl X n) f_A g_A) (op ⦋k⦌)) z
    change m.app (op ⦋k⦌) z = x
    exact hcomp.trans (by
      change (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋k⦌)
        ((leftMappingSpaceMap (pullback.fst χ (nerveMap φ)) f_A g_A).app (op ⦋k⦌) z) = x
      rw [hz_y, hy_map])
  have : ∀ d : SimplexCategoryᵒᵖ, IsIso (hom.app d) := fun d ↦ by
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective (hom.app d)).1 inferInstance, hSurj d⟩
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact asIso hom

theorem leftMappingSpaceBandedGerbesOverArrowIso_hom_ι {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌) :
    (leftMappingSpaceBandedGerbesOverArrowIso hX n χ φ f_A g_A).hom ≫ (componentSubcomplex _).ι =
      leftMappingSpaceMap (bandedGerbesIncl n χ φ) f_A g_A := by
  dsimp only [leftMappingSpaceBandedGerbesOverArrowIso, asIso_hom]
  exact Subcomplex.lift_ι _ _

/-- **Trivial-Kan-fibration pullback to `Z''` (Hub `#3662` & parallel-worker interface):**
Given any trivial Kan fibration `q : Z' ⟶ leftMappingSpace f_arr g_arr` (such as the canonical
comparison from the arrow slice `Z' = Fun(Δ¹, X)_{α/} ×_{Fun(Δ¹, X)} {g}`), the pulled-back
identity-band summand `Z'' ⊆ Z'` satisfies `IsComponentSummand Z''` and carries a trivial Kan
fibration `Z'' ⟶ leftMappingSpace f_A g_A` (hence a simplicial homotopy equivalence) commuting
with `q` and `leftMappingSpaceMap (bandedGerbesIncl n χ φ) f_A g_A`. -/
def bandedGerbesMappingSummandComparison {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    {Z' : SSet.{u + 1}} (q : Z' ⟶ leftMappingSpace
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A)) :
    (componentSubcomplex (fun c : π₀ Z' ↦
      isBandedPullbackSquareComponent n χ φ f_A g_A (mapπ₀ q c)) : SSet.{u + 1}) ⟶
      leftMappingSpace f_A g_A :=
  componentSubcomplexMap q
      (fun c : π₀ Z' ↦ isBandedPullbackSquareComponent n χ φ f_A g_A (mapπ₀ q c))
      (isBandedPullbackSquareComponent n χ φ f_A g_A) (fun _ hc ↦ hc) ≫
    (leftMappingSpaceBandedGerbesOverArrowIso hX n χ φ f_A g_A).inv

theorem bandedGerbesMappingSummandComparison_comm {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    {Z' : SSet.{u + 1}} (q : Z' ⟶ leftMappingSpace
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A)) :
    bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q ≫
        leftMappingSpaceMap (bandedGerbesIncl n χ φ) f_A g_A =
      (componentSubcomplex (fun c : π₀ Z' ↦
        isBandedPullbackSquareComponent n χ φ f_A g_A (mapπ₀ q c))).ι ≫ q := by
  dsimp only [bandedGerbesMappingSummandComparison]
  rw [Category.assoc, ← leftMappingSpaceBandedGerbesOverArrowIso_hom_ι hX n χ φ f_A g_A,
    ← Category.assoc _ (leftMappingSpaceBandedGerbesOverArrowIso hX n χ φ f_A g_A).hom,
    Iso.inv_hom_id, Category.id_comp, componentSubcomplexMap_ι]

theorem trivialKanFibrations_bandedGerbesMappingSummandComparison {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    {Z' : SSet.{u + 1}} (q : Z' ⟶ leftMappingSpace
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A))
    (hq : trivialKanFibrations q) :
    trivialKanFibrations (bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q) := by
  dsimp only [bandedGerbesMappingSummandComparison]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_componentSubcomplexMap_of_trivialKanFibrations q hq _)
    (trivialKanFibrations.of_isIso _)

theorem hasSimplicialHomotopyInverse_bandedGerbesMappingSummandComparison {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B) [φ.Faithful]
    (f_A g_A : (bandedGerbesPullback n χ φ) _⦋0⦌)
    {Z' : SSet.{u + 1}} (q : Z' ⟶ leftMappingSpace
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A))
    (hq : trivialKanFibrations q) :
    HasSimplicialHomotopyInverse (bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q) := by
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := inferInstance
  have : (leftMappingSpace ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ φ).app (op ⦋0⦌) g_A)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hq_rlp : (monomorphisms SSet.{u + 1}).rlp q := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hq
  have : Fibration q :=
    (HomotopicalAlgebra.fibration_iff q).2 fun _ _ i hi ↦
      hq_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : Z'.KanComplex := isFibrant_of_fibration q
  have : (componentSubcomplex (fun c : π₀ Z' ↦
      isBandedPullbackSquareComponent n χ φ f_A g_A (mapπ₀ q c)) : SSet.{u + 1}).KanComplex :=
    componentSubcomplex_kanComplex _
  have : (componentSubcomplex
      (isBandedPullbackSquareComponent n χ φ f_A g_A) : SSet.{u + 1}).KanComplex :=
    componentSubcomplex_kanComplex _
  have : (leftMappingSpace f_A g_A).KanComplex :=
    isFibrant_of_fibration (leftMappingSpaceBandedGerbesOverArrowIso hX n χ φ f_A g_A).hom
  have htriv_rlp : (monomorphisms SSet.{u + 1}).rlp
      (bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q) := by
    have htriv := trivialKanFibrations_bandedGerbesMappingSummandComparison hX n χ φ f_A g_A q hq
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv_rlp

end ThreeLevelMappingSpaces

end

end HigherToposTheory.RelativeBandFunctor
