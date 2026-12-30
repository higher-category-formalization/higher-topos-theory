module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter7.CellLikeToposFibres
public import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter7.CellLikeToposFibres

/-!
# Cell-like proper morphisms via slice shape equivalences (Toward HTT Remark 7.3.6.7)

This module formalizes the slice geometric morphisms, the forward direction, the exact
constant-sheaf unit criterion, the colimit-generator reduction, and the enough-points and
topological-space biconditionals of
[HTT Remark 7.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801)
(April 9, 2017 IAS edition, printed p. 783, PDF p. 801):

> A proper geometric morphism `p_* : X ⟶ Y` is cell-like if and only if, for each object
> `U ∈ Y`, the associated geometric morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence
> (and, in fact, it is necessary to check this only on a collection of objects `U ∈ Y` which
> generates `Y` under colimits).

## Main results

1. **Associated slice geometric morphisms** (all ∞-topoi):
   - `sliceInverseImage p U` (`pointSliceMap p.inverseImage U`), preserving small colimits
     (`preservesSmallColimits_sliceInverseImage`) and finite limits
     (`isLeftExact_sliceInverseImage`).
   - `sliceGeometricMorphism p U : GeometricMorphism (sliceOver (p^* U)) (sliceOver U)`.
   - `isFullyFaithful_sliceInverseImage_of_isFullyFaithful`: full faithfulness of `p^*` passes to
     every slice `p_U^*`.
   - `sliceBaseChangeMate` and `isIso_sliceBaseChangeMate`: for slice geometric morphisms
     `π_U : Y_{/U} ⟶ Y` and `π_{p^* U} : X_{/p^* U} ⟶ X`, the canonical homotopy mate
     `p_U^* (π_U^* F) ⟶ π_{p^* U}^* (p^* F)` is an isomorphism at every object `F ∈ hY`.
2. **Forward direction** (all ∞-topoi, no properness needed):
   - `isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful` and
     `isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike`.
3. **Exact slice-shape criterion and colimit-generator reduction** (all ∞-topoi, no properness
   or points needed):
   - `isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit`:
     `p_U` is a shape equivalence iff `q_{U,*} ∘ π_U^*` sends the unit `η_p` at every constant
     sheaf `q^* K` to an isomorphism in `h𝒮`.
   - `isStableUnderSmallColimits_isShapeEquivalence_slice`: the full subcategory of `U ∈ Y` for
     which `p_U` is a shape equivalence is stable under small colimits.
   - `forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant`
     and `forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff`:
     checking slice shape equivalence on a colimit-generating set `A` (`GeneratesUnderSmallColimits`)
     is equivalent to checking it on all objects `U ∈ Y`, and both are equivalent to `η_p` being
     an isomorphism on all constant sheaves `q^* K`.
4. **Biconditionals (`↔`) for proper geometric morphisms**:
   - `hasTrivialShape_fiber_of_forall_isIso_unit_constant`,
     `isToposCellLike_of_forall_isIso_unit_constant_of_hasEnoughPoints`,
     `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits`, and
     `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasEnoughPoints`:
     for `Y` with `HasEnoughPoints Y`, `q : Y ⟶ 𝒮`, and point-pullback existence `hex`
     (matching HTT Proposition 7.3.6.4).
   - `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_t1Space`:
     unconditional (no `hex`, no `q` hypothesis) for `Y = Shv(T)` with `T1Space T` and
     `HasEnoughPoints (Shv(T))`.
   - `isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasCoveringDimLE`:
     unconditional (no `HasEnoughPoints`, no `hex`, no `q`) for any proper geometric morphism
     `p : X ⟶ Shv(T)` into sheaves on a paracompact Hausdorff space `T` of finite covering
     dimension.

5. **Unconditional forms and base change** (Section 6):
   - `forall_isShapeEquivalence_slice_iff_of_generatesUnderSmallColimits` and
     `isStableUnderSmallColimits_isShapeEquivalence_slice'`: the colimit-generator reduction with no
     auxiliary `q : Y ⟶ 𝒮` (it exists by HTT Proposition 6.3.4.1).
   - `forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant`: all slice shape equivalences
     iff the unit is invertible on all constant sheaves.
   - `forall_isIso_unit_constant_of_isToposFiberProduct` and
     `forall_isShapeEquivalence_slice_of_isToposFiberProduct`: for proper `p`, the hypothesis of the
     remark is stable under base change along any geometric morphism `Y' ⟶ Y` (pullbacks exist in
     `RTop` by HTT Proposition 6.3.4.6).
   - `isToposCellLike_iff_forall_isShapeEquivalence_slice` and
     `isToposCellLike_iff_forall_mem_isShapeEquivalence_slice`: the remark as printed for every
     base with enough points, with no further hypothesis.
   - `isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative`: the converse for
     every base `Y` admitting a jointly conservative family of geometric morphisms from ∞-topoi with
     enough points.
   - `isToposCellLike_of_isToposFiberProduct_of_hasEnoughPoints`: the pullback of a cell-like
     morphism to a base with enough points is cell-like (a case of HTT Remark 7.3.6.8).

## Scope relative to printed HTT Remark 7.3.6.7

The forward direction and the colimit-generator reduction hold for arbitrary ∞-topoi. The converse
is proved for every base that is covered, in the sense of jointly conservative inverse images, by
∞-topoi with enough points; in particular for every base with enough points. Such a base is
hypercomplete. The converse for an arbitrary base (for example a non-hypercomplete one) remains
open: the slice condition only says that the unit `F ⟶ p_* p^* F` is invertible on constant sheaves
`F = q^* K` (also after every base change), and without points there is no argument that reduces an
arbitrary sheaf to constant ones. The printed remark gives no proof.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
  TopologicalSpace
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom oppositeUnderJoinSimplexIso
    oppositeUnderJoinSimplexIso_free)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex_map)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikeSliceShapeEquivalence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: The Associated Slice Geometric Morphism -/

section SliceMorphism

variable {X Y : SSet.{u + 1}}

/-- The induced functor `Y_{/U} ⟶ X_{/p^* U}` on slices for a geometric morphism `p : X ⟶ Y`
and an object `U ∈ Y`. -/
@[expose] def sliceInverseImage (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    sliceOver U ⟶ sliceOver (p.inverseImage.app (op ⦋0⦌) U) :=
  pointSliceMap p.inverseImage U

/-- `sliceInverseImage p U` commutes strictly with the slice projections over `p^*`. -/
@[reassoc]
theorem sliceInverseImage_projection (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    sliceInverseImage p U ≫ sliceProj (p.inverseImage.app (op ⦋0⦌) U) =
      sliceProj U ≫ p.inverseImage :=
  pointSliceMap_projection p.inverseImage U

/-- The slice functor `Y_{/U} ⟶ X_{/p^* U}` preserves small colimits. -/
theorem preservesSmallColimits_sliceInverseImage (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌) : PreservesSmallColimits.{u} (sliceInverseImage p U) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  intro K _ c hc
  rw [← isColimitDiagram_comp_simplicialOvercategoryProjection_iff p.sourceTopos.admitsSmallColimits,
    Category.assoc, sliceInverseImage_projection, ← Category.assoc]
  exact p.adjunction.isColimitDiagram_comp _
    ((isColimitDiagram_comp_simplicialOvercategoryProjection_iff
      p.targetTopos.admitsSmallColimits _ c).2 hc)

/-- The slice functor `Y_{/U} ⟶ X_{/p^* U}` is left exact. -/
theorem isLeftExact_sliceInverseImage (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    IsLeftExact (sliceInverseImage p U) := by
  have hY : IsInfinityTopos.{u, u + 1} (sliceOver U) :=
    isInfinityTopos_simplicialOvercategory p.targetTopos U
  have hX : IsInfinityTopos.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) :=
    isInfinityTopos_simplicialOvercategory p.sourceTopos (p.inverseImage.app (op ⦋0⦌) U)
  have : (sliceOver U).Quasicategory := hY.quasicategory_ambient
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory := hX.quasicategory_ambient
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hY.admitsFiniteColimits_op _).2
    fun K _ q hq ↦ isLimitDiagram_comp_pointSliceMap p.inverseImage U hq fun r hr ↦
      p.leftExact.isLimitDiagram_postcomp (finite_rightCone K) hr

/-- The right adjoint `X_{/p^* U} ⟶ Y_{/U}` of `sliceInverseImage p U`. -/
private def slicePushforward (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    sliceOver (p.inverseImage.app (op ⦋0⦌) U) ⟶ sliceOver U :=
  (IsInfinityTopos.exists_rightAdjoint
    (isInfinityTopos_simplicialOvercategory p.targetTopos U)
    (isInfinityTopos_simplicialOvercategory p.sourceTopos (p.inverseImage.app (op ⦋0⦌) U))
    (preservesSmallColimits_sliceInverseImage p U)).choose

private theorem sliceInverseImage_isLeftAdjoint (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (sliceInverseImage p U) (slicePushforward p U) :=
  (IsInfinityTopos.exists_rightAdjoint
    (isInfinityTopos_simplicialOvercategory p.targetTopos U)
    (isInfinityTopos_simplicialOvercategory p.sourceTopos (p.inverseImage.app (op ⦋0⦌) U))
    (preservesSmallColimits_sliceInverseImage p U)).choose_spec

/-- **The associated slice geometric morphism `p_{U,*} : X_{/p^* U} ⟶ Y_{/U}`.**
For any geometric morphism `p : X ⟶ Y` of ∞-topoi and `U ∈ Y`, `sliceInverseImage p U` preserves
small colimits and finite limits, hence is the inverse image of a geometric morphism from
`X_{/p^* U}` to `Y_{/U}`. -/
def sliceGeometricMorphism (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) (sliceOver U) where
  sourceTopos := isInfinityTopos_simplicialOvercategory p.sourceTopos _
  targetTopos := isInfinityTopos_simplicialOvercategory p.targetTopos U
  pushforward := slicePushforward p U
  inverseImage := sliceInverseImage p U
  adjunction := sliceInverseImage_isLeftAdjoint p U
  leftExact := isLeftExact_sliceInverseImage p U

@[simp]
theorem sliceGeometricMorphism_inverseImage (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    (sliceGeometricMorphism p U).inverseImage = sliceInverseImage p U := by
  rfl

/-- If `p^* : Y ⟶ X` is fully faithful, then the induced functor `Y_{/U} ⟶ X_{/p^* U}` on slices
is fully faithful for every object `U ∈ Y`. -/
theorem isFullyFaithful_sliceInverseImage_of_isFullyFaithful
    (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    SimplicialMap.IsFullyFaithful (sliceInverseImage p U) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  rw [sliceInverseImage, pointSliceMap_eq]
  have h1 : SimplicialMap.IsFullyFaithful
      (simplicialOvercategoryPostcomp (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y) p.inverseImage) :=
    isFullyFaithful_simplicialOvercategoryPostcomp _ p.inverseImage hp
  have h2 : SimplicialMap.IsCategoricalEquivalence
      (eqToHom (congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ simplicialOvercategory f)
        (SSet.const_comp U p.inverseImage))) :=
    SimplicialMap.IsCategoricalEquivalence.of_isIso _
  exact (SimplicialMap.postcomp_geometricEquivalence_iff _ _ h2).1.2 h1

/-! ### Section 2: Forward Direction of HTT Remark 7.3.6.7 -/

/-- **Forward direction of HTT Remark 7.3.6.7 (general ∞-topoi, without properness).**
If `p : X ⟶ Y` has fully faithful inverse image `p^*`, then for every object `U ∈ Y` and every
geometric morphism `q_U : Y_{/U} ⟶ 𝒮`, the associated slice geometric morphism
`X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. -/
theorem isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) (U : Y _⦋0⦌)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}) :
    ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  ToposShape.isShapeEquivalence_of_isFullyFaithful (sliceGeometricMorphism p U) q_U
    (isFullyFaithful_sliceInverseImage_of_isFullyFaithful p U hp)

/-- **Forward direction of HTT Remark 7.3.6.7 for cell-like morphisms.**
If `p : X ⟶ Y` is cell-like, then for every object `U ∈ Y` and every `q_U : Y_{/U} ⟶ 𝒮`, the
associated slice geometric morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. -/
theorem isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike IsProperGeometricMorphism p) (U : Y _⦋0⦌)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}) :
    ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful p hp.2 U q_U

/-! ### Section 3: Homotopy Base-Change Isomorphism on Slices -/

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem sliceProj_sliceInverseImage_obj (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌) (a : (sliceOver U).HomotopyCategory) :
    (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).obj
        ((mapHomotopyCategory (sliceInverseImage p U)).obj a) =
      (mapHomotopyCategory p.inverseImage).obj ((mapHomotopyCategory (sliceProj U)).obj a) := by
  have h := congrArg (fun k ↦ (mapHomotopyCategory k).obj a) (sliceInverseImage_projection p U)
  rwa [mapHomotopyCategory_comp_eq, mapHomotopyCategory_comp_eq] at h

private theorem sliceProj_sliceInverseImage_map (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌) {a b : (sliceOver U).HomotopyCategory} (m : a ⟶ b) :
    (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
        ((mapHomotopyCategory (sliceInverseImage p U)).map m) ≫
      eqToHom (sliceProj_sliceInverseImage_obj p U b) =
    eqToHom (sliceProj_sliceInverseImage_obj p U a) ≫
      (mapHomotopyCategory p.inverseImage).map ((mapHomotopyCategory (sliceProj U)).map m) := by
  have hF : mapHomotopyCategory (sliceInverseImage p U) ⋙
      mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) =
    mapHomotopyCategory (sliceProj U) ⋙ mapHomotopyCategory p.inverseImage := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq,
      sliceInverseImage_projection]
  have h := Functor.congr_hom hF m
  dsimp only [Functor.comp_map] at h
  rw [h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The canonical homotopy mate `p_U^* (π_U^* F) ⟶ π_{p^* U}^* (p^* F)` induced by the strict
commutation `p_U^* ≫ π_{p^* U,!} = π_{U,!} ≫ p^*`. -/
def sliceBaseChangeMate (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (F : Y.HomotopyCategory) :
    (mapHomotopyCategory (sliceInverseImage p U)).obj
        ((mapHomotopyCategory π_U.inverseImage).obj F) ⟶
      (mapHomotopyCategory π_pU.inverseImage).obj ((mapHomotopyCategory p.inverseImage).obj F) :=
  adj_pU.homEquiv _ _ <|
    eqToHom (sliceProj_sliceInverseImage_obj p U ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
      (mapHomotopyCategory p.inverseImage).map (adj_U.counit.app F)

private theorem adj_pU_homEquiv_sliceBaseChangeMate (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (F : Y.HomotopyCategory) :
    (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
        (sliceBaseChangeMate p U adj_U adj_pU F) ≫
      adj_pU.counit.app ((mapHomotopyCategory p.inverseImage).obj F) =
    eqToHom (sliceProj_sliceInverseImage_obj p U ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
      (mapHomotopyCategory p.inverseImage).map (adj_U.counit.app F) := by
  dsimp only [sliceBaseChangeMate]
  have h := Adjunction.homEquiv_counit adj_pU
    ((mapHomotopyCategory (sliceInverseImage p U)).obj
      ((mapHomotopyCategory π_U.inverseImage).obj F))
    ((mapHomotopyCategory p.inverseImage).obj F)
    (adj_pU.homEquiv _ _
      (eqToHom (sliceProj_sliceInverseImage_obj p U ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
        (mapHomotopyCategory p.inverseImage).map (adj_U.counit.app F)))
  exact h.symm.trans (Equiv.symm_apply_apply _ _)

private theorem homMk_ofEq {C : SSet.{u}} {a b a' b' : C _⦋0⦌} (e : Edge a b)
    (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext rfl)

private theorem structEdge_pointSliceMap {C D : SSet.{u}} (F : C ⟶ D) (U : C _⦋0⦌)
    (a : (sliceOver U) _⦋0⦌) :
    (structEdge (F.app (op ⦋0⦌) U) ((pointSliceMap F U).app (op ⦋0⦌) a)).edge =
      ((structEdge U a).map F).edge := by
  have h := pointSliceMap_overcategoryArrow (X := C) (U := U) F
  have h1 := arrowVertexEdge_overcategoryArrow ((pointSliceMap F U).app (op ⦋0⦌) a)
  have h2 := arrowVertexEdge_overcategoryArrow a
  have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
  change (overcategoryArrow (SSet.const (F.app (op ⦋0⦌) U))).app (op ⦋0⦌)
      ((pointSliceMap F U).app (op ⦋0⦌) a) =
    ((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) ((overcategoryArrow (SSet.const U)).app (op ⦋0⦌) a)
    at h3
  rw [← h1, h3]
  let v := (overcategoryArrow (SSet.const U)).app (op ⦋0⦌) a
  have h4 : (arrowVertexEdge (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) v)).edge =
      F.app (op ⦋1⦌) (arrowVertexEdge v).edge := by
    change SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) v))) =
      F.app (op ⦋1⦌) (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
            (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          uncurry (SSet.yonedaEquiv.symm v)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ← uncurry_natural_right,
      SSet.yonedaEquiv_symm_comp]
  exact h4.trans (congrArg (F.app (op ⦋1⦌)) h2)

/-- Specialized pullback cancellation when the bottom-right corner `d` is final: in this case
two morphisms into `z` with the same source map are equal in `h(Fun(Δ¹, C))`. -/
private theorem isIso_top_of_counit_squares {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x b y a d : C _⦋0⦌} (hd : IsFinal C d)
    {xa : Edge x a} {xb : Edge x b} {ba : Edge b a} {by_ : Edge b y}
    {xy : Edge x y} {ad : Edge a d} {yd : Edge y d}
    {s_out s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hout : IsSquareWithSides s_out xa xy ad yd) (hsout : IsPullbackSquare s_out)
    (h₂ : IsSquareWithSides s₂ ba by_ ad yd) (hs₂ : IsPullbackSquare s₂)
    (hba : homMk xb ≫ homMk ba = homMk xa) (hby : homMk xb ≫ homMk by_ = homMk xy) :
    IsIso (homMk xb) := by
  have : InnerFibration (arrowEndpoint C 1) := hC.innerFibration
  obtain ⟨s₁, h₁⟩ := exists_square_of_comp_eq xa xb (Edge.id a) ba
    (by rw [HomotopyCategory.homMk_id, Category.comp_id, hba])
  obtain ⟨v, w, F, hF, ⟨rfl, rfl, h₁'⟩, ⟨rfl, hvw1, h₂'⟩, h₃, h₄⟩ := exists_edge_of_sides h₁
  obtain ⟨w', z, G, hG, ⟨-, -, h₅⟩, ⟨rfl, rfl, h₆⟩, h₇, h₈⟩ := exists_edge_of_sides h₂
  obtain ⟨v', z', H, hH, ⟨-, -, h₉⟩, ⟨-, -, h₁₀⟩, h₁₁, h₁₂⟩ := exists_edge_of_sides hout
  obtain rfl := eq_of_evaluatedEdge (h₂'.symm.trans h₅)
  obtain rfl := eq_of_evaluatedEdge (h₁'.symm.trans h₉)
  obtain rfl := eq_of_evaluatedEdge (h₆.symm.trans h₁₀)
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₇
  obtain rfl := Edge.ext h₁₁
  rw [hG, ← isCartesianHom_homMk_iff] at hs₂
  rw [hH, ← isCartesianHom_homMk_iff] at hsout
  have hFG_eq : homMk F ≫ homMk G = homMk H := by
    refine arrowHom_ext_of_isFinal hd ?_
    rw [Functor.map_comp]
    exact hby
  have hF_cart : IsCartesianHom (arrowEndpoint C 1) (homMk F) :=
    hs₂.comp_iff.1 (hFG_eq.symm ▸ hsout)
  have hT_iso : IsIso (targetMap (homMk F)) := by
    have hId : IsIso (homMk (Edge.id ((arrowEndpoint C 1).app (op ⦋0⦌) v))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    exact isIso_homMk_of_edge_eq _ _ h₄ hId
  have := hF_cart.isIso hT_iso
  exact inferInstanceAs (IsIso (sourceMap (homMk F)))

/-- For any geometric morphism `p : X ⟶ Y` and `U ∈ Y`, the canonical homotopy mate
`p_U^* (π_U^* F) ⟶ π_{p^* U}^* (p^* F)` is an isomorphism at every `F ∈ hY`, because `p^*` is
left exact and sends the product pullback square `π_{U,!} π_U^* F ≃ F × U` to a pullback square
in `X`. -/
theorem isIso_sliceBaseChangeMate (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (hπ_pU : IsQuasicategoryLeftAdjoint (sliceProj (p.inverseImage.app (op ⦋0⦌) U))
      π_pU.inverseImage)
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (F : Y.HomotopyCategory) :
    IsIso (sliceBaseChangeMate p U adj_U adj_pU F) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  induction F using HomotopyCategory.rec with | mk F => ?_
  obtain ⟨ηU, hηU⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  obtain ⟨εU, -, hεU⟩ := exists_counit ηU hηU
  obtain ⟨ηpU, hηpU⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_pU
  obtain ⟨εpU, -, hεpU⟩ := exists_counit ηpU hηpU
  obtain ⟨t, ht⟩ := p.targetTopos.connectivityAmbient.exists_isFinal
  have hpt : IsFinal X (p.inverseImage.app (op ⦋0⦌) t) := p.leftExact.isFinal_image ht
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
  obtain ⟨ft, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk F))
  obtain ⟨sY, hsY, hsY_sides⟩ := isPullbackSquare_counit U εU
    p.targetTopos.connectivityAmbient.isCartesianFibration hεU ht F ut ft
  have hsX_out : IsPullbackSquare (sY ≫ p.inverseImage) :=
    p.leftExact.isPullbackSquare_comp sY hsY
  have hsX_out_sides := hsY_sides.comp p.inverseImage
  obtain ⟨sX2, hsX2, hsX2_sides⟩ := isPullbackSquare_counit (p.inverseImage.app (op ⦋0⦌) U) εpU
    p.sourceTopos.connectivityAmbient.isCartesianFibration hεpU hpt
    (p.inverseImage.app (op ⦋0⦌) F) (ut.map p.inverseImage) (ft.map p.inverseImage)
  have hAdjIso {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
      {L : A ⟶ B} {R : B ⟶ A} (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
      (ε : SSet.Homotopy (R ≫ L) (𝟙 B))
      (hε : ∀ (a : A _⦋0⦌) (x : B _⦋0⦌), Function.Bijective
        fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (R.app (op ⦋0⦌) x) ↦
          ((mapHomotopyCategory L).map g ≫ homMk (homEdge ε x) :
            HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
      (x : B _⦋0⦌) :
      ∃ i : HomotopyCategory.mk (R.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (R.app (op ⦋0⦌) x),
        (mapHomotopyCategory L).map i.hom ≫ homMk (homEdge ε x) =
          adj.counit.app (HomotopyCategory.mk x) := by
    obtain ⟨f, hf⟩ := (hε (R.app (op ⦋0⦌) x) x).2 (adj.counit.app (HomotopyCategory.mk x))
    dsimp only at hf
    let g : HomotopyCategory.mk (R.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (R.app (op ⦋0⦌) x) :=
      adj.homEquiv (HomotopyCategory.mk (R.app (op ⦋0⦌) x)) (HomotopyCategory.mk x)
        (homMk (homEdge ε x))
    have hg : (mapHomotopyCategory L).map g ≫ adj.counit.app (HomotopyCategory.mk x) =
        homMk (homEdge ε x) := by
      have h := Adjunction.homEquiv_counit adj
        (HomotopyCategory.mk (R.app (op ⦋0⦌) x)) (HomotopyCategory.mk x) g
      exact h.symm.trans (Equiv.symm_apply_apply _ _)
    have hfg : f ≫ g = 𝟙 _ := by
      apply (adj.homEquiv (HomotopyCategory.mk (R.app (op ⦋0⦌) x))
        (HomotopyCategory.mk x)).symm.injective
      change (mapHomotopyCategory L).map (f ≫ g) ≫ adj.counit.app (HomotopyCategory.mk x) =
        (mapHomotopyCategory L).map (𝟙 (HomotopyCategory.mk (R.app (op ⦋0⦌) x))) ≫
          adj.counit.app (HomotopyCategory.mk x)
      rw [Functor.map_comp, Category.assoc, hg, hf, CategoryTheory.Functor.map_id, Category.id_comp]
    have hgf : g ≫ f = 𝟙 _ := by
      apply (hε (R.app (op ⦋0⦌) x) x).1
      change (mapHomotopyCategory L).map (g ≫ f) ≫ homMk (homEdge ε x) =
        (mapHomotopyCategory L).map (𝟙 (HomotopyCategory.mk (R.app (op ⦋0⦌) x))) ≫
          homMk (homEdge ε x)
      rw [Functor.map_comp, Category.assoc, hf, hg, CategoryTheory.Functor.map_id,
        Category.id_comp]
    exact ⟨⟨f, g, hfg, hgf⟩, hf⟩
  obtain ⟨iU, hiU⟩ := hAdjIso adj_U εU hεU F
  obtain ⟨ipU, hipU⟩ := hAdjIso adj_pU εpU hεpU (p.inverseImage.app (op ⦋0⦌) F)
  let aY := π_U.inverseImage.app (op ⦋0⦌) F
  let aX := (sliceInverseImage p U).app (op ⦋0⦌) aY
  let bX := π_pU.inverseImage.app (op ⦋0⦌) (p.inverseImage.app (op ⦋0⦌) F)
  let θ := sliceBaseChangeMate p U adj_U adj_pU (HomotopyCategory.mk F)
  let θ₀ : HomotopyCategory.mk aX ⟶ HomotopyCategory.mk bX :=
    (mapHomotopyCategory (sliceInverseImage p U)).map iU.inv ≫ θ ≫ ipU.hom
  have hθ₀_counit :
      (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map θ₀ ≫
        homMk (homEdge εpU (p.inverseImage.app (op ⦋0⦌) F)) =
      eqToHom (sliceProj_sliceInverseImage_obj p U (HomotopyCategory.mk aY)) ≫
        (mapHomotopyCategory p.inverseImage).map (homMk (homEdge εU F)) := by
    have hStep1 :
        (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map θ₀ ≫
          homMk (homEdge εpU (p.inverseImage.app (op ⦋0⦌) F)) =
        (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
            ((mapHomotopyCategory (sliceInverseImage p U)).map iU.inv) ≫
          ((mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
              (sliceBaseChangeMate p U adj_U adj_pU (HomotopyCategory.mk F)) ≫
            adj_pU.counit.app ((mapHomotopyCategory p.inverseImage).obj (HomotopyCategory.mk F))) := by
      dsimp only [θ₀, θ]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hipU)
    have hStep2 :
        (mapHomotopyCategory (sliceProj U)).map iU.inv ≫ adj_U.counit.app (HomotopyCategory.mk F) =
          homMk (homEdge εU F) := by
      rw [← hiU, ← Category.assoc, ← Functor.map_comp, iU.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hStep1, adj_pU_homEquiv_sliceBaseChangeMate, ← Category.assoc,
      sliceProj_sliceInverseImage_map p U iU.inv, Category.assoc,
      ← Functor.map_comp, hStep2]
  obtain ⟨eθ, heθ⟩ := exists_homMk_eq θ₀
  have heθ_proj_eq :
      homMk (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U))) =
      (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map θ₀ := by
    rw [← heθ]; rfl
  have hsrc : (sliceProj (p.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌) aX =
      p.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) aY) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sliceInverseImage_projection p U) (op ⦋0⦌)) aY
  let xb : Edge (p.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) aY))
      ((sliceProj (p.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌) bX) :=
    (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).ofEq hsrc rfl
  have hxb_eq : homMk xb = eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
      homMk (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U))) := by
    rw [homMk_ofEq, eqToHom_refl, Category.comp_id]
  have hba : homMk xb ≫ homMk (structEdge (p.inverseImage.app (op ⦋0⦌) U) bX) =
      homMk ((structEdge U aY).map p.inverseImage) := by
    rw [hxb_eq, Category.assoc, overEdge_comp_homMk]
    have hs := structEdge_pointSliceMap p.inverseImage U aY
    have hEdgeEq : ((structEdge (p.inverseImage.app (op ⦋0⦌) U) aX).ofEq hsrc rfl) =
        (structEdge U aY).map p.inverseImage := Edge.ext hs
    rw [← hEdgeEq, homMk_ofEq, eqToHom_refl, Category.comp_id]
  have hby : homMk xb ≫ homMk (homEdge εpU (p.inverseImage.app (op ⦋0⦌) F)) =
      homMk ((homEdge εU F).map p.inverseImage) := by
    rw [hxb_eq, Category.assoc]
    have hstep : homMk (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U))) ≫
        homMk (homEdge εpU (p.inverseImage.app (op ⦋0⦌) F)) =
        eqToHom (sliceProj_sliceInverseImage_obj p U (HomotopyCategory.mk aY)) ≫
          (mapHomotopyCategory p.inverseImage).map (homMk (homEdge εU F)) := by
      have h' : homMk (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U))) =
          (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map θ₀ := heθ_proj_eq
      exact (congrArg (· ≫ homMk (homEdge εpU (p.inverseImage.app (op ⦋0⦌) F))) h').trans
        hθ₀_counit
    rw [hstep, ← Category.assoc]
    have hcancel : eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
        eqToHom (sliceProj_sliceInverseImage_obj p U (HomotopyCategory.mk aY)) =
        𝟙 (HomotopyCategory.mk (p.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) aY))) := by
      rw [eqToHom_trans, eqToHom_refl]
    rw [hcancel, Category.id_comp]
    rfl
  have hxb_iso : IsIso (homMk xb) :=
    isIso_top_of_counit_squares p.sourceTopos.connectivityAmbient.isCartesianFibration hpt
      hsX_out_sides hsX_out hsX2_sides hsX2 hba hby
  have hproj_iso : IsIso (homMk (eθ.map (sliceProj (p.inverseImage.app (op ⦋0⦌) U)))) := by
    rw [hxb_eq] at hxb_iso
    exact IsIso.of_isIso_comp_left (eqToHom (congrArg HomotopyCategory.mk hsrc.symm)) _
  have hθ₀_iso : IsIso θ₀ :=
    heθ ▸ isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _)
      eθ hproj_iso
  have h1 : IsIso (θ ≫ ipU.hom) := by
    have : IsIso ((mapHomotopyCategory (sliceInverseImage p U)).map iU.inv ≫ (θ ≫ ipU.hom)) := by
      simpa only [Category.assoc] using hθ₀_iso
    exact IsIso.of_isIso_comp_left ((mapHomotopyCategory (sliceInverseImage p U)).map iU.inv) _
  exact IsIso.of_isIso_comp_right θ ipU.hom

end SliceMorphism

/-! ### Section 4: Exact Slice-Shape Criterion & Colimit-Generator Reduction -/

section ColimitGeneratorReduction

variable {X Y : SSet.{u + 1}}

private abbrev HoGeom := SimplicialGeometricHomotopyCategory

private theorem isIso_homMk_of_isIso_opEdge {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (h : IsIso (homMk (opEdge e))) : IsIso (homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨invOp, h1, h2⟩ := h
  obtain ⟨gOp, hgOp⟩ := exists_edge_of_homotopyCategory_hom invOp
  rw [← hgOp] at h1 h2
  obtain ⟨t1⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (h1.trans (HomotopyCategory.homMk_id _).symm)
  obtain ⟨t2⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (h2.trans (HomotopyCategory.homMk_id _).symm)
  have hcomp_op {x y z : C _⦋0⦌} (u : Edge x y) (v : Edge y z) (w : Edge x z)
      (t : Edge.CompStruct (opEdge v) (opEdge u) (opEdge w)) :
      homMk u ≫ homMk v = homMk w := by
    have hd0 : C.δ 0 t.simplex = v.edge := by
      have h := t.d₂
      change C.map (SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3))).op t.simplex =
        v.edge at h
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) =
          SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rwa [hrev] at h
    have hd1 : C.δ 1 t.simplex = w.edge := by
      have h := t.d₁
      change C.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3))).op t.simplex =
        w.edge at h
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) =
          SimplexCategory.δ (1 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rwa [hrev] at h
    have hd2 : C.δ 2 t.simplex = u.edge := by
      have h := t.d₀
      change C.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3))).op t.simplex =
        u.edge at h
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) =
          SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rwa [hrev] at h
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t.simplex hd2 hd0 hd1)
  let g' : Edge b a := Edge.mk gOp.edge
    (by
      have h := gOp.tgt_eq
      change C.map (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op gOp.edge = b at h
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i; rfl
      rwa [hrev] at h)
    (by
      have h := gOp.src_eq
      change C.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op gOp.edge = a at h
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      rwa [hrev] at h)
  have hg'_op : opEdge g' = gOp := Edge.ext rfl
  have hid_op (x : C _⦋0⦌) : opEdge (Edge.id x) = Edge.id (SSet.opObjEquiv.symm x) := by
    apply Edge.ext
    change C.map (SimplexCategory.σ (0 : Fin 1)).op x =
      C.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op x
    have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
        SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    rw [hrev]
    rfl
  refine ⟨homMk g', ?_, ?_⟩
  · exact (hcomp_op e g' (Edge.id a) (by rw [hg'_op, hid_op]; exact t2)).trans
      (HomotopyCategory.homMk_id a)
  · exact (hcomp_op g' e (Edge.id b) (by rw [hg'_op, hid_op]; exact t1)).trans
      (HomotopyCategory.homMk_id b)

/-- Enriched postcomposition by an edge `e : a ⟶ b` on mapping spaces from `U` is an isomorphism
in `SimplicialGeometricHomotopyCategory`, phrased via `{e^op}`-locality in `Y.op` so that
`LocalEquivalences.isLocal_of_isLimitDiagram` applies directly to small colimit cones in `Y`. -/
private def PostcompEquiv {C : SSet.{u + 1}} {a b : C _⦋0⦌} (e : Edge a b) (U : C _⦋0⦌) : Prop :=
  LocalEquivalences.IsLocal {SSet.yonedaEquiv.symm (opEdge e).edge} (SSet.opObjEquiv.symm U)

private theorem postcompEquiv_iff_isIso_homotopyHomPostcompose {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (U : C _⦋0⦌) :
    PostcompEquiv e U ↔
      IsIso (homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C U)
        (homotopyEnrichmentEdge e)) := by
  let : C.op.Quasicategory := quasicategory_op
  let eOp : (Δ[1] : SSet.{u + 1}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge e).edge
  have h1 : PostcompEquiv e U ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge (SSet.opObjEquiv.symm U) eOp) := by
    constructor
    · intro h; exact h eOp rfl
    · intro h f hf; cases hf; exact h
  have h2 := SmallSetLocality.isIso_geometricPrecompose_iff_representedEdge eOp
    (SSet.opObjEquiv.symm U)
  have hPre := SmallSetLocality.geometricHomOppositeIso_precompose (a := U) (b := a) (c := b)
    (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at hPre
  have h2' : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (opEdge e))
        (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U))) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge (SSet.opObjEquiv.symm U) eOp) := by
    have hIsoEq : IsIso (homotopyHomPrecompose (SimplicialMap.homotopyEnrichmentEdge eOp)
          (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U))) ↔
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (opEdge e))
          (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U))) := by
      have haux : ∀ {x y : C.op _⦋0⦌} (f₁ f₂ : Edge x y), f₁ = f₂ →
          (IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge f₁)
            (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U))) ↔
          IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge f₂)
            (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U)))) := by
        rintro _ _ f _ rfl; rfl
      have hsrc : eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.opObjEquiv.symm b := by
        have h := (opEdge e).δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
        have h' := congrArg SSet.yonedaEquiv h
        rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      have htgt : eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = SSet.opObjEquiv.symm a := by
        have h := (opEdge e).δ_zero_yonedaEquiv_symm
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
        have h' := congrArg SSet.yonedaEquiv h
        rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      have hpre_eq : ∀ {x₁ y₁ x₂ y₂ : C.op _⦋0⦌} (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂),
          x₁ = x₂ → y₁ = y₂ → f₁.edge = f₂.edge →
          (IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge f₁)
            (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U))) ↔
          IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge f₂)
            (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U)))) := by
        rintro x₁ y₁ _ _ f₁ f₂ rfl rfl hf
        cases Edge.ext hf
        rfl
      rw [← homotopyEnrichmentEdge_raw]
      exact hpre_eq (edgeOfSimplicialMap eOp) (opEdge e) hsrc htgt (Equiv.apply_symm_apply _ _)
    exact hIsoEq.symm.trans h2
  rw [h1, ← h2']
  constructor
  · intro h
    have hcomp : IsIso ((geometricHomOppositeIso U a).hom ≫
        homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C U)
          (homotopyEnrichmentEdge e)) := by
      rw [← hPre]
      infer_instance
    exact IsIso.of_isIso_comp_left (geometricHomOppositeIso U a).hom _
  · intro h
    have hcomp : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (opEdge e))
        (SimplicialMap.homotopyEnrichmentVertex C.op (SSet.opObjEquiv.symm U)) ≫
        (geometricHomOppositeIso U b).hom) := by
      rw [hPre]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (geometricHomOppositeIso U b).hom

private theorem postcompEquiv_of_iso_left {C : SSet.{u + 1}} [C.Quasicategory]
    {a b U V : C _⦋0⦌} (e : Edge a b)
    (i : HomotopyCategory.mk U ≅ HomotopyCategory.mk V) (hU : PostcompEquiv e U) :
    PostcompEquiv e V := by
  rw [postcompEquiv_iff_isIso_homotopyHomPostcompose] at hU ⊢
  let iE := enrichedVertexIso i
  have h1 := isIso_preHom iE.hom (ForgetEnrichment.of HoGeom
    (SimplicialMap.homotopyEnrichmentVertex C a))
  have h2 := isIso_preHom iE.hom (ForgetEnrichment.of HoGeom
    (SimplicialMap.homotopyEnrichmentVertex C b))
  have hU' : IsIso (eHomWhiskerLeft HoGeom
      (ForgetEnrichment.of HoGeom (SimplicialMap.homotopyEnrichmentVertex C U))
      (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge e))) := hU
  have hcomm := eHom_whisker_exchange HoGeom iE.hom
    (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge e))
  have hcomp : IsIso (eHomWhiskerRight HoGeom iE.hom
      (ForgetEnrichment.of HoGeom (SimplicialMap.homotopyEnrichmentVertex C a)) ≫
      eHomWhiskerLeft HoGeom (ForgetEnrichment.of HoGeom (SimplicialMap.homotopyEnrichmentVertex C U))
        (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge e))) := inferInstance
  change IsIso (eHomWhiskerLeft HoGeom _ _)
  rw [← hcomm] at hcomp
  exact IsIso.of_isIso_comp_right _
    (eHomWhiskerRight HoGeom iE.hom (ForgetEnrichment.of HoGeom
      (SimplicialMap.homotopyEnrichmentVertex C b)))

private theorem postcompEquiv_of_isIso {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (he : IsIso (homMk e)) (U : C _⦋0⦌) :
    PostcompEquiv e U := by
  rw [postcompEquiv_iff_isIso_homotopyHomPostcompose]
  have : IsIso (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge e)) :=
    (isIso_eEdge_iff e).2 he
  exact isIso_postHom (ForgetEnrichment.of HoGeom (SimplicialMap.homotopyEnrichmentVertex C U))
    (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge e))

/-- If `PostcompEquiv e U` holds for all objects `U` of `C`, then `homMk e` is an isomorphism
in `C.HomotopyCategory`. -/
private theorem isIso_homMk_of_forall_postcompEquiv {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (h : ∀ U : C _⦋0⦌, PostcompEquiv e U) :
    IsIso (homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  let eOp : (Δ[1] : SSet.{u + 1}) ⟶ C.op := SSet.yonedaEquiv.symm (opEdge e).edge
  have hSEq : IsSEquivalence {eOp} eOp := fun z hz ↦ hz eOp rfl
  have hs : IsSLocalObject {eOp} (edgeSource eOp) := by
    have : edgeSource eOp = SSet.opObjEquiv.symm b := by
      change (SSet.yonedaEquiv.symm (opEdge e).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = _
      have := (opEdge e).δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at this
      have h' := congrArg SSet.yonedaEquiv this
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    rw [this]; exact h b
  have ht : IsSLocalObject {eOp} (edgeTarget eOp) := by
    have : edgeTarget eOp = SSet.opObjEquiv.symm a := by
      change (SSet.yonedaEquiv.symm (opEdge e).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) = _
      have := (opEdge e).δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at this
      have h' := congrArg SSet.yonedaEquiv this
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    rw [this]; exact h a
  have hEqOp : IsEquivalenceEdge eOp :=
    isEquivalenceEdge_of_isSEquivalence hSEq hs ht
  have hIsoOp : IsIso (homMk (opEdge e)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv eOp)) (opEdge e)
      (Equiv.apply_symm_apply _ _) hEqOp
  exact isIso_homMk_of_isIso_opEdge e hIsoOp

/-- The full subcategory of objects `U` satisfying `PostcompEquiv e U` is stable under small
colimits. -/
private theorem isStableUnderSmallColimits_postcompEquiv {C : SSet.{u + 1}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) :
    IsStableUnderSmallColimits.{u} (C := C)
      (fun U ↦ PostcompEquiv e (HomotopyCategory.objEquiv U)) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isStableUnderSmallColimits_iff]
  intro K _ c hc hb
  have hcOp : IsLimitDiagram (oppositeCoconeDiagram c) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc
  have hlim := LocalEquivalences.isLocal_of_isLimitDiagram
    {SSet.yonedaEquiv.symm (opEdge e).edge} hcOp fun k ↦ by
      have hk : LocalEquivalences.IsLocal {SSet.yonedaEquiv.symm (opEdge e).edge}
          (SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (SSet.opObjEquiv k))) :=
        hb (SSet.opObjEquiv k)
      have hdiag : (simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c).app (op ⦋0⦌) k =
          SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (SSet.opObjEquiv k)) := by
        change (simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram c).app (op ⦋0⦌) k = _
        rw [oppositeCoconeDiagram_restrict]
        rfl
      exact hdiag.symm ▸ hk
  have hapex : (oppositeCoconeDiagram c).app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      SSet.opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    have h2 : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram c =
        (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
          SSet.opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      dsimp only [oppositeCoconeDiagram]
      have h3 := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
      have h4 := congrArg ((stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) h3
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h4
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫ _ = _
      rw [← Category.assoc, ← h4, Category.assoc, ← SSet.opFunctor.map_comp]
      rfl
    have hconst : simplicialRightConePoint.app K ≫ c =
        SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    have hop : (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
        SSet.opFunctor.map (SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) :
          (Δ[0] : SSet.{u + 1}) ⟶ C) =
        SSet.const (SSet.opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      change SSet.opObjEquiv.symm (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, C.map_id]
      rfl
    have hApp := congrArg SSet.yonedaEquiv (by rw [h2, hconst, hop] :
      simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram c =
        SSet.const (SSet.opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))))
    rw [SSet.yonedaEquiv_const] at hApp
    exact hApp
  exact hapex ▸ hlim

/-- Adjunction transport for `PostcompEquiv`: if `L ⊣ R`, then `PostcompEquiv (g.map R) x` holds
iff `PostcompEquiv g (L x)` holds. -/
private theorem postcompEquiv_map_rightAdjoint_iff {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    {a b : D _⦋0⦌} (g : Edge a b) (x : C _⦋0⦌) :
    PostcompEquiv (g.map R) x ↔ PostcompEquiv g (L.app (op ⦋0⦌) x) := by
  rw [postcompEquiv_iff_isIso_homotopyHomPostcompose,
    postcompEquiv_iff_isIso_homotopyHomPostcompose]
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  have ha := η.isUnit_iff_isIso_geometricHomMap.1 hη x a
  have hb := η.isUnit_iff_isIso_geometricHomMap.1 hη x b
  have hnatR :
      homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex D (L.app (op ⦋0⦌) x))
          (homotopyEnrichmentEdge g) ≫
        homotopyHomMap R (x := L.app (op ⦋0⦌) x) (y := b) rfl rfl =
      homotopyHomMap R (x := L.app (op ⦋0⦌) x) (y := a) rfl rfl ≫
        homotopyHomPostcompose
          (SimplicialMap.homotopyEnrichmentVertex C (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)))
          (homotopyEnrichmentEdge (g.map R)) := by
    have hnat := normalizedHomPostcompose_naturality (SimplicialMap.homotopyEnrichedFunctor R)
      (a := SimplicialMap.homotopyEnrichmentVertex D (L.app (op ⦋0⦌) x))
      (b := SimplicialMap.homotopyEnrichmentVertex D a)
      (c := SimplicialMap.homotopyEnrichmentVertex D b)
      (x := SimplicialMap.homotopyEnrichmentVertex C (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)))
      (y := SimplicialMap.homotopyEnrichmentVertex C (R.app (op ⦋0⦌) a))
      (z := SimplicialMap.homotopyEnrichmentVertex C (R.app (op ⦋0⦌) b))
      (vertex_map _ _ R (L.app (op ⦋0⦌) x))
      (vertex_map _ _ R a) (vertex_map _ _ R b) (homotopyEnrichmentEdge g)
    rw [Category.assoc (homotopyEnrichmentEdge g)] at hnat
    have hgR : homotopyEnrichmentEdge g ≫
        ((SimplicialMap.homotopyEnrichedFunctor R).map
            (SimplicialMap.homotopyEnrichmentVertex D a)
            (SimplicialMap.homotopyEnrichmentVertex D b) ≫
          eqToHom (congrArg₂ (· ⟶[HoGeom] ·) (vertex_map _ _ R a) (vertex_map _ _ R b))) =
        homotopyEnrichmentEdge (g.map R) := by
      have h := homotopyEnrichmentEdge_map R g
      change homotopyEnrichmentEdge g ≫ homotopyHomMap R (x := a) (y := b) rfl rfl = _ at h
      rwa [homotopyHomMap_normalize] at h
    rw [hgR] at hnat
    simpa only [homotopyHomMap_normalize] using hnat
  have hExch := eHom_whisker_exchange HoGeom
    (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge (η.component x)))
    (ForgetEnrichment.homOf HoGeom (homotopyEnrichmentEdge (g.map R)))
  have hcomm :
      homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex D (L.app (op ⦋0⦌) x))
          (homotopyEnrichmentEdge g) ≫ η.geometricHomMap x b =
        η.geometricHomMap x a ≫
          homotopyHomPostcompose (SimplicialMap.homotopyEnrichmentVertex C x)
            (homotopyEnrichmentEdge (g.map R)) := by
    rw [η.geometricHomMap_eq, η.geometricHomMap_eq, ← Category.assoc, hnatR, Category.assoc,
      Category.assoc]
    exact congrArg (homotopyHomMap R (x := L.app (op ⦋0⦌) x) (y := a) rfl rfl ≫ ·) hExch
  constructor
  · intro h
    have h1 : IsIso (homotopyHomPostcompose _ (homotopyEnrichmentEdge g) ≫
        η.geometricHomMap x b) := hcomm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (η.geometricHomMap x b)
  · intro h
    have h1 : IsIso (η.geometricHomMap x a ≫
        homotopyHomPostcompose _ (homotopyEnrichmentEdge (g.map R))) := hcomm ▸ inferInstance
    exact IsIso.of_isIso_comp_left (η.geometricHomMap x a) _

/-- In the ∞-topos of spaces `𝒮`, the point `printedPointYonedaValue.{u}` generates `𝒮` under
small colimits. -/
private theorem generatesUnderSmallColimits_point_spaces :
    GeneratesUnderSmallColimits.{u} ({printedPointYonedaValue.{u}} : Set (spaces.{u} _⦋0⦌)) := by
  intro P hpt hP
  have h1 := printedYonedaEmbedding_generatesUnderSmallColimits (Δ[0] : SSet.{u})
  let e := presheaves.pointIso.{u}
  have hP' : IsStableUnderSmallColimits.{u} (P.inverseImage (mapHomotopyCategory e.hom)) :=
    hP.comap fun {_} _ c hc ↦
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.hom) c).2 hc
  have hgen : fullSubcategory (printedPresheaves (Δ[0] : SSet.{u}))
      (P.inverseImage (mapHomotopyCategory e.hom)) = ⊤ := by
    refine h1 _ (fun x hx ↦ ?_) hP'
    rcases hx with ⟨⟨v⟩, rfl⟩
    have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.eq_zero _
    subst hv
    exact hpt printedPointYonedaValue.{u} rfl
  apply top_le_iff.mp
  intro d x _
  refine (mem_fullSubcategory_obj P x).2 fun a ↦ ?_
  have hy : (e.inv.app (op ⦋0⦌) (spaces.{u}.map a.op x)) ∈
      (fullSubcategory (printedPresheaves (Δ[0] : SSet.{u}))
        (P.inverseImage (mapHomotopyCategory e.hom))).obj (op ⦋0⦌) := by
    rw [hgen]; trivial
  have hmem := (mem_fullSubcategory_obj_zero _ _).1 hy
  change P (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _))) at hmem
  have heq : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (spaces.{u}.map a.op x)) =
      spaces.{u}.map a.op x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  rwa [heq] at hmem

/-- An edge of `spaces.{u}` is an equivalence iff postcomposition by it on maps from the point
is an equivalence. -/
private theorem isIso_homMk_spaces_iff_postcompEquiv_point {K L : spaces.{u} _⦋0⦌}
    (f : Edge K L) :
    IsIso (homMk f) ↔ PostcompEquiv f printedPointYonedaValue.{u} := by
  refine ⟨fun hf ↦ postcompEquiv_of_isIso f hf _, fun hpt ↦ ?_⟩
  refine isIso_homMk_of_forall_postcompEquiv f fun U ↦ ?_
  have htop := generatesUnderSmallColimits_point_spaces
    (fun Z ↦ PostcompEquiv f (HomotopyCategory.objEquiv Z))
    (fun z hz ↦ by rwa [Set.mem_singleton_iff.1 hz])
    (isStableUnderSmallColimits_postcompEquiv f)
  have hU : U ∈ (fullSubcategory spaces.{u}
      (fun Z ↦ PostcompEquiv f (HomotopyCategory.objEquiv Z))).obj (op ⦋0⦌) := by
    rw [htop]; trivial
  exact (mem_fullSubcategory_obj_zero _ U).1 hU

/-- For any edge `e : a ⟶ b` in `Y`, `q : Y ⟶ 𝒮`, and slice geometric morphism `π_U : Y_{/U} ⟶ Y`,
`(π_U ≫ q)_* (π_U^* e)` is an isomorphism in `h𝒮` iff `PostcompEquiv e U` holds. -/
private theorem isIso_sliceGlobalSections_map_iff_postcompEquiv
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (U : Y _⦋0⦌)
    (π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {a b : Y _⦋0⦌} (e : Edge a b) :
    IsIso (homMk ((e.map π_U.inverseImage).map (π_U.comp q).pushforward)) ↔
      PostcompEquiv e U := by
  have : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isIso_homMk_spaces_iff_postcompEquiv_point,
    postcompEquiv_map_rightAdjoint_iff (π_U.comp q).adjunction]
  have hptFinal : IsFinal spaces.{u} printedPointYonedaValue.{u} :=
    isFinal_of_nonempty_iso isFinal_onePointSpace ⟨printedPointYonedaIsoOnePoint.{u}.symm⟩
  have hqFinal : IsFinal (sliceOver U)
      ((π_U.comp q).inverseImage.app (op ⦋0⦌) printedPointYonedaValue.{u}) :=
    (π_U.comp q).leftExact.isFinal_image hptFinal
  have honeFinal : IsFinal (sliceOver U) (sliceOne U) := isFinal_overcategoryVertex_id U
  obtain ⟨i⟩ := CellLikeToposFibres.nonempty_iso_of_isFinal hqFinal honeFinal
  constructor
  · intro h
    have h' := postcompEquiv_of_iso_left (e.map π_U.inverseImage) i h
    have h'' := (postcompEquiv_map_rightAdjoint_iff hπ_U e (sliceOne U)).1 h'
    rwa [simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)] at h''
  · intro h
    have h'' : PostcompEquiv e ((sliceProj U).app (op ⦋0⦌) (sliceOne U)) := by
      rwa [simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)]
    exact postcompEquiv_of_iso_left (e.map π_U.inverseImage) i.symm
      ((postcompEquiv_map_rightAdjoint_iff hπ_U e (sliceOne U)).2 h'')

private theorem isShapeEquivalence_slice_iff_forall_isIso_sliceUnit
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (U : Y _⦋0⦌)
    (π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (adj_pU_mor : mapHomotopyCategory (sliceInverseImage p U) ⊣
      mapHomotopyCategory (slicePushforward p U)) :
    ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) (π_U.comp q) ↔
      ∀ K : spaces.{u} _⦋0⦌,
        IsIso ((mapHomotopyCategory (π_U.comp q).pushforward).map
          (adj_pU_mor.unit.app ((mapHomotopyCategory (π_U.comp q).inverseImage).obj
            (HomotopyCategory.mk K)))) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let p_U := sliceGeometricMorphism p U
  let q_U := π_U.comp q
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (sliceInverseImage p U) (slicePushforward p U)).1 (sliceInverseImage_isLeftAdjoint p U)
  obtain ⟨eShape, heShape, hval⟩ := ToposShape.exists_shapeClass_eq_homMk p_U q_U η hη
  rw [ToposShape.IsShapeEquivalence, ToposShape.isIso_shapeMap_iff, ← heShape,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  refine forall_congr' fun K ↦ ?_
  have hk := hval K
  have hIsoEdge : IsIso (homMk (eShape.map (evalAtVertex K spaces.{u}))) ↔
      IsIso (homMk ((η.component (q_U.inverseImage.app (op ⦋0⦌) K)).map q_U.pushforward)) :=
    ⟨fun h ↦ isIso_homMk_of_edge_eq _ _ hk h, fun h ↦ isIso_homMk_of_edge_eq _ _ hk.symm h⟩
  change IsIso (homMk (eShape.map (evalAtVertex K spaces.{u}))) ↔ _
  rw [hIsoEdge]
  obtain ⟨adj_η, h_η⟩ := hη.hasPointwiseCounit.exists_adjunction
  let isoR : mapHomotopyCategory (slicePushforward p U) ≅
      mapHomotopyCategory (slicePushforward p U) :=
    adj_η.rightAdjointUniq adj_pU_mor
  have hcomp : adj_pU_mor.unit.app ((mapHomotopyCategory q_U.inverseImage).obj
        (HomotopyCategory.mk K)) =
      adj_η.unit.app ((mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K)) ≫
        isoR.hom.app _ := by
    have h := NatTrans.congr_app (Adjunction.unit_rightAdjointUniq_hom adj_η adj_pU_mor)
      ((mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K))
    exact h.symm
  have hη_app : homMk (η.component (q_U.inverseImage.app (op ⦋0⦌) K)) =
      adj_η.unit.app ((mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K)) :=
    (h_η _).symm
  change IsIso ((mapHomotopyCategory q_U.pushforward).map
      (homMk (η.component (q_U.inverseImage.app (op ⦋0⦌) K)))) ↔ _
  rw [hη_app, hcomp, Functor.map_comp]
  have hIsoR : IsIso ((mapHomotopyCategory q_U.pushforward).map
      (isoR.hom.app ((mapHomotopyCategory (sliceInverseImage p U)).obj
        ((mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K))))) :=
    inferInstance
  exact ⟨fun _ ↦ IsIso.comp_isIso, fun _ ↦
    IsIso.of_isIso_comp_right _ ((mapHomotopyCategory q_U.pushforward).map
      (isoR.hom.app ((mapHomotopyCategory (sliceInverseImage p U)).obj
        ((mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K)))))⟩

private noncomputable def sliceUnitComparisonEquiv
    (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (hπ_pU : IsQuasicategoryLeftAdjoint
      (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) π_pU.inverseImage)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (adj_qU : mapHomotopyCategory q_U.inverseImage ⊣ mapHomotopyCategory q_U.pushforward)
    (adj_pU_mor : mapHomotopyCategory (sliceInverseImage p U) ⊣
      mapHomotopyCategory (slicePushforward p U))
    (F : Y.HomotopyCategory) (S : spaces.{u}.HomotopyCategory) :
    (S ⟶ (mapHomotopyCategory q_U.pushforward).obj
      ((mapHomotopyCategory (slicePushforward p U)).obj
        ((mapHomotopyCategory (sliceInverseImage p U)).obj
          ((mapHomotopyCategory π_U.inverseImage).obj F)))) ≃
    (S ⟶ (mapHomotopyCategory q_U.pushforward).obj
      ((mapHomotopyCategory π_U.inverseImage).obj
        ((mapHomotopyCategory p.pushforward).obj
          ((mapHomotopyCategory p.inverseImage).obj F)))) :=
  haveI : IsIso (sliceBaseChangeMate p U adj_U adj_pU F) :=
    isIso_sliceBaseChangeMate p U hπ_U hπ_pU adj_U adj_pU F
  ((adj_qU.homEquiv S _).symm).trans <|
  ((adj_pU_mor.homEquiv _ _).symm).trans <|
  (Iso.homCongr (Iso.refl _) (asIso (sliceBaseChangeMate p U adj_U adj_pU F))).trans <|
  ((adj_pU.homEquiv _ _).symm).trans <|
  (Iso.homCongr (eqToIso (sliceProj_sliceInverseImage_obj p U _)) (Iso.refl _)).trans <|
  (adj_p.homEquiv _ _).trans <|
  (adj_U.homEquiv _ _).trans <|
  (adj_qU.homEquiv S _)

private theorem sliceUnitComparisonEquiv_natural
    (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (hπ_pU : IsQuasicategoryLeftAdjoint
      (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) π_pU.inverseImage)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (adj_qU : mapHomotopyCategory q_U.inverseImage ⊣ mapHomotopyCategory q_U.pushforward)
    (adj_pU_mor : mapHomotopyCategory (sliceInverseImage p U) ⊣
      mapHomotopyCategory (slicePushforward p U))
    (F : Y.HomotopyCategory) {S₁ S₂ : spaces.{u}.HomotopyCategory} (s : S₁ ⟶ S₂)
    (h : S₂ ⟶ (mapHomotopyCategory q_U.pushforward).obj
      ((mapHomotopyCategory (slicePushforward p U)).obj
        ((mapHomotopyCategory (sliceInverseImage p U)).obj
          ((mapHomotopyCategory π_U.inverseImage).obj F)))) :
    sliceUnitComparisonEquiv p U hπ_U hπ_pU q_U adj_p adj_U adj_pU adj_qU adj_pU_mor F S₁ (s ≫ h) =
      s ≫ sliceUnitComparisonEquiv p U hπ_U hπ_pU q_U adj_p adj_U adj_pU adj_qU adj_pU_mor F S₂ h := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  simp only [sliceUnitComparisonEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Iso.refl_inv, Category.id_comp, Category.comp_id, asIso_hom, eqToIso.inv]
  have hMapEq (m : (mapHomotopyCategory q_U.inverseImage).obj S₁ ⟶
      (mapHomotopyCategory q_U.inverseImage).obj S₂) :
      eqToHom (sliceProj_sliceInverseImage_obj p U _).symm ≫
        (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
          ((mapHomotopyCategory (sliceInverseImage p U)).map m) =
      (mapHomotopyCategory p.inverseImage).map ((mapHomotopyCategory (sliceProj U)).map m) ≫
        eqToHom (sliceProj_sliceInverseImage_obj p U _).symm := by
    rw [← cancel_mono (eqToHom (sliceProj_sliceInverseImage_obj p U _)), Category.assoc,
      sliceProj_sliceInverseImage_map, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [adj_qU.homEquiv_naturality_left_symm,
    adj_pU_mor.homEquiv_naturality_left_symm,
    Category.assoc, adj_pU.homEquiv_naturality_left_symm, ← Category.assoc, hMapEq,
    Category.assoc, adj_p.homEquiv_naturality_left,
    adj_U.homEquiv_naturality_left, adj_qU.homEquiv_naturality_left]

private theorem isIso_sliceUnit_iff_isIso_pullbackUnit
    (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    {π_pU : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (hπ_pU : IsQuasicategoryLeftAdjoint
      (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) π_pU.inverseImage)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (adj_U : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (adj_pU : mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U)) ⊣
      mapHomotopyCategory π_pU.inverseImage)
    (adj_qU : mapHomotopyCategory q_U.inverseImage ⊣ mapHomotopyCategory q_U.pushforward)
    (adj_pU_mor : mapHomotopyCategory (sliceInverseImage p U) ⊣
      mapHomotopyCategory (slicePushforward p U))
    (F : Y.HomotopyCategory) :
    IsIso ((mapHomotopyCategory q_U.pushforward).map
      (adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F))) ↔
    IsIso ((mapHomotopyCategory q_U.pushforward).map
      ((mapHomotopyCategory π_U.inverseImage).map (adj_p.unit.app F))) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let E := sliceUnitComparisonEquiv p U hπ_U hπ_pU q_U adj_p adj_U adj_pU adj_qU adj_pU_mor F
  have hEnat := fun {S₁ S₂} (s : S₁ ⟶ S₂) h ↦
    sliceUnitComparisonEquiv_natural p U hπ_U hπ_pU q_U adj_p adj_U adj_pU adj_qU adj_pU_mor F s h
  have hEinv_nat {S₁ S₂ : spaces.{u}.HomotopyCategory} (s : S₁ ⟶ S₂) (h : _) :
      (E S₁).symm (s ≫ h) = s ≫ (E S₂).symm h := by
    apply (E S₁).injective
    rw [Equiv.apply_symm_apply, hEnat, Equiv.apply_symm_apply]
  let A := (mapHomotopyCategory q_U.pushforward).obj
    ((mapHomotopyCategory π_U.inverseImage).obj F)
  let B₁ := (mapHomotopyCategory q_U.pushforward).obj
    ((mapHomotopyCategory (slicePushforward p U)).obj
      ((mapHomotopyCategory (sliceInverseImage p U)).obj
        ((mapHomotopyCategory π_U.inverseImage).obj F)))
  let B₂ := (mapHomotopyCategory q_U.pushforward).obj
    ((mapHomotopyCategory π_U.inverseImage).obj
      ((mapHomotopyCategory p.pushforward).obj
        ((mapHomotopyCategory p.inverseImage).obj F)))
  let α : B₁ ≅ B₂ :=
    { hom := E B₁ (𝟙 B₁)
      inv := (E B₂).symm (𝟙 B₂)
      hom_inv_id := by rw [← hEinv_nat, Category.comp_id, Equiv.symm_apply_apply]
      inv_hom_id := by rw [← hEnat, Category.comp_id, Equiv.apply_symm_apply] }
  let f₁ : A ⟶ B₁ :=
    (mapHomotopyCategory q_U.pushforward).map
      (adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F))
  let f₂ : A ⟶ B₂ :=
    (mapHomotopyCategory q_U.pushforward).map
      ((mapHomotopyCategory π_U.inverseImage).map (adj_p.unit.app F))
  have hTri : f₁ ≫ α.hom = f₂ := by
    have hα : f₁ ≫ α.hom = E A f₁ := by rw [← hEnat, Category.comp_id]
    rw [hα]
    simp only [E, sliceUnitComparisonEquiv, f₁, f₂, Equiv.trans_apply, Iso.homCongr_apply,
      Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, asIso_hom, eqToIso.inv]
    let θF := sliceBaseChangeMate p U adj_U adj_pU F
    have h1 : (adj_qU.homEquiv A _).symm
          ((mapHomotopyCategory q_U.pushforward).map
            (adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F))) =
        adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F) ≫
          adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F) := by
      rw [Adjunction.homEquiv_counit]
      exact adj_qU.counit.naturality
        (adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F))
    have h2 : (adj_pU_mor.homEquiv _ _).symm
          (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F) ≫
            adj_pU_mor.unit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) =
        (mapHomotopyCategory (sliceInverseImage p U)).map
          (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) := by
      rw [Adjunction.homEquiv_naturality_left_symm,
        show (adj_pU_mor.homEquiv _ _).symm (adj_pU_mor.unit.app _) = 𝟙 _ from
          adj_pU_mor.left_triangle_components _,
        Category.comp_id]
    have h3 : (adj_pU.homEquiv _ _).symm
          ((mapHomotopyCategory (sliceInverseImage p U)).map
              (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫ θF) =
        (mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
            ((mapHomotopyCategory (sliceInverseImage p U)).map
              (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F))) ≫
          eqToHom (sliceProj_sliceInverseImage_obj p U
            ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
          (mapHomotopyCategory p.inverseImage).map (adj_U.counit.app F) := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·) (adj_pU_homEquiv_sliceBaseChangeMate p U adj_U adj_pU F)
    have h4 : eqToHom (sliceProj_sliceInverseImage_obj p U _).symm ≫
          ((mapHomotopyCategory (sliceProj (p.inverseImage.app (op ⦋0⦌) U))).map
              ((mapHomotopyCategory (sliceInverseImage p U)).map
                (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F))) ≫
            eqToHom (sliceProj_sliceInverseImage_obj p U
              ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
            (mapHomotopyCategory p.inverseImage).map (adj_U.counit.app F)) =
        (mapHomotopyCategory p.inverseImage).map
          ((mapHomotopyCategory (sliceProj U)).map
              (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
            adj_U.counit.app F) := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (eqToHom _),
        sliceProj_sliceInverseImage_map, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Functor.map_comp]
    have h5 : adj_p.homEquiv _ _
          ((mapHomotopyCategory p.inverseImage).map
            ((mapHomotopyCategory (sliceProj U)).map
                (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
              adj_U.counit.app F)) =
        ((mapHomotopyCategory (sliceProj U)).map
            (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
          adj_U.counit.app F) ≫ adj_p.unit.app F := by
      rw [Adjunction.homEquiv_unit]
      exact (adj_p.unit.naturality
        ((mapHomotopyCategory (sliceProj U)).map
            (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
          adj_U.counit.app F)).symm
    have h6 : adj_U.homEquiv _ _
          (((mapHomotopyCategory (sliceProj U)).map
              (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) ≫
            adj_U.counit.app F) ≫ adj_p.unit.app F) =
        adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F) ≫
          (mapHomotopyCategory π_U.inverseImage).map (adj_p.unit.app F) := by
      rw [Adjunction.homEquiv_naturality_right]
      congr 1
      have h := Adjunction.homEquiv_counit adj_U _ F
        (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F))
      exact (congrArg (adj_U.homEquiv _ F) h.symm).trans (Equiv.apply_symm_apply _ _)
    have h7 : adj_qU.homEquiv A _
          (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F) ≫
            (mapHomotopyCategory π_U.inverseImage).map (adj_p.unit.app F)) =
        (mapHomotopyCategory q_U.pushforward).map
          ((mapHomotopyCategory π_U.inverseImage).map (adj_p.unit.app F)) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      have htri := adj_qU.right_triangle_components
        ((mapHomotopyCategory π_U.inverseImage).obj F)
      change adj_qU.unit.app A ≫
          (mapHomotopyCategory q_U.pushforward).map
            (adj_qU.counit.app ((mapHomotopyCategory π_U.inverseImage).obj F)) = 𝟙 A at htri
      rw [htri, Category.id_comp]
    have s2 := (congrArg (adj_pU_mor.homEquiv _ _).symm h1).trans h2
    have s3 := (congrArg (fun k ↦ (adj_pU.homEquiv _ _).symm (k ≫ θF)) s2).trans h3
    have s4 := (congrArg (eqToHom (sliceProj_sliceInverseImage_obj p U _).symm ≫ ·) s3).trans h4
    have s5 := (congrArg (adj_p.homEquiv _ _) s4).trans h5
    have s6 := (congrArg (adj_U.homEquiv _ _) s5).trans h6
    exact (congrArg (adj_qU.homEquiv A _) s6).trans h7
  change IsIso f₁ ↔ IsIso f₂
  rw [← hTri]
  have : IsIso α.hom := α.isIso_hom
  exact ⟨fun _ ↦ IsIso.comp_isIso, fun _ ↦ IsIso.of_isIso_comp_right f₁ α.hom⟩

/-- **Exact slice-shape-equivalence criterion (all ∞-topoi).**
For any geometric morphism `p : X ⟶ Y`, `q : Y ⟶ 𝒮`, `U ∈ Y`, slice morphism `π_U : Y_{/U} ⟶ Y`
with `π_{U,!} ⊣ π_U^*`, and homotopy adjunction `adj_p : mapHo p^* ⊣ mapHo p_*`:
the slice geometric morphism `p_U : X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence if and only if
for every space `K`, `(π_U ≫ q)_* ∘ π_U^*` sends the unit `η_p(q^* K) : q^* K ⟶ p_* p^* q^* K`
to an isomorphism in `h𝒮`. -/
theorem isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (U : Y _⦋0⦌)
    (π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward) :
    ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) (π_U.comp q) ↔
      ∀ K : spaces.{u}.HomotopyCategory,
        IsIso ((mapHomotopyCategory (π_U.comp q).pushforward).map
          ((mapHomotopyCategory π_U.inverseImage).map
            (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K)))) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let q_U := π_U.comp q
  obtain ⟨π_pU, hπ_pU, -⟩ := p.sourceTopos.exists_geometricMorphism_slice
    (p.inverseImage.app (op ⦋0⦌) U)
  obtain ⟨adj_U⟩ := hπ_U.nonempty_adjunction
  obtain ⟨adj_pU⟩ := hπ_pU.nonempty_adjunction
  obtain ⟨adj_qU⟩ := q_U.adjunction.nonempty_adjunction
  obtain ⟨adj_pU_mor⟩ := (sliceInverseImage_isLeftAdjoint p U).nonempty_adjunction
  rw [isShapeEquivalence_slice_iff_forall_isIso_sliceUnit p q U π_U adj_pU_mor]
  have hPointwise (K : spaces.{u} _⦋0⦌) :
      IsIso ((mapHomotopyCategory q_U.pushforward).map
        (adj_pU_mor.unit.app ((mapHomotopyCategory q_U.inverseImage).obj
          (HomotopyCategory.mk K)))) ↔
      IsIso ((mapHomotopyCategory q_U.pushforward).map
        ((mapHomotopyCategory π_U.inverseImage).map
          (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K))))) := by
    have hobj : (mapHomotopyCategory q_U.inverseImage).obj (HomotopyCategory.mk K) =
        (mapHomotopyCategory π_U.inverseImage).obj
          ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)) := by
      change (mapHomotopyCategory (q.inverseImage ≫ π_U.inverseImage)).obj _ = _
      rw [mapHomotopyCategory_comp_eq]; rfl
    have hEq1 := iff_of_eq (congrArg (fun Z : (sliceOver U).HomotopyCategory ↦
      IsIso ((mapHomotopyCategory q_U.pushforward).map (adj_pU_mor.unit.app Z))) hobj)
    exact hEq1.trans (isIso_sliceUnit_iff_isIso_pullbackUnit p U hπ_U hπ_pU q_U
      adj_p adj_U adj_pU adj_qU adj_pU_mor
      ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)))
  constructor
  · intro h K
    induction K using HomotopyCategory.rec with | mk K => exact (hPointwise K).1 (h K)
  · intro h K
    exact (hPointwise K).2 (h (HomotopyCategory.mk K))

/-- The full subcategory of objects `U ∈ Y` for which the slice morphism
`X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence is stable under small colimits. -/
theorem isStableUnderSmallColimits_isShapeEquivalence_slice
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    IsStableUnderSmallColimits.{u} (C := Y)
      (fun U ↦ ∀ q_U : GeometricMorphism.{u, u + 1}
          (sliceOver (HomotopyCategory.objEquiv U)) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p (HomotopyCategory.objEquiv U))
          q_U) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  choose eK heK using fun K : spaces.{u} _⦋0⦌ ↦
    exists_edge_of_homotopyCategory_hom
      (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)))
  have hChar (U : Y _⦋0⦌) :
      (∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
          ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
        ∀ K : spaces.{u} _⦋0⦌, PostcompEquiv (eK K) U := by
    obtain ⟨π_U, hπ_U, -⟩ := p.targetTopos.exists_geometricMorphism_slice U
    constructor
    · intro h K
      have h1 := (isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit
        p q U π_U hπ_U adj_p).1 (h (π_U.comp q)) (HomotopyCategory.mk K)
      rw [← heK K] at h1
      exact (isIso_sliceGlobalSections_map_iff_postcompEquiv q U π_U hπ_U (eK K)).1 h1
    · intro h q_U
      have h1 : ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) (π_U.comp q) := by
        refine (isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit
          p q U π_U hπ_U adj_p).2 fun K ↦ ?_
        induction K using HomotopyCategory.rec with | mk K => ?_
        rw [← heK K]
        exact (isIso_sliceGlobalSections_map_iff_postcompEquiv q U π_U hπ_U (eK K)).2 (h K)
      exact (ToposShape.isShapeEquivalence_iff _ (π_U.comp q) q_U
        ((sliceGeometricMorphism p U).comp q_U)).1 h1
  rw [isStableUnderSmallColimits_iff]
  intro K _ c hc hb
  refine (hChar _).2 fun S ↦ ?_
  exact (isStableUnderSmallColimits_iff.1 (isStableUnderSmallColimits_postcompEquiv (eK S)))
    c hc fun k ↦ (hChar _).1 (hb k) S

/-- **Colimit-generator reduction to constant-sheaf unit equivalences (HTT Remark 7.3.6.7,
parenthetical clause).** For any geometric morphism `p : X ⟶ Y`, `q : Y ⟶ 𝒮`, homotopy
adjunction `adj_p : mapHo p^* ⊣ mapHo p_*`, and collection `A` generating `Y` under small
colimits, the slice morphisms `X_{/p^* U} ⟶ Y_{/U}` are shape equivalences for all `U ∈ A` if
and only if the unit `η_p : F ⟶ p_* p^* F` is an isomorphism at every constant sheaf `q^* K`. -/
theorem forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    (∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
      ∀ K : spaces.{u}.HomotopyCategory,
        IsIso (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K)) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  constructor
  · intro h K
    induction K using HomotopyCategory.rec with | mk K => ?_
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
      (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)))
    rw [← he]
    refine isIso_homMk_of_forall_postcompEquiv e fun U ↦ ?_
    let P : ObjectProperty Y.HomotopyCategory := fun Z ↦
      ∀ q_Z : GeometricMorphism.{u, u + 1} (sliceOver (HomotopyCategory.objEquiv Z)) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p (HomotopyCategory.objEquiv Z)) q_Z
    have htop : fullSubcategory Y P = ⊤ :=
      hA P h (isStableUnderSmallColimits_isShapeEquivalence_slice p q)
    have hU : U ∈ (fullSubcategory Y P).obj (op ⦋0⦌) := by rw [htop]; trivial
    have hU' := (mem_fullSubcategory_obj_zero P U).1 hU
    obtain ⟨π_U, hπ_U, -⟩ := p.targetTopos.exists_geometricMorphism_slice U
    have hIso := (isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit
      p q U π_U hπ_U adj_p).1 (hU' (π_U.comp q)) (HomotopyCategory.mk K)
    rw [← he] at hIso
    exact (isIso_sliceGlobalSections_map_iff_postcompEquiv q U π_U hπ_U e).1 hIso
  · intro h U _ q_U
    obtain ⟨π_U, hπ_U, -⟩ := p.targetTopos.exists_geometricMorphism_slice U
    have h1 : ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) (π_U.comp q) :=
      (isShapeEquivalence_sliceGeometricMorphism_iff_forall_isIso_map_unit
        p q U π_U hπ_U adj_p).2 fun K ↦ by
          have := h K
          infer_instance
    exact (ToposShape.isShapeEquivalence_iff _ (π_U.comp q) q_U
      ((sliceGeometricMorphism p U).comp q_U)).1 h1

/-- **Colimit-generator reduction (HTT Remark 7.3.6.7, parenthetical clause).**
For any geometric morphism `p : X ⟶ Y`, `q : Y ⟶ 𝒮`, and collection `A` generating `Y` under
small colimits, the slice morphisms `X_{/p^* U} ⟶ Y_{/U}` are shape equivalences for all `U ∈ A`
if and only if they are shape equivalences for every object `U ∈ Y`. -/
theorem forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    (∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
      ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  have hUniv : GeneratesUnderSmallColimits.{u} (Set.univ : Set (Y _⦋0⦌)) := fun P hP _ ↦ by
    apply top_le_iff.mp
    intro d x _
    exact (mem_fullSubcategory_obj P x).2 fun a ↦ hP _ trivial
  refine (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
    p q adj_p hA).trans ?_
  refine (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
    p q adj_p hUniv).symm.trans ?_
  exact ⟨fun h U q_U ↦ h U trivial q_U, fun h U _ q_U ↦ h U q_U⟩

end ColimitGeneratorReduction

/-! ### Section 5: Biconditionals for Proper Morphisms (Enough Points & Spaces) -/

section Biconditionals

variable {X Y : SSet.{u + 1}}

/-- If `p : X ⟶ Y` is proper, `q : Y ⟶ 𝒮`, and the unit `η_p` is an isomorphism on all constant
sheaves `q^* K`, then the fiber product of `p` along any point `x : 𝒮 ⟶ Y` has trivial shape. -/
theorem hasTrivialShape_fiber_of_forall_isIso_unit_constant
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (hconst : ∀ K : spaces.{u}.HomotopyCategory,
      IsIso (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K)))
    {x : InfinityToposPoint Y} {X' : SSet.{u + 1}}
    {q' : GeometricMorphism.{u, u + 1} X' X} {s : GeometricMorphism.{u, u + 1} X' spaces.{u}}
    (hpb : IsToposFiberProduct q' s p x) : HasTrivialShape s := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : X'.Quasicategory := s.sourceTopos.quasicategory_ambient
  obtain ⟨σ, hσ, hT, hB, hL, hR⟩ := hpb
  obtain ⟨adj_s⟩ := s.adjunction.nonempty_adjunction
  rw [hasTrivialShape_iff_isFullyFaithful_inverseImage]
  refine (s.adjunction.isFullyFaithful_iff_isIso_unit adj_s).2 fun K ↦ ?_
  induction K using HomotopyCategory.rec with | mk K => ?_
  have hcomp : AreHomotopic (x.comp q).inverseImage (𝟙 spaces.{u}) :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage
      (x.comp q) idSpacesGeometricMorphism.{u}).1
      (areHomotopic_pushforward_spaces (x.comp q) idSpacesGeometricMorphism.{u})
  obtain ⟨i⟩ := hcomp.nonempty_iso_app K
  have hpb_iso : IsIso (adj_s.unit.app
      ((mapHomotopyCategory x.inverseImage).obj
        ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)))) :=
    (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL hR adj_p adj_s
      ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K))).1
      (by
        have := hconst (HomotopyCategory.mk K)
        infer_instance)
  exact (NatTrans.isIso_app_iff_of_iso adj_s.unit i).1 hpb_iso

/-- **Converse of HTT Remark 7.3.6.7 from constant sheaves (enough points + point pullbacks).** -/
theorem isToposCellLike_of_forall_isIso_unit_constant_of_hasEnoughPoints
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (hY : HasEnoughPoints Y)
    (hex : ∀ x : InfinityToposPoint Y, ∃ (X' : SSet.{u + 1})
      (q' : GeometricMorphism.{u, u + 1} X' X) (s : GeometricMorphism.{u, u + 1} X' spaces.{u}),
      IsToposFiberProduct q' s p x)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (hconst : ∀ K : spaces.{u}.HomotopyCategory,
      IsIso (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K))) :
    IsToposCellLike IsProperGeometricMorphism p :=
  (isToposCellLike_iff_forall_hasTrivialShape hp hY hex).2 fun _ _ _ _ hpb ↦
    hasTrivialShape_fiber_of_forall_isIso_unit_constant hp q adj_p hconst hpb

/-- **HTT Remark 7.3.6.7 for ∞-topoi with enough points (with generating family `A`).**
Let `p : X ⟶ Y` be a proper geometric morphism to an ∞-topos `Y` with enough points, a geometric
morphism `q : Y ⟶ 𝒮`, and pullbacks along points (`hex`), and let `A` generate `Y` under small
colimits. Then `p` is cell-like if and only if for every `U ∈ A` and every `q_U : Y_{/U} ⟶ 𝒮`,
the slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (hY : HasEnoughPoints Y)
    (hex : ∀ x : InfinityToposPoint Y, ∃ (X' : SSet.{u + 1})
      (q' : GeometricMorphism.{u, u + 1} X' X) (s : GeometricMorphism.{u, u + 1} X' spaces.{u}),
      IsToposFiberProduct q' s p x)
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  refine ⟨fun h U _ q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike p h U q_U,
    fun h ↦ isToposCellLike_of_forall_isIso_unit_constant_of_hasEnoughPoints hp q hY hex adj_p ?_⟩
  exact (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
    p q adj_p hA).1 h

/-- **HTT Remark 7.3.6.7 for ∞-topoi with enough points (all objects `U ∈ Y`).** -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasEnoughPoints
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (hY : HasEnoughPoints Y)
    (hex : ∀ x : InfinityToposPoint Y, ∃ (X' : SSet.{u + 1})
      (q' : GeometricMorphism.{u, u + 1} X' X) (s : GeometricMorphism.{u, u + 1} X' spaces.{u}),
      IsToposFiberProduct q' s p x) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  have hUniv : GeneratesUnderSmallColimits.{u} (Set.univ : Set (Y _⦋0⦌)) := fun P hP _ ↦ by
    apply top_le_iff.mp
    intro d x _
    exact (mem_fullSubcategory_obj P x).2 fun a ↦ hP _ trivial
  refine (isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits
    hp q hY hex hUniv).trans ?_
  exact ⟨fun h U q_U ↦ h U trivial q_U, fun h U _ q_U ↦ h U q_U⟩

/-- **HTT Remark 7.3.6.7 for sheaves on a `T1Space` with enough points (unconditional: no
point-pullback or terminal-morphism hypothesis).** -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_t1Space
    {T : Type (u + 1)} [TopologicalSpace T] [Small.{u} T] [T1Space T]
    {p : GeometricMorphism.{u, u + 1} X (sheavesOfSpace T spaces.{u} : SSet.{u + 1})}
    (hp : IsProperGeometricMorphism p)
    (hT : HasEnoughPoints (sheavesOfSpace T spaces.{u} : SSet.{u + 1}))
    {A : Set ((sheavesOfSpace T spaces.{u} : SSet.{u + 1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : (sheavesOfSpace T spaces.{u} : SSet.{u + 1}).Quasicategory :=
    p.targetTopos.quasicategory_ambient
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  refine ⟨fun h U _ q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike p h U q_U,
    fun h ↦ (isToposCellLike_iff_of_t1Space hp hT).2 fun _ _ _ _ hpb ↦ ?_⟩
  exact hasTrivialShape_fiber_of_forall_isIso_unit_constant hp
    (sheafGlobalSectionsGeometricMorphism T) adj_p
    ((forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
      p (sheafGlobalSectionsGeometricMorphism T) adj_p hA).1 h) hpb

/-- **HTT Remark 7.3.6.7 for any proper geometric morphism into sheaves on a paracompact Hausdorff
space of finite covering dimension (completely unconditional).** -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_hasCoveringDimLE
    {T : Type u} [TopologicalSpace T] [T2Space T] [ParacompactSpace T]
    {n : ℕ} (hT : HasCoveringDimLE T n)
    {p : GeometricMorphism.{u, u + 1} X (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})}
    (hp : IsProperGeometricMorphism p)
    {A : Set ((sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  have : T1Space (ULift.{u + 1} T) := Homeomorph.ulift.symm.t1Space
  have hEnough : HasEnoughPoints (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}) :=
    hasEnoughPoints_sheavesOfSpace_iff.2 hT.hypercompletion_eq_top_of_paracompactSpace
  exact isToposCellLike_iff_forall_isShapeEquivalence_slice_of_t1Space hp hEnough hA

end Biconditionals

/-! ### Section 6: Unconditional forms and base change

The geometric morphism `q : Y ⟶ 𝒮` always exists (HTT Proposition 6.3.4.1,
`IsInfinityTopos.nonempty_geometricMorphism_to_spaces`) and is unique up to homotopy, and pullbacks
of geometric morphisms exist in `RTop` (HTT Proposition 6.3.4.6, `exists_isToposFiberProduct`).
So the auxiliary `q` and the point-pullback hypothesis `hex` above can be dropped. -/

section Unconditional

variable {X Y : SSet.{u + 1}}

/-- The full subcategory of `U ∈ Y` whose slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape
equivalence is stable under small colimits (no auxiliary `q : Y ⟶ 𝒮`). -/
theorem isStableUnderSmallColimits_isShapeEquivalence_slice'
    (p : GeometricMorphism.{u, u + 1} X Y) :
    IsStableUnderSmallColimits.{u} (C := Y)
      (fun U ↦ ∀ q_U : GeometricMorphism.{u, u + 1}
          (sliceOver (HomotopyCategory.objEquiv U)) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p (HomotopyCategory.objEquiv U))
          q_U) := by
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  exact isStableUnderSmallColimits_isShapeEquivalence_slice p q

/-- **Colimit-generator reduction (HTT Remark 7.3.6.7, parenthetical clause), unconditional.**
For any geometric morphism `p : X ⟶ Y` and any collection `A` generating `Y` under small colimits,
the slice morphisms `X_{/p^* U} ⟶ Y_{/U}` are shape equivalences for all `U ∈ A` if and only if
they are shape equivalences for all `U ∈ Y`. -/
theorem forall_isShapeEquivalence_slice_iff_of_generatesUnderSmallColimits
    (p : GeometricMorphism.{u, u + 1} X Y)
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    (∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
      ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  exact forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff p q hA

/-- The set of all objects generates an ∞-topos under small colimits. -/
theorem generatesUnderSmallColimits_univ (Y : SSet.{u + 1}) [Y.Quasicategory] :
    GeneratesUnderSmallColimits.{u} (Set.univ : Set (Y _⦋0⦌)) := fun P hP _ ↦ by
  apply top_le_iff.mp
  intro d x _
  exact (mem_fullSubcategory_obj P x).2 fun a ↦ hP _ trivial

/-- **All slice shape equivalences iff the unit is invertible on constant sheaves.** For any
geometric morphism `p : X ⟶ Y` and any `q : Y ⟶ 𝒮`, every slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a
shape equivalence if and only if the unit `q^* K ⟶ p_* p^* q^* K` is an isomorphism for every
space `K`. -/
theorem forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward) :
    (∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) ↔
      ∀ K : spaces.{u}.HomotopyCategory,
        IsIso (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K)) := by
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  refine Iff.trans ⟨fun h U _ q_U ↦ h U q_U, fun h U q_U ↦ h U trivial q_U⟩
    (forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits_iff_forall_isIso_unit_constant
      p q adj_p (generatesUnderSmallColimits_univ Y))

/-- **Base change of the constant-sheaf unit condition.** Let `p : X ⟶ Y` be proper and let
`X'` be the fiber product of `p` and an arbitrary geometric morphism `g : Y' ⟶ Y` in `RTop`, with
projection `p' : X' ⟶ Y'`. If the unit of `p` is invertible on every constant sheaf `q^* K` of `Y`,
then the unit of `p'` is invertible on every constant sheaf `q'^* K` of `Y'`. -/
theorem forall_isIso_unit_constant_of_isToposFiberProduct
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (hconst : ∀ K : spaces.{u}.HomotopyCategory,
      IsIso (adj_p.unit.app ((mapHomotopyCategory q.inverseImage).obj K)))
    {X' Y' : SSet.{u + 1}} {g : GeometricMorphism.{u, u + 1} Y' Y}
    {g' : GeometricMorphism.{u, u + 1} X' X} {p' : GeometricMorphism.{u, u + 1} X' Y'}
    (hpb : IsToposFiberProduct g' p' p g) (q' : GeometricMorphism.{u, u + 1} Y' spaces.{u})
    (adj_p' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward)
    (K : spaces.{u}.HomotopyCategory) :
    IsIso (adj_p'.unit.app ((mapHomotopyCategory q'.inverseImage).obj K)) := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : X'.Quasicategory := p'.sourceTopos.quasicategory_ambient
  have : Y'.Quasicategory := p'.targetTopos.quasicategory_ambient
  obtain ⟨σ, hσ, hT, hB, hL, hR⟩ := hpb
  induction K using HomotopyCategory.rec with | mk K => ?_
  have hcomp : AreHomotopic (g.comp q).inverseImage q'.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage (g.comp q) q').1
      (areHomotopic_pushforward_spaces (g.comp q) q')
  obtain ⟨i⟩ := hcomp.nonempty_iso_app K
  have hpb_iso : IsIso (adj_p'.unit.app
      ((mapHomotopyCategory g.inverseImage).obj
        ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K)))) :=
    (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL hR adj_p adj_p'
      ((mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk K))).1
      (by
        have := hconst (HomotopyCategory.mk K)
        infer_instance)
  exact (NatTrans.isIso_app_iff_of_iso adj_p'.unit i).1 hpb_iso

/-- **The hypothesis of HTT Remark 7.3.6.7 is stable under base change.** Let `p : X ⟶ Y` be
proper and suppose every slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. Then for every
pullback square in `RTop` along any geometric morphism `g : Y' ⟶ Y`, with projection
`p' : X' ⟶ Y'`, every slice morphism `X'_{/p'^* V} ⟶ Y'_{/V}` is a shape equivalence. -/
theorem forall_isShapeEquivalence_slice_of_isToposFiberProduct
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    {X' Y' : SSet.{u + 1}} {g : GeometricMorphism.{u, u + 1} Y' Y}
    {g' : GeometricMorphism.{u, u + 1} X' X} {p' : GeometricMorphism.{u, u + 1} X' Y'}
    (hpb : IsToposFiberProduct g' p' p g) :
    ∀ (V : Y' _⦋0⦌) (q_V : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p' V) q_V := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  have : X'.Quasicategory := p'.sourceTopos.quasicategory_ambient
  have : Y'.Quasicategory := p'.targetTopos.quasicategory_ambient
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  obtain ⟨q'⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p'.targetTopos
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  obtain ⟨adj_p'⟩ := p'.adjunction.nonempty_adjunction
  exact (forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant p' q' adj_p').2
    (forall_isIso_unit_constant_of_isToposFiberProduct hp q adj_p
      ((forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant p q adj_p).1 h) hpb
      q' adj_p')

/-- **Converse of HTT Remark 7.3.6.7 for bases with enough points (unconditional).** If
`p : X ⟶ Y` is proper, `Y` has enough points, and every slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a
shape equivalence, then `p` is cell-like. -/
theorem isToposCellLike_of_forall_isShapeEquivalence_slice
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hY : HasEnoughPoints Y)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) :
    IsToposCellLike IsProperGeometricMorphism p := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_ambient
  have : Y.Quasicategory := p.targetTopos.quasicategory_ambient
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  exact isToposCellLike_of_forall_isIso_unit_constant_of_hasEnoughPoints hp q hY
    (fun x ↦ exists_isToposFiberProduct p x) adj_p
    ((forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant p q adj_p).1 h)

/-- **Converse of HTT Remark 7.3.6.7 for bases covered by ∞-topoi with enough points.** Let
`p : X ⟶ Y` be proper and suppose that every slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape
equivalence. Let `g_i : Y_i ⟶ Y` be a family of geometric morphisms whose inverse images jointly
detect equivalences in `Y`, with every `Y_i` having enough points. Then `p` is cell-like.

The family of all points of `Y` (each `Y_i = 𝒮`) recovers
`isToposCellLike_of_forall_isShapeEquivalence_slice`.
Since the inverse images of the `g_i` jointly detect equivalences and each `Y_i` is hypercomplete,
`Y` is hypercomplete. -/
theorem isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    {ι : Type*} {Yi : ι → SSet.{u + 1}} (g : ∀ i, GeometricMorphism.{u, u + 1} (Yi i) Y)
    (hg : ∀ ⦃x y : Y _⦋0⦌⦄ (f : Edge x y),
      (∀ i, IsIso (homMk (f.map (g i).inverseImage))) → IsIso (homMk f))
    (hYi : ∀ i, HasEnoughPoints (Yi i)) :
    IsToposCellLike IsProperGeometricMorphism p := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  obtain ⟨adj⟩ := p.adjunction.nonempty_adjunction
  refine ⟨hp, (hasFullyFaithfulInverseImage_iff_isIso_unit p adj).2 fun F ↦ ?_⟩
  induction F using HomotopyCategory.rec with | mk F => ?_
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk F))
  rw [← hf]
  refine hg f fun i ↦ ?_
  obtain ⟨X', g', p', hpb⟩ := exists_isToposFiberProduct p (g i)
  obtain ⟨σ, hσ, hT, hB, hL, hR⟩ := id hpb
  have : X'.Quasicategory := p'.leftExact.2.1
  have : (Yi i).Quasicategory := p'.leftExact.1
  have hp' : IsProperGeometricMorphism p' :=
    isProperGeometricMorphism_of_isPullbackSquare σ hσ hL hR hp
  have hcl : IsToposCellLike IsProperGeometricMorphism p' :=
    isToposCellLike_of_forall_isShapeEquivalence_slice hp' (hYi i)
      (forall_isShapeEquivalence_slice_of_isToposFiberProduct hp h hpb)
  obtain ⟨adj'⟩ := p'.adjunction.nonempty_adjunction
  have hunit := (hasFullyFaithfulInverseImage_iff_isIso_unit p' adj').1 hcl.2
    ((mapHomotopyCategory (g i).inverseImage).obj (HomotopyCategory.mk F))
  have := (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL hR adj adj'
    (HomotopyCategory.mk F)).2 hunit
  rwa [← hf] at this

/-- **HTT Remark 7.3.6.7 for bases with enough points, with a generating family (unconditional).**
Let `p : X ⟶ Y` be a proper geometric morphism, suppose that `Y` has enough points, and let `A`
generate `Y` under small colimits. Then `p` is cell-like if and only if for every `U ∈ A` the slice
morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. -/
theorem isToposCellLike_iff_forall_mem_isShapeEquivalence_slice
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hY : HasEnoughPoints Y) {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  exact isToposCellLike_iff_forall_isShapeEquivalence_slice_of_generatesUnderSmallColimits hp q hY
    (fun x ↦ exists_isToposFiberProduct p x) hA

/-- **HTT Remark 7.3.6.7 for bases with enough points (unconditional).** A proper geometric
morphism `p : X ⟶ Y` into an ∞-topos with enough points is cell-like if and only if for every
`U ∈ Y` the slice morphism `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hY : HasEnoughPoints Y) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  ⟨fun h U q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike p h U q_U,
    isToposCellLike_of_forall_isShapeEquivalence_slice hp hY⟩

/-- **Base change of cell-like morphisms onto bases with enough points (HTT Remark 7.3.6.8, special
case).** Let `p : X ⟶ Y` be cell-like and let `X'` be its pullback along any geometric morphism
`g : Y' ⟶ Y` in `RTop`. If `Y'` has enough points, then `p' : X' ⟶ Y'` is cell-like. -/
theorem isToposCellLike_of_isToposFiberProduct_of_hasEnoughPoints
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsToposCellLike IsProperGeometricMorphism p)
    {X' Y' : SSet.{u + 1}} {g : GeometricMorphism.{u, u + 1} Y' Y}
    {g' : GeometricMorphism.{u, u + 1} X' X} {p' : GeometricMorphism.{u, u + 1} X' Y'}
    (hpb : IsToposFiberProduct g' p' p g) (hY' : HasEnoughPoints Y') :
    IsToposCellLike IsProperGeometricMorphism p' := by
  obtain ⟨σ, hσ, -, -, hL, hR⟩ := id hpb
  have hp' : IsProperGeometricMorphism p' :=
    isProperGeometricMorphism_of_isPullbackSquare σ hσ hL hR hp.1
  exact isToposCellLike_of_forall_isShapeEquivalence_slice hp' hY'
    (forall_isShapeEquivalence_slice_of_isToposFiberProduct hp.1
      (fun U q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike p hp U q_U) hpb)

end Unconditional

end

end HigherToposTheory.CellLikeSliceShapeEquivalence
