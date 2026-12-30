module

public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.TopologicalProperMaps

import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Classical proper base change bridge (HTT Remark 7.3.1.19)

This module formalizes the formal deduction in
[HTT Remark 7.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=774)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed pp. 756–757 / PDF pp. 774–775), bridging
nonabelian proper base change (HTT Corollary 7.3.1.18) to truncated sheaves, Eilenberg–MacLane
objects, sheaf cohomology, homotopy sheaves, full-subcategory descent, and the classical stalk
formula on fibers.

## Structure

1. **Full-subcategory descent of left adjointability**: given a left adjointable square of
   ordinary categories and object properties preserved by all four functors and both left adjoints,
   the induced square on the full subcategories is again left adjointable
   (`isLeftAdjointable_fullSubcategory`). For a left adjointable square of quasicategories,
   `pushPullNatIso` extracts the Beck–Chevalley natural isomorphism on homotopy categories.
2. **Preservation by geometric morphisms**: for any geometric morphism `f : X ⟶ Y` of ∞-topoi,
   `f.inverseImage` preserves final objects, `k`-truncated objects, `n`-connective morphisms and
   objects (in every degree `n : WithBot (WithTop ℕ)`, including `-1` and `∞`), and degree-`n`
   Eilenberg–MacLane objects (`isEilenbergMacLaneObject_inverseImage`,
   `eilenbergMacLaneInverseImage`); `f.pushforward` preserves final objects and `k`-truncated
   objects.
3. **General ∞-topos proper base change bridge**: from any left adjointable square of geometric
   morphisms of ∞-topoi (the conclusion of Corollary 7.3.1.18), we deduce:
   - left adjointability restricted to `k`-truncated objects for every `k : ℤ`
     (`isLeftAdjointable_truncatedObjects`),
   - preservation of degree-`n` Eilenberg–MacLane objects together with a pointed Beck–Chevalley
     base-change isomorphism `q^*(p_* K) ≅ p'_*((q')^* K)` (`eilenbergMacLane_baseChange`),
   - canonical base-change bijections on Hom-sets and global-section sheaf cohomology
     `Hom(1, q^*(p_* K)) ≃ Hom(1, (q')^* K)` (`globalSections_cohomology_baseChange_equiv`),
   - compatibility with sphere homotopy groups (`homotopySheaf_inverseImage_baseChange`).
4. **Topological pullback stability and unconditional closed-embedding / stalk-formula
   specialization**:
   - Pullback stability of `T2Space`, `LocallyCompactSpace`, and `IsProperMap` for fiber products
     of locally compact Hausdorff spaces (`t2Space_pullbackSpace`, `locallyCompactSpace_pullbackSpace`,
     `isProperMap_pullbackFst`, and general `TopCat` pullback versions).
   - Conditional specialization to arbitrary pullback squares of locally compact Hausdorff spaces
     assuming Corollary 7.3.1.18 (`topological_eilenbergMacLane_baseChange`,
     `topological_cohomology_baseChange_equiv`).
   - **Unconditional** specialization on `origin/main` to closed embeddings: for `spaces` (via
     `isLeftAdjointableSquare_sheafDirectImage_spaces`), closed-embedding base change and the
     classical point-fiber stalk formulas `pointFiber_eilenbergMacLane_stalk_formula` and
     `pointFiber_cohomology_stalk_equiv`; for general coefficient quasicategories `C` admitting
     small limits and left exact filtered colimits (via `isLeftAdjointableSquare_sheafDirectImage`),
     closed-embedding base change on preserved full subcategories
     (`closedEmbedding_fullSubcategory_baseChange`).

## Comparison with the printed statement

Printed HTT Remark 7.3.1.19 also sketches passing to the unbounded derived ∞-category
`C = N(A°)` of chain complexes of abelian groups (using a combinatorial model structure on chain
complexes and compact generation of `C`), identifying `D^+(Z)` as a full subcategory of
`hShv(Z; C)`, and applying Corollary 7.3.1.18 in full generality (for arbitrary continuous base
change `q : Y' → Y`). Because Corollary 7.3.1.18 for non-closed-embedding `q` and the model
category of unbounded chain complexes of abelian groups are not yet mounted on `origin/main`,
row `7.3.1.19` in `docs/ledger.csv` remains `planned` with a `Partial:` note recording what is
proved here and what remains.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one curry_arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ClassicalProperBaseChangeBridge

noncomputable section

/-! ### Section 1: Full-subcategory descent and Beck–Chevalley isomorphism -/

section OrdinaryDescent

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C' : Type u₁} [Category.{v₁} C']
variable {D' : Type u₂} [Category.{v₂} D']
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]

/-- Restrict an adjunction `L ⊣ R` to full subcategories determined by object properties preserved
by both `L` and `R`. -/
@[expose]
def restrictAdjunction {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
    {PC : ObjectProperty C} {PD : ObjectProperty D}
    (hL : ∀ d, PD d → PC (L.obj d)) (hR : ∀ c, PC c → PD (R.obj c)) :
    PC.lift (PD.ι ⋙ L) (fun d ↦ hL d.obj d.property) ⊣
      PD.lift (PC.ι ⋙ R) (fun c ↦ hR c.obj c.property) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun d ↦ ObjectProperty.homMk (adj.unit.app d.obj)
          naturality := fun _ _ f ↦ by
            ext
            exact adj.unit.naturality f.hom }
      counit :=
        { app := fun c ↦ ObjectProperty.homMk (adj.counit.app c.obj)
          naturality := fun _ _ f ↦ by
            ext
            exact adj.counit.naturality f.hom }
      left_triangle := by
        ext d
        simp
      right_triangle := by
        ext c
        simp }

/-- **Full-subcategory descent of left adjointability.** Let `η : q' ⋙ p ≅ p' ⋙ q` be a left
adjointable square of ordinary categories with left adjoints `adj : qL ⊣ q` and `adj' : q'L ⊣ q'`.
If object properties `PC', PD', PC, PD` are preserved by `p', q', p, q, qL, q'L`, then the induced
square on the full subcategories is left adjointable.

This captures the formal step in HTT Remark 7.3.1.19 restricting left adjointability from an
ambient homotopy category (such as `hShv(-; C)`) to a full subcategory (such as `D^+(-)` or
`k`-truncated objects). -/
theorem isLeftAdjointable_fullSubcategory
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ≅ p' ⋙ q)
    (hAdj : IsLeftAdjointable η)
    (PC' : ObjectProperty C') (PD' : ObjectProperty D')
    (PC : ObjectProperty C) (PD : ObjectProperty D)
    (hp' : ∀ x, PC' x → PC (p'.obj x))
    (hq' : ∀ x, PC' x → PD' (q'.obj x))
    (hp : ∀ x, PD' x → PD (p.obj x))
    (hq : ∀ x, PC x → PD (q.obj x))
    (hqL : ∀ x, PD x → PC (qL.obj x))
    (hq'L : ∀ x, PD' x → PC' (q'L.obj x)) :
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PC'.FullSubcategory ↦
          ObjectProperty.isoMk PD (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PD'.lift (PC'.ι ⋙ q') (fun x ↦ hq' x.obj x.property) ⋙
            PD.lift (PD'.ι ⋙ p) (fun x ↦ hp x.obj x.property) ≅
          PC.lift (PC'.ι ⋙ p') (fun x ↦ hp' x.obj x.property) ⋙
            PD.lift (PC.ι ⋙ q) (fun x ↦ hq x.obj x.property)) := by
  have hIso : IsIso (pushPullTransform adj adj' η.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η).1 hAdj
  let adjR := restrictAdjunction adj hqL hq
  let adj'R := restrictAdjunction adj' hq'L hq'
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adjR adj'R]
  rw [NatTrans.isIso_iff_isIso_app]
  intro x
  have hx : IsIso ((pushPullTransform adj adj' η.hom).app x.obj) := inferInstance
  refine ⟨⟨ObjectProperty.homMk (inv ((pushPullTransform adj adj' η.hom).app x.obj)), ?_, ?_⟩⟩
  · ext
    have h := IsIso.hom_inv_id ((pushPullTransform adj adj' η.hom).app x.obj)
    dsimp [pushPullTransform, adjR, adj'R, restrictAdjunction] at h ⊢
    simpa [Category.assoc] using h
  · ext
    simp [pushPullTransform, adjR, adj'R, restrictAdjunction]

end OrdinaryDescent

section QuasicategoryMate

variable {C' D' C D : SSet.{u}}
variable {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}

/-- The Beck–Chevalley natural isomorphism
`mapHomotopyCategory p ⋙ qL ≅ q'L ⋙ mapHomotopyCategory p'`
extracted from a left adjointable square of quasicategories and chosen homotopy-category left
adjoints. -/
def pushPullNatIso {qL : D.HomotopyCategory ⥤ C.HomotopyCategory}
    {q'L : D'.HomotopyCategory ⥤ C'.HomotopyCategory}
    (adj : qL ⊣ mapHomotopyCategory q) (adj' : q'L ⊣ mapHomotopyCategory q')
    {η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q}
    (hAdj : IsLeftAdjointableSquare η) :
    mapHomotopyCategory p ⋙ qL ≅ q'L ⋙ mapHomotopyCategory p' := by
  haveI : IsIso (pushPullTransform adj adj' η.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' η).1 hAdj
  exact asIso (pushPullTransform adj adj' η.hom)

theorem pushPullNatIso_hom {qL : D.HomotopyCategory ⥤ C.HomotopyCategory}
    {q'L : D'.HomotopyCategory ⥤ C'.HomotopyCategory}
    (adj : qL ⊣ mapHomotopyCategory q) (adj' : q'L ⊣ mapHomotopyCategory q')
    {η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q}
    (hAdj : IsLeftAdjointableSquare η) :
    (pushPullNatIso adj adj' hAdj).hom = pushPullTransform adj adj' η.hom := by
  simp [pushPullNatIso]

/-- Component of the Beck–Chevalley isomorphism at an object `x : D' _⦋0⦌`, for chosen
quasicategory left adjoints `qL ⊣ q` and `q'L ⊣ q'`. -/
def pushPullObjIso {qL : D ⟶ C} {q'L : D' ⟶ C'}
    (adj : mapHomotopyCategory qL ⊣ mapHomotopyCategory q)
    (adj' : mapHomotopyCategory q'L ⊣ mapHomotopyCategory q')
    {η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q}
    (hAdj : IsLeftAdjointableSquare η) (x : D' _⦋0⦌) :
    HomotopyCategory.mk (qL.app (op ⦋0⦌) (p.app (op ⦋0⦌) x)) ≅
      HomotopyCategory.mk (p'.app (op ⦋0⦌) (q'L.app (op ⦋0⦌) x)) :=
  (pushPullNatIso adj adj' hAdj).app (HomotopyCategory.mk x)

/-- Naturality of the Beck–Chevalley object isomorphism on any edge `e : Edge x y` in `D'`. -/
theorem pushPullObjIso_naturality {qL : D ⟶ C} {q'L : D' ⟶ C'}
    (adj : mapHomotopyCategory qL ⊣ mapHomotopyCategory q)
    (adj' : mapHomotopyCategory q'L ⊣ mapHomotopyCategory q')
    {η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q}
    (hAdj : IsLeftAdjointableSquare η) {x y : D' _⦋0⦌} (e : Edge x y) :
    homMk ((e.map p).map qL) ≫ (pushPullObjIso adj adj' hAdj y).hom =
      (pushPullObjIso adj adj' hAdj x).hom ≫ homMk ((e.map q'L).map p') :=
  (pushPullNatIso adj adj' hAdj).hom.naturality (homMk e)

end QuasicategoryMate

/-! ### Section 2: Geometric morphisms preserve truncation, connectivity, and Eilenberg–MacLane objects -/

section GeometricPreservation

variable {X Y : SSet.{u + 1}}

/-- Helper: every ∞-topos admits all finite infinity-limits in the shape required by
`IsLeftExact.isTruncatedObject_map`. -/
private theorem exists_isInfinityLimit_of_isInfinityTopos (hX : IsInfinityTopos.{u, u + 1} X)
    {K : SSet.{u + 1}} (hK : K.Finite) (p : K ⟶ X) :
    ∃ c, IsInfinityLimit p c := by
  have := hX.quasicategory_ambient
  have := hK
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram K p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 (by
      rw [Equiv.apply_symm_apply]
      exact hlim)⟩

/-- The inverse image of a geometric morphism preserves final objects. -/
theorem isFinal_inverseImage (f : GeometricMorphism.{u, u + 1} X Y) {t : Y _⦋0⦌}
    (ht : IsFinal Y t) :
    IsFinal X (f.inverseImage.app (op ⦋0⦌) t) :=
  f.leftExact.isFinal_image ht

/-- The pushforward of a geometric morphism is left exact. -/
theorem isLeftExact_pushforward (f : GeometricMorphism.{u, u + 1} X Y) :
    IsLeftExact f.pushforward :=
  f.adjunction.isLeftExact_right f.sourceTopos.admitsFiniteColimits_op

/-- The pushforward of a geometric morphism preserves final objects. -/
theorem isFinal_pushforward (f : GeometricMorphism.{u, u + 1} X Y) {t : X _⦋0⦌}
    (ht : IsFinal X t) :
    IsFinal Y (f.pushforward.app (op ⦋0⦌) t) :=
  (isLeftExact_pushforward f).isFinal_image ht

/-- The inverse image of a geometric morphism preserves `k`-truncated objects for every `k : ℤ`. -/
theorem isTruncatedObject_inverseImage (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ)
    {y : Y _⦋0⦌} (hy : IsTruncatedObject k y) :
    IsTruncatedObject k (f.inverseImage.app (op ⦋0⦌) y) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.leftExact.isTruncatedObject_map
    (fun _ hK p ↦ exists_isInfinityLimit_of_isInfinityTopos f.targetTopos hK p) k hy

/-- The pushforward of a geometric morphism preserves `k`-truncated objects for every `k : ℤ`. -/
theorem isTruncatedObject_pushforward (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ)
    {x : X _⦋0⦌} (hx : IsTruncatedObject k x) :
    IsTruncatedObject k (f.pushforward.app (op ⦋0⦌) x) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact (isLeftExact_pushforward f).isTruncatedObject_map
    (fun _ hK p ↦ exists_isInfinityLimit_of_isInfinityTopos f.sourceTopos hK p) k hx

/-- The inverse image of a geometric morphism preserves `n`-connective morphisms in every degree
`n : WithBot (WithTop ℕ)` (including `-1`, every natural number, and `∞`). -/
theorem isNConnective_inverseImage (f : GeometricMorphism.{u, u + 1} X Y)
    (n : WithBot (WithTop ℕ)) {x y : Y _⦋0⦌} {g : Edge x y} (hg : IsNConnective n g) :
    IsNConnective n (g.map f.inverseImage) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  have hEff : ∀ ⦃a b : Y _⦋0⦌⦄ (e : Edge a b),
      IsEffectiveEpimorphism e → IsEffectiveEpimorphism (e.map f.inverseImage) :=
    fun _ _ _ he ↦ f.adjunction.isEffectiveEpimorphism_map f.leftExact he
  cases n with
  | bot => exact isNConnective_bot _
  | coe n =>
    cases n with
    | top =>
      refine isNConnective_top_iff.2 fun m ↦ ?_
      exact f.targetTopos.connectivityAmbient.isNConnective_map_of_isLeftExact
        f.sourceTopos.connectivityAmbient f.leftExact hEff m (isNConnective_top_iff.1 hg m)
    | coe m =>
      exact f.targetTopos.connectivityAmbient.isNConnective_map_of_isLeftExact
        f.sourceTopos.connectivityAmbient f.leftExact hEff m hg

/-- The inverse image of a geometric morphism preserves `n`-connective objects in every degree
`n : WithBot (WithTop ℕ)`. -/
theorem isNConnectiveObject_inverseImage (f : GeometricMorphism.{u, u + 1} X Y)
    (n : WithBot (WithTop ℕ)) {y : Y _⦋0⦌} (hy : IsNConnectiveObject n y) :
    IsNConnectiveObject n (f.inverseImage.app (op ⦋0⦌) y) := by
  obtain ⟨t, e, ht, he⟩ := isNConnectiveObject_iff_exists.1 hy
  exact isNConnectiveObject_iff_exists.2
    ⟨f.inverseImage.app (op ⦋0⦌) t, e.map f.inverseImage,
      isFinal_inverseImage f ht, isNConnective_inverseImage f n he⟩

/-- Endpoints of an arrow object after postcomposition `(ihom Δ[1]).map F`. -/
private theorem arrowEndpoint_ihom_map {C D : SSet.{v}} (F : C ⟶ D) (i : Fin 2)
    (p : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    (arrowEndpoint D i).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{v})).map F).app (op ⦋0⦌) p) =
      F.app (op ⦋0⦌) ((arrowEndpoint C i).app (op ⦋0⦌) p) := by
  have h : (ihom (Δ[1] : SSet.{v})).map F ≫ arrowEndpoint D i = arrowEndpoint C i ≫ F := by
    have h₁ := curry_arrowEndpoint (f := MonoidalClosed.uncurry ((ihom (Δ[1] : SSet.{v})).map F)) i
    have h₂ := curry_arrowEndpoint (f := MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{v})).obj C))) i
    rw [MonoidalClosed.curry_uncurry] at h₁ h₂
    rw [Category.id_comp] at h₂
    rw [h₁, h₂, Category.assoc]
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{v})).map F), MonoidalClosed.uncurry_natural_right]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) p

/-- The inverse image of a geometric morphism preserves degree-`n` Eilenberg–MacLane objects in
`Fun(Δ¹, -)`. -/
theorem isEilenbergMacLaneObject_inverseImage_arrow (f : GeometricMorphism.{u, u + 1} X Y) (n : ℕ)
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _⦋0⦌} (hp : IsEilenbergMacLaneObject n p) :
    IsEilenbergMacLaneObject n
      (((ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage).app (op ⦋0⦌) p) := by
  rw [isEilenbergMacLaneObject_iff] at hp ⊢
  rw [arrowEndpoint_ihom_map, arrowEndpoint_ihom_map]
  exact ⟨isFinal_inverseImage f hp.1,
    isTruncatedObject_inverseImage f (n : ℤ) hp.2.1,
    isNConnectiveObject_inverseImage f ((n : WithTop ℕ) : WithBot (WithTop ℕ)) hp.2.2⟩

/-- The inverse image of a geometric morphism preserves degree-`n` Eilenberg–MacLane objects
presented as pointed edges `e : t ⟶ y`. -/
theorem isEilenbergMacLaneObject_inverseImage (f : GeometricMorphism.{u, u + 1} X Y) (n : ℕ)
    {t y : Y _⦋0⦌} {e : Edge t y} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map f.inverseImage)) := by
  rw [isEilenbergMacLaneObject_arrowVertexOfEdge_iff] at he ⊢
  exact ⟨isFinal_inverseImage f he.1,
    isTruncatedObject_inverseImage f (n : ℤ) he.2.1,
    isNConnectiveObject_inverseImage f ((n : WithTop ℕ) : WithBot (WithTop ℕ)) he.2.2⟩

/-- The functor on full subcategories of degree-`n` Eilenberg–MacLane objects induced by the
inverse image of a geometric morphism. -/
def eilenbergMacLaneInverseImage (f : GeometricMorphism.{u, u + 1} X Y) (n : ℕ) :
    (eilenbergMacLaneObjects Y n : SSet.{u + 1}) ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1}) :=
  Subcomplex.lift
    ((eilenbergMacLaneObjects Y n).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage)
    (by
      rw [eilenbergMacLaneObjects]
      exact range_le_fullSubcategory_of_vertices _ _ fun p ↦
        isEilenbergMacLaneObject_inverseImage_arrow f n
          (mem_eilenbergMacLaneObjects_iff.1 p.property))

@[reassoc]
theorem eilenbergMacLaneInverseImage_ι (f : GeometricMorphism.{u, u + 1} X Y) (n : ℕ) :
    eilenbergMacLaneInverseImage f n ≫ (eilenbergMacLaneObjects X n).ι =
      (eilenbergMacLaneObjects Y n).ι ≫
        (ihom (Δ[1] : SSet.{u + 1})).map f.inverseImage :=
  Subcomplex.lift_ι _ _

end GeometricPreservation

/-! ### Section 3: General ∞-topos proper base change bridge -/

section GeneralToposBridge

variable {X' X Y' Y : SSet.{u + 1}}
variable (p : GeometricMorphism.{u, u + 1} X Y)
variable (q : GeometricMorphism.{u, u + 1} Y' Y)
variable (p' : GeometricMorphism.{u, u + 1} X' Y')
variable (q' : GeometricMorphism.{u, u + 1} X' X)

/-- A left-adjointable square of geometric morphisms of ∞-topoi restricts to a left-adjointable
square on the homotopy categories of `k`-truncated objects for every `k : ℤ` (in particular,
`k = 0` gives discrete sheaves). -/
theorem isLeftAdjointable_truncatedObjects
    {η : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward}
    (hAdj : IsLeftAdjointableSquare η) (k : ℤ) :
    let PX' := truncatedObjectProperty k X'
    let PX := truncatedObjectProperty k X
    let PY' := truncatedObjectProperty k Y'
    let PY := truncatedObjectProperty k Y
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory q'.pushforward)
            (fun x ↦ isTruncatedObject_pushforward q' k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory p.pushforward)
            (fun x ↦ isTruncatedObject_pushforward p k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory p'.pushforward)
            (fun x ↦ isTruncatedObject_pushforward p' k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory q.pushforward)
            (fun x ↦ isTruncatedObject_pushforward q k x.property)) := by
  have := q.sourceTopos.quasicategory_ambient
  have := q.targetTopos.quasicategory_ambient
  have := q'.sourceTopos.quasicategory_ambient
  have := q'.targetTopos.quasicategory_ambient
  obtain ⟨adjQ⟩ := q.adjunction.nonempty_adjunction
  obtain ⟨adjQ'⟩ := q'.adjunction.nonempty_adjunction
  exact isLeftAdjointable_fullSubcategory adjQ adjQ' η hAdj
    (truncatedObjectProperty k X') (truncatedObjectProperty k X)
    (truncatedObjectProperty k Y') (truncatedObjectProperty k Y)
    (fun x hx ↦ isTruncatedObject_pushforward p' k hx)
    (fun x hx ↦ isTruncatedObject_pushforward q' k hx)
    (fun x hx ↦ isTruncatedObject_pushforward p k hx)
    (fun x hx ↦ isTruncatedObject_pushforward q k hx)
    (fun x hx ↦ isTruncatedObject_inverseImage q k hx)
    (fun x hx ↦ isTruncatedObject_inverseImage q' k hx)

/-- **Eilenberg–MacLane proper base change (HTT Remark 7.3.1.19).**
Given a left adjointable square of geometric morphisms of ∞-topoi and a degree-`n`
Eilenberg–MacLane object `e : t ⟶ K` in `X`:
1. The inverse image `(q')^* e` is a degree-`n` Eilenberg–MacLane object in `X'`.
2. Both `q^*(p_* K)` and `p'_*((q')^* K)` are `n`-truncated objects of `Y'`, and their basepoints
   `q^*(p_* t)` and `p'_*((q')^* t)` are final objects of `Y'`.
3. The Beck–Chevalley push-pull transformation gives a canonical isomorphism of pointed objects in
   `Y'.HomotopyCategory`: `q^*(p_* K) ≅ p'_*((q')^* K)` commuting with the basepoint isomorphism
   `q^*(p_* t) ≅ p'_*((q')^* t)`. -/
theorem eilenbergMacLane_baseChange
    {η : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward}
    (hAdj : IsLeftAdjointableSquare η)
    (adjQ : mapHomotopyCategory q.inverseImage ⊣ mapHomotopyCategory q.pushforward)
    (adjQ' : mapHomotopyCategory q'.inverseImage ⊣ mapHomotopyCategory q'.pushforward)
    {n : ℕ} {t K : X _⦋0⦌} {e : Edge t K}
    (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map q'.inverseImage)) ∧
      IsTruncatedObject (n : ℤ) (q.inverseImage.app (op ⦋0⦌) (p.pushforward.app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ) (p'.pushforward.app (op ⦋0⦌) (q'.inverseImage.app (op ⦋0⦌) K)) ∧
      IsFinal Y' (q.inverseImage.app (op ⦋0⦌) (p.pushforward.app (op ⦋0⦌) t)) ∧
      IsFinal Y' (p'.pushforward.app (op ⦋0⦌) (q'.inverseImage.app (op ⦋0⦌) t)) ∧
      homMk ((e.map p.pushforward).map q.inverseImage) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map q'.inverseImage).map p'.pushforward) := by
  have he' := (isEilenbergMacLaneObject_arrowVertexOfEdge_iff e).1 he
  refine ⟨isEilenbergMacLaneObject_inverseImage q' n he,
    isTruncatedObject_inverseImage q (n : ℤ) (isTruncatedObject_pushforward p (n : ℤ) he'.2.1),
    isTruncatedObject_pushforward p' (n : ℤ) (isTruncatedObject_inverseImage q' (n : ℤ) he'.2.1),
    isFinal_inverseImage q (isFinal_pushforward p he'.1),
    isFinal_pushforward p' (isFinal_inverseImage q' he'.1),
    pushPullObjIso_naturality adjQ adjQ' hAdj e⟩

/-- **Hom-set base-change equivalence.** In any left adjointable square of geometric morphisms of
∞-topoi, for any `U : Y' _⦋0⦌` and `K : X _⦋0⦌`,
`Hom_{hY'}(U, q^*(p_* K)) ≃ Hom_{hX'}((p')^* U, (q')^* K)`. -/
def hom_baseChange_equiv
    {η : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward}
    (hAdj : IsLeftAdjointableSquare η)
    (adjQ : mapHomotopyCategory q.inverseImage ⊣ mapHomotopyCategory q.pushforward)
    (adjQ' : mapHomotopyCategory q'.inverseImage ⊣ mapHomotopyCategory q'.pushforward)
    (adjP' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward)
    (U : Y' _⦋0⦌) (K : X _⦋0⦌) :
    (HomotopyCategory.mk U ⟶
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (p.pushforward.app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk (p'.inverseImage.app (op ⦋0⦌) U) ⟶
        HomotopyCategory.mk (q'.inverseImage.app (op ⦋0⦌) K)) :=
  (Iso.homCongr (Iso.refl _) (pushPullObjIso adjQ adjQ' hAdj K)).trans
    (adjP'.homEquiv (HomotopyCategory.mk U)
      (HomotopyCategory.mk (q'.inverseImage.app (op ⦋0⦌) K))).symm

/-- **Global-section / sheaf-cohomology base-change bijection (HTT Remark 7.3.1.19).**
For any final objects `tY'` of `Y'` and `tX'` of `X'`, and any object `K` of `X` (for example a
degree-`n` Eilenberg–MacLane object `K(A, n)`, for which `Hom(1, K(A, n))` computes degree-`n`
sheaf cohomology), the Beck–Chevalley isomorphism induces a canonical bijection
`Hom_{hY'}(tY', q^*(p_* K)) ≃ Hom_{hX'}(tX', (q')^* K)`. -/
def globalSections_cohomology_baseChange_equiv
    {η : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward}
    (hAdj : IsLeftAdjointableSquare η)
    (adjQ : mapHomotopyCategory q.inverseImage ⊣ mapHomotopyCategory q.pushforward)
    (adjQ' : mapHomotopyCategory q'.inverseImage ⊣ mapHomotopyCategory q'.pushforward)
    (adjP' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward)
    {tY' : Y' _⦋0⦌} (htY' : IsFinal Y' tY')
    {tX' : X' _⦋0⦌} (htX' : IsFinal X' tX') (K : X _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (p.pushforward.app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk (q'.inverseImage.app (op ⦋0⦌) K)) := by
  letI := p'.sourceTopos.quasicategory_ambient
  have htP' : IsFinal X' (p'.inverseImage.app (op ⦋0⦌) tY') := isFinal_inverseImage p' htY'
  have hTerm1 : IsTerminal (HomotopyCategory.mk (p'.inverseImage.app (op ⦋0⦌) tY')) :=
    (((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 htP')).isTerminal_homotopyCategory).some
  have hTerm2 : IsTerminal (HomotopyCategory.mk tX') :=
    (((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 htX')).isTerminal_homotopyCategory).some
  exact (hom_baseChange_equiv p q p' q' hAdj adjQ adjQ' adjP' tY' K).trans
    (Iso.homCongr (hTerm1.uniqueUpToIso hTerm2) (Iso.refl _))

/-- **Homotopy-sheaf / higher-direct-image compatibility (HTT Remark 6.5.1.4 + 7.3.1.19).**
For any pointed morphism `e : t ⟶ K` in `X`, the inverse image `q^*` sends every degree-`m`
relative sphere homotopy group of `p_* e` to a degree-`m` relative sphere homotopy group of
`q^*(p_* e)`, while `q^*(p_* e)` is identified via the Beck–Chevalley isomorphisms with
`p'_*((q')^* e)`. -/
theorem homotopySheaf_inverseImage_baseChange
    {η : mapHomotopyCategory q'.pushforward ⋙ mapHomotopyCategory p.pushforward ≅
      mapHomotopyCategory p'.pushforward ⋙ mapHomotopyCategory q.pushforward}
    (hAdj : IsLeftAdjointableSquare η)
    (adjQ : mapHomotopyCategory q.inverseImage ⊣ mapHomotopyCategory q.pushforward)
    (adjQ' : mapHomotopyCategory q'.inverseImage ⊣ mapHomotopyCategory q'.pushforward)
    {t K : X _⦋0⦌} (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const (p.pushforward.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (p.pushforward.app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup (e.map p.pushforward) m k b) :
    IsRelativeSphereHomotopyGroup ((e.map p.pushforward).map q.inverseImage) m k
        ((b.map (pointSliceMap q.inverseImage (p.pushforward.app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id q.inverseImage (p.pushforward.app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map p.pushforward).map q.inverseImage) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map q'.inverseImage).map p'.pushforward) := by
  have := q.sourceTopos.quasicategory_ambient
  have := q.targetTopos.quasicategory_ambient
  exact ⟨q.sourceTopos.isRelativeSphereHomotopyGroup_map q.targetTopos q.adjunction q.leftExact hb,
    pushPullObjIso_naturality adjQ adjQ' hAdj e⟩

end GeneralToposBridge

/-! ### Section 4: Topological pullback stability and unconditional closed-embedding / stalk formula -/

section TopologicalStability

variable {X Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']

/-- Canonical topological fiber product `Y' ×_Y X = { (y', x) | q y' = p x }`. -/
@[expose]
def PullbackSpace (p : C(X, Y)) (q : C(Y', Y)) : Type u :=
  { z : Y' × X // q z.1 = p z.2 }

instance instTopologicalSpacePullbackSpace (p : C(X, Y)) (q : C(Y', Y)) :
    TopologicalSpace (PullbackSpace p q) :=
  instTopologicalSpaceSubtype

/-- First projection `Y' ×_Y X ⟶ Y'`. -/
@[expose]
def pullbackFst (p : C(X, Y)) (q : C(Y', Y)) : C(PullbackSpace p q, Y') :=
  ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Second projection `Y' ×_Y X ⟶ X`. -/
@[expose]
def pullbackSnd (p : C(X, Y)) (q : C(Y', Y)) : C(PullbackSpace p q, X) :=
  ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem pullbackSpace_comm (p : C(X, Y)) (q : C(Y', Y)) (z : PullbackSpace p q) :
    p (pullbackSnd p q z) = q (pullbackFst p q z) :=
  z.2.symm

/-- When `Y` is Hausdorff, the fiber product `Y' ×_Y X` is a closed subspace of `Y' × X`. -/
theorem isClosed_pullbackSpace [T2Space Y] (p : C(X, Y)) (q : C(Y', Y)) :
    IsClosed (Set.ofPred fun z : Y' × X ↦ q z.1 = p z.2) :=
  isClosed_eq (q.continuous.comp continuous_fst) (p.continuous.comp continuous_snd)

/-- The fiber product of Hausdorff spaces is Hausdorff. -/
instance t2Space_pullbackSpace [T2Space X] [T2Space Y'] (p : C(X, Y)) (q : C(Y', Y)) :
    T2Space (PullbackSpace p q) :=
  inferInstanceAs (T2Space { z : Y' × X // q z.1 = p z.2 })

/-- The fiber product of locally compact spaces over a Hausdorff base is locally compact. -/
theorem locallyCompactSpace_pullbackSpace [LocallyCompactSpace X] [LocallyCompactSpace Y']
    [T2Space Y] (p : C(X, Y)) (q : C(Y', Y)) :
    LocallyCompactSpace (PullbackSpace p q) :=
  (isClosed_pullbackSpace p q).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The canonical fiber product forms a pullback square in `TopCat`. -/
theorem isPullback_pullbackSpace (p : C(X, Y)) (q : C(Y', Y)) :
    IsPullback (TopCat.ofHom (pullbackFst p q)) (TopCat.ofHom (pullbackSnd p q))
      (TopCat.ofHom q) (TopCat.ofHom p) :=
  IsPullback.of_isLimit (TopCat.pullbackConeIsLimit (TopCat.ofHom q) (TopCat.ofHom p))

/-- Stability of proper maps under topological pullback (`PullbackSpace`). -/
theorem isProperMap_pullbackFst {p : C(X, Y)} (hp : IsProperMap p) (q : C(Y', Y)) :
    IsProperMap (pullbackFst p q) :=
  TopologicalProperMaps.isProperMap_of_isPullback (isPullback_pullbackSpace p q) hp

/-- Stability of proper maps along any pullback square in `TopCat`. -/
theorem isProperMap_of_isPullback_topCat {X Y Z W : TopCat.{u}}
    {p : X ⟶ Y} {q : Z ⟶ Y} {p' : W ⟶ Z} {q' : W ⟶ X}
    (h : IsPullback p' q' q p) (hp : IsProperMap p) :
    IsProperMap p' :=
  TopologicalProperMaps.isProperMap_of_isPullback h hp

/-- Stability of `T2Space` along any pullback square in `TopCat`. -/
theorem t2Space_of_isPullback_topCat {X Y Z W : TopCat.{u}} [T2Space X] [T2Space Z]
    {p : X ⟶ Y} {q : Z ⟶ Y} {p' : W ⟶ Z} {q' : W ⟶ X}
    (h : IsPullback p' q' q p) :
    T2Space W := by
  have hModel : IsPullback (TopCat.pullbackFst q p) (TopCat.pullbackSnd q p) q p :=
    IsPullback.of_isLimit (TopCat.pullbackConeIsLimit q p)
  exact (TopCat.homeoOfIso (h.isoIsPullback _ _ hModel)).symm.t2Space

/-- Stability of `LocallyCompactSpace` along any pullback square of locally compact spaces over a
Hausdorff base in `TopCat`. -/
theorem locallyCompactSpace_of_isPullback_topCat {X Y Z W : TopCat.{u}}
    [LocallyCompactSpace X] [LocallyCompactSpace Z] [T2Space Y]
    {p : X ⟶ Y} {q : Z ⟶ Y} {p' : W ⟶ Z} {q' : W ⟶ X}
    (h : IsPullback p' q' q p) :
    LocallyCompactSpace W := by
  have hModel : IsPullback (TopCat.pullbackFst q p) (TopCat.pullbackSnd q p) q p :=
    IsPullback.of_isLimit (TopCat.pullbackConeIsLimit q p)
  have hClosed : IsClosed (Set.ofPred fun z : Z × X ↦ q.hom z.1 = p.hom z.2) :=
    isClosed_eq (q.hom.continuous.comp continuous_fst) (p.hom.continuous.comp continuous_snd)
  have : LocallyCompactSpace { z : Z × X // q.hom z.1 = p.hom z.2 } :=
    hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact (TopCat.homeoOfIso (h.isoIsPullback _ _ hModel)).isClosedEmbedding.locallyCompactSpace

end TopologicalStability

section TopologicalBaseChange

variable {X Y Y' X' : Type (u + 1)}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace X']
  [Small.{u} X] [Small.{u} Y] [Small.{u} Y'] [Small.{u} X']

/-- **Topological specialization of HTT Remark 7.3.1.19 (conditional on Corollary 7.3.1.18).**
Given a commuting square of small topological spaces whose `Shv(-)` direct-image square is left
adjointable (the conclusion of HTT Corollary 7.3.1.18), left adjointability descends to
`k`-truncated sheaves for every `k : ℤ`. -/
theorem topological_truncatedObjects_baseChange
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hAdj : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)))
    (k : ℤ) :
    let PX' := truncatedObjectProperty k (sheavesOfSpace X' spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q') k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p') k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage q spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q) k x.property)) :=
  isLeftAdjointable_truncatedObjects (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafGeometricMorphism p') (sheafGeometricMorphism q') hAdj k

/-- **Topological Eilenberg–MacLane proper base change (conditional on Corollary 7.3.1.18).**
Given a commuting square of small topological spaces whose `Shv(-)` direct-image square is left
adjointable, every degree-`n` Eilenberg–MacLane sheaf `e : t ⟶ K` on `X` pulls back to a
degree-`n` Eilenberg–MacLane sheaf on `X'` and satisfies the pointed Beck–Chevalley isomorphism
`q^*(p_* K) ≅ p'_*((q')^* K)`. -/
theorem topological_eilenbergMacLane_baseChange
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hAdj : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {n : ℕ} {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge t K}
    (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  eilenbergMacLane_baseChange (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafGeometricMorphism p') (sheafGeometricMorphism q') hAdj adjQ adjQ' he

/-- **Topological sheaf-cohomology base-change bijection (conditional on Corollary 7.3.1.18).** -/
def topological_cohomology_baseChange_equiv
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hComm : ∀ x', p (q' x') = q (p' x'))
    (hAdj : IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback p') ⊣
      mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
    {tY' : (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk ((sheafPullback q').app (op ⦋0⦌) K)) :=
  globalSections_cohomology_baseChange_equiv (sheafGeometricMorphism p) (sheafGeometricMorphism q)
    (sheafGeometricMorphism p') (sheafGeometricMorphism q') hAdj adjQ adjQ' adjP' htY' htX' K

end TopologicalBaseChange

section UnconditionalClosedEmbedding

variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [T2Space X] [T2Space Y] [T2Space Z] [T2Space W]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [LocallyCompactSpace Z] [LocallyCompactSpace W]

/-- **Unconditional proper base change along closed embeddings for general coefficient
quasicategories `C` restricted to a full subcategory.**
For any quasicategory `C` with small limits and left exact filtered colimits (the ambient framework
of `Shv(-; C)` in HTT Remark 7.3.1.19), any proper base-change square along closed embeddings is
unconditionally left adjointable (`isLeftAdjointableSquare_sheafDirectImage`), and left
adjointability descends to any family of full subcategories of `Shv(-; C).HomotopyCategory`
preserved by the direct images and `K`-sheaf restrictions. -/
theorem closedEmbedding_fullSubcategory_baseChange
    [Small.{v} X] [Small.{v} Y] [Small.{v} Z] [Small.{v} W]
    {C : SSet.{u}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (hLim : AdmitsSmallLimits.{u, v} C)
    {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)}
    (hp : IsProperMap p) (hp' : IsProperMap p')
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    (hComm : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z)
    (PW : ObjectProperty (sheavesOfSpace W C : SSet.{u}).HomotopyCategory)
    (PX : ObjectProperty (sheavesOfSpace X C : SSet.{u}).HomotopyCategory)
    (PZ : ObjectProperty (sheavesOfSpace Z C : SSet.{u}).HomotopyCategory)
    (PY : ObjectProperty (sheavesOfSpace Y C : SSet.{u}).HomotopyCategory)
    (hp'P : ∀ x, PW x → PZ ((mapHomotopyCategory (sheafDirectImage p' C)).obj x))
    (hi'P : ∀ x, PW x → PX ((mapHomotopyCategory (sheafDirectImage i' C)).obj x))
    (hpP : ∀ x, PX x → PY ((mapHomotopyCategory (sheafDirectImage p C)).obj x))
    (hiP : ∀ x, PZ x → PY ((mapHomotopyCategory (sheafDirectImage i C)).obj x))
    (hiLP : ∀ x, PY x → PZ ((mapHomotopyCategory (sheafInverseImage hC hLim hi.injective)).obj x))
    (hi'LP : ∀ x, PX x →
      PW ((mapHomotopyCategory (sheafInverseImage hC hLim hi'.injective)).obj x)) :
    let η := strictSquareIso (sheafDirectImage_square C hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PW.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PW.ι ⋙ mapHomotopyCategory (sheafDirectImage i' C))
            (fun x ↦ hi'P x.obj x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p C))
            (fun x ↦ hpP x.obj x.property) ≅
        PZ.lift (PW.ι ⋙ mapHomotopyCategory (sheafDirectImage p' C))
            (fun x ↦ hp'P x.obj x.property) ⋙
          PY.lift (PZ.ι ⋙ mapHomotopyCategory (sheafDirectImage i C))
            (fun x ↦ hiP x.obj x.property)) := by
  have hAdj := isLeftAdjointableSquare_sheafDirectImage hC hLim hp hp' hi hi' hComm hW
  obtain ⟨adjI⟩ := (sheafInverseImage_isLeftAdjoint hC hLim hi).nonempty_adjunction
  obtain ⟨adjI'⟩ := (sheafInverseImage_isLeftAdjoint hC hLim hi').nonempty_adjunction
  exact isLeftAdjointable_fullSubcategory adjI adjI' (strictSquareIso (sheafDirectImage_square C hComm))
    hAdj PW PX PZ PY hp'P hi'P hpP hiP hiLP hi'LP

/-- **Unconditional Eilenberg–MacLane proper base change along closed embeddings.**
For any pullback square of locally compact Hausdorff spaces with `p, p'` proper and `i, i'` closed
embeddings, every degree-`n` Eilenberg–MacLane sheaf `e : t ⟶ K` on `ULift X` pulls back to a
degree-`n` Eilenberg–MacLane sheaf on `ULift W` and satisfies the pointed Beck–Chevalley
isomorphism unconditionally (no external assumption of Corollary 7.3.1.18 is needed). -/
theorem closedEmbedding_eilenbergMacLane_baseChange
    {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)}
    (hp : IsProperMap p) (hp' : IsProperMap p')
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    (hComm : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z)
    (adjI : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} i)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} i) spaces.{u}))
    (adjI' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} i')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} i') spaces.{u}))
    {n : ℕ}
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {e : Edge t K} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let iu := uliftContinuousMap.{u, u + 1} i
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let i'u := uliftContinuousMap.{u, u + 1} i'
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_spaces hp hp' hi hi' hComm hW
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback i'u))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback iu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback i'u).app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})
        ((sheafPullback iu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback i'u).app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback iu)) ≫
          (pushPullObjIso adjI adjI' hAdj K).hom =
        (pushPullObjIso adjI adjI' hAdj t).hom ≫
          homMk ((e.map (sheafPullback i'u)).map (sheafDirectImage p'u spaces.{u})) :=
  topological_eilenbergMacLane_baseChange
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} i)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} i')
    (fun w ↦ congrArg ULift.up (hComm w.down))
    (isLeftAdjointableSquare_sheafDirectImage_spaces hp hp' hi hi' hComm hW)
    adjI adjI' he

/-- **Unconditional sheaf-cohomology base-change bijection along closed embeddings.** -/
def closedEmbedding_cohomology_baseChange_equiv
    {p : C(X, Y)} {i : C(Z, Y)} {p' : C(W, Z)} {i' : C(W, X)}
    (hp : IsProperMap p) (hp' : IsProperMap p')
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    (hComm : ∀ w, p (i' w) = i (p' w))
    (hW : ∀ x z, p x = i z → ∃ w, i' w = x ∧ p' w = z)
    (adjI : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} i)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} i) spaces.{u}))
    (adjI' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} i')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} i') spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} p')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} p') spaces.{u}))
    {tZ : (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htZ : IsFinal (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}) tZ)
    {tW : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htW : IsFinal (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) tW)
    (K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tZ ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} i)).app (op ⦋0⦌)
            ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tW ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} i')).app (op ⦋0⦌) K)) :=
  topological_cohomology_baseChange_equiv
    (p := uliftContinuousMap.{u, u + 1} p) (q := uliftContinuousMap.{u, u + 1} i)
    (p' := uliftContinuousMap.{u, u + 1} p') (q' := uliftContinuousMap.{u, u + 1} i')
    (fun w ↦ congrArg ULift.up (hComm w.down))
    (isLeftAdjointableSquare_sheafDirectImage_spaces hp hp' hi hi' hComm hW)
    adjI adjI' adjP' htZ htW K

end UnconditionalClosedEmbedding

/-! ### Section 5: Unconditional classical stalk formula on fibers -/

section PointFiberStalkFormula

/-- The point inclusion `{*} ↪ Y` picking a point `y : Y`. -/
@[expose]
def pointInclusion {Y : Type u} [TopologicalSpace Y] (y : Y) : C(PUnit.{u + 1}, Y) :=
  ⟨fun _ ↦ y, continuous_const⟩

/-- The fiber inclusion `p ⁻¹' {y} ↪ X`. -/
@[expose]
def fiberInclusion {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (y : Y) : C((p ⁻¹' {y} : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The projection `p ⁻¹' {y} ⟶ {*}` from a fiber to a point. -/
@[expose]
def fiberToPoint {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (y : Y) : C((p ⁻¹' {y} : Set X), PUnit.{u + 1}) :=
  ⟨fun _ ↦ PUnit.unit, continuous_const⟩

theorem isClosedEmbedding_pointInclusion {Y : Type u} [TopologicalSpace Y] [T2Space Y] (y : Y) :
    IsClosedEmbedding (pointInclusion y) :=
  (continuous_const : Continuous (pointInclusion y)).isClosedEmbedding (fun _ _ _ ↦ rfl)

theorem isClosedEmbedding_fiberInclusion {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (p : C(X, Y)) (y : Y) :
    IsClosedEmbedding (fiberInclusion p y) :=
  (isClosed_singleton.preimage p.continuous).isClosedEmbedding_subtypeVal

theorem isCompactSpace_fiber {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsProperMap p) (y : Y) :
    CompactSpace (p ⁻¹' {y} : Set X) :=
  isCompact_iff_compactSpace.1 (hp.isCompact_preimage isCompact_singleton)

theorem isProperMap_fiberToPoint {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsProperMap p) (y : Y) :
    IsProperMap (fiberToPoint p y) := by
  have : CompactSpace (p ⁻¹' {y} : Set X) := isCompactSpace_fiber hp y
  exact (fiberToPoint p y).continuous.isProperMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- **Unconditional classical stalk formula for Eilenberg–MacLane sheaves.**
Let `p : X ⟶ Y` be a proper map of locally compact Hausdorff spaces and `y : Y`.
1. The fiber `X_y = p ⁻¹' {y}` is compact Hausdorff and `j : X_y ↪ X` is a closed embedding.
2. For any degree-`n` Eilenberg–MacLane sheaf `e : t ⟶ K` on `ULift X`, its pullback `j^* e` to
   `ULift X_y` is a degree-`n` Eilenberg–MacLane sheaf.
3. The stalk of `p_* K` at `y` (computed as global sections of `i^*(p_* K)` on the point `{y}`)
   is canonically isomorphic in `spaces.HomotopyCategory` to the global sections `Γ(X_y, j^* K)` on
   the fiber, commuting with the basepoint edge `e : t ⟶ K`. -/
theorem pointFiber_eilenbergMacLane_stalk_formula {p : C(X, Y)} (hp : IsProperMap p) (y : Y)
    (adjI : mapHomotopyCategory
        (sheafPullback (uliftContinuousMap.{u, u + 1} (pointInclusion y))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pointInclusion y)) spaces.{u}))
    (adjJ : mapHomotopyCategory
        (sheafPullback (uliftContinuousMap.{u, u + 1} (fiberInclusion p y))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (fiberInclusion p y)) spaces.{u}))
    {n : ℕ}
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {e : Edge t K} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let iu := uliftContinuousMap.{u, u + 1} (pointInclusion y)
    let ju := uliftContinuousMap.{u, u + 1} (fiberInclusion p y)
    let Γpt := sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}
    let Γfib := sheafGlobalSections (ULift.{u + 1} (p ⁻¹' {y} : Set X)) spaces.{u}
    CompactSpace (p ⁻¹' {y} : Set X) ∧
      IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback ju))) ∧
      ∃ (θt : HomotopyCategory.mk
            (Γpt.app (op ⦋0⦌)
              ((sheafPullback iu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t))) ≅
            HomotopyCategory.mk (Γfib.app (op ⦋0⦌) ((sheafPullback ju).app (op ⦋0⦌) t)))
        (θK : HomotopyCategory.mk
            (Γpt.app (op ⦋0⦌)
              ((sheafPullback iu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) K))) ≅
            HomotopyCategory.mk (Γfib.app (op ⦋0⦌) ((sheafPullback ju).app (op ⦋0⦌) K))),
        homMk (((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback iu)).map Γpt) ≫
            θK.hom =
          θt.hom ≫ homMk ((e.map (sheafPullback ju)).map Γfib) := by
  have : CompactSpace (p ⁻¹' {y} : Set X) := isCompactSpace_fiber hp y
  have : LocallyCompactSpace (p ⁻¹' {y} : Set X) :=
    (isClosedEmbedding_fiberInclusion p y).locallyCompactSpace
  have hComm : ∀ w : (p ⁻¹' {y} : Set X),
      p (fiberInclusion p y w) = pointInclusion y (fiberToPoint p y w) :=
    fun w ↦ Set.mem_singleton_iff.1 w.2
  have hW : ∀ (x : X) (z : PUnit.{u + 1}),
      p x = pointInclusion y z →
        ∃ w : (p ⁻¹' {y} : Set X), fiberInclusion p y w = x ∧ fiberToPoint p y w = z :=
    fun x _ hx ↦ ⟨⟨x, Set.mem_singleton_iff.2 hx⟩, rfl, rfl⟩
  have hAdj := isLeftAdjointableSquare_sheafDirectImage_spaces hp (isProperMap_fiberToPoint hp y)
    (isClosedEmbedding_pointInclusion y) (isClosedEmbedding_fiberInclusion p y) hComm hW
  let pu := uliftContinuousMap.{u, u + 1} p
  let iu := uliftContinuousMap.{u, u + 1} (pointInclusion y)
  let ju := uliftContinuousMap.{u, u + 1} (fiberInclusion p y)
  let p'u := uliftContinuousMap.{u, u + 1} (fiberToPoint p y)
  let Γpt := sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}
  let Γfib := sheafGlobalSections (ULift.{u + 1} (p ⁻¹' {y} : Set X)) spaces.{u}
  have hGlobFun : sheafDirectImage p'u spaces.{u} ≫ Γpt = Γfib :=
    sheafDirectImage_sheafGlobalSections p'u spaces.{u}
  let eqGlob : mapHomotopyCategory (sheafDirectImage p'u spaces.{u}) ⋙ mapHomotopyCategory Γpt ≅
      mapHomotopyCategory Γfib :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg mapHomotopyCategory hGlobFun))
  let θt := (mapHomotopyCategory Γpt).mapIso (pushPullObjIso adjI adjJ hAdj t) ≪≫
    eqGlob.app (HomotopyCategory.mk ((sheafPullback ju).app (op ⦋0⦌) t))
  let θK := (mapHomotopyCategory Γpt).mapIso (pushPullObjIso adjI adjJ hAdj K) ≪≫
    eqGlob.app (HomotopyCategory.mk ((sheafPullback ju).app (op ⦋0⦌) K))
  refine ⟨inferInstance,
    isEilenbergMacLaneObject_inverseImage (sheafGeometricMorphism ju) n he,
    θt, θK, ?_⟩
  have hNat1 := congrArg (mapHomotopyCategory Γpt).map (pushPullObjIso_naturality adjI adjJ hAdj e)
  simp only [Functor.map_comp] at hNat1
  have hNat2 := eqGlob.hom.naturality (homMk (e.map (sheafPullback ju)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqGlob.hom.app (HomotopyCategory.mk ((sheafPullback ju).app (op ⦋0⦌) K)))
        hNat1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((mapHomotopyCategory Γpt).map (pushPullObjIso adjI adjJ hAdj t).hom ≫ ·)
            hNat2).trans
          (Category.assoc _ _ _).symm)))

/-- **Unconditional classical stalk-to-fiber bijection.**
For a proper map `p : X ⟶ Y` of locally compact Hausdorff spaces, `y : Y`, and any sheaf of spaces
`K`, this gives the canonical bijection `Hom(1, i^*(p_* K)) ≃ Hom(1, j^* K)` between global
sections of the stalk `i^*(p_* K)` at `y` and global sections of `j^* K` on the compact fiber
`X_y = p ⁻¹' {y}`. When `K = K(A, n)` is an Eilenberg–MacLane object, the left-hand side computes
the stalk of the `n`-th higher direct image `R^n p_* A` at `y` (not the degree-`n` cohomology of a
sheaf on a point, which vanishes for `n > 0`). -/
def pointFiber_cohomology_stalk_equiv {p : C(X, Y)} (hp : IsProperMap p) (y : Y)
    (adjI : mapHomotopyCategory
        (sheafPullback (uliftContinuousMap.{u, u + 1} (pointInclusion y))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pointInclusion y)) spaces.{u}))
    (adjJ : mapHomotopyCategory
        (sheafPullback (uliftContinuousMap.{u, u + 1} (fiberInclusion p y))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (fiberInclusion p y)) spaces.{u}))
    (adjP' : mapHomotopyCategory
        (sheafPullback (uliftContinuousMap.{u, u + 1} (fiberToPoint p y))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (fiberToPoint p y)) spaces.{u}))
    {tPt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htPt : IsFinal (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) tPt)
    {tFib : (sheavesOfSpace (ULift.{u + 1} (p ⁻¹' {y} : Set X)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htFib : IsFinal
      (sheavesOfSpace (ULift.{u + 1} (p ⁻¹' {y} : Set X)) spaces.{u} : SSet.{u + 1}) tFib)
    (K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tPt ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} (pointInclusion y))).app (op ⦋0⦌)
            ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tFib ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} (fiberInclusion p y))).app (op ⦋0⦌) K)) := by
  haveI : LocallyCompactSpace (p ⁻¹' {y} : Set X) :=
    (isClosedEmbedding_fiberInclusion p y).locallyCompactSpace
  exact closedEmbedding_cohomology_baseChange_equiv hp (isProperMap_fiberToPoint hp y)
    (isClosedEmbedding_pointInclusion y) (isClosedEmbedding_fiberInclusion p y)
    (fun w ↦ Set.mem_singleton_iff.1 w.2)
    (fun x _ hx ↦ ⟨⟨x, Set.mem_singleton_iff.2 hx⟩, rfl, rfl⟩)
    adjI adjJ adjP' htPt htFib K

end PointFiberStalkFormula

end

end HigherToposTheory.ClassicalProperBaseChangeBridge
