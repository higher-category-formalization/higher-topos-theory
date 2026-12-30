module

public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import HigherToposTheory.Chapter7.PointedGroupObjects
public import HigherToposTheory.Chapter7.PointedObjects

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects

/-!
# Pointed objects, group objects, and Eilenberg–MacLane objects (HTT Definition 7.2.2.1)

Formalization and certification of
[HTT Definition 7.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 724 / PDF p. 742), bridging directly to
the mounted Book definitions `HigherToposTheory.pointedObjects`, `HigherToposTheory.IsGroupObject`,
`HigherToposTheory.groupObjects`, `HigherToposTheory.IsEilenbergMacLaneObject`, and
`HigherToposTheory.eilenbergMacLaneObjects` without duplicating them:

1. **Pointed objects (`X_*`)**: a pointed object of an `∞`-category `C` is a morphism `1 ⟶ X`
   whose source is a final object (`IsPointedObject`). The mounted subcomplex `pointedObjects C` is
   literally the full subcategory of `Fun(Δ¹, C)` spanned by the pointed objects
   (`pointedObjects_eq_fullSubcategory_isPointedObject`, `mem_pointedObjects_obj_zero_iff`,
   `pointedObjectsFullSubcategoryPullbackIso`).
2. **Group objects (`Grp(X)`)**: a group object of an `∞`-category `C` is a groupoid object
   `U : N(Δ)ᵒᵖ ⟶ C` for which `U₀` is a final object (`IsGroupObject`). The mounted subcomplex
   `groupObjects C` is literally the full subcategory of `C_Δ = Fun(N(Δ)ᵒᵖ, C)` spanned by the
   group objects (`groupObjects_eq_fullSubcategory_groupObjectProperty`,
   `mem_groupObjects_obj_zero_iff_groupoid_and_final`, `groupObjectsFullSubcategoryPullbackIso`),
   and is canonically isomorphic to the full subcategory of `groupoidObjects C` on objects with
   final `U₀` (`groupObjectsIsoInGroupoidObjects`).
3. **Eilenberg–MacLane objects (`EM_n(X)`)**: a pointed object `1 ⟶ X` of an `∞`-topos `X` is an
   Eilenberg–MacLane object of degree `n` if `X` is both `n`-truncated and `n`-connective
   (`IsPointedEilenbergMacLaneObject`, `isPointedEilenbergMacLaneObject_iff_val`). The full
   subcategory `eilenbergMacLaneObjectsInPointed C n` of `pointedObjects C` spanned by these
   objects is canonically isomorphic over `pointedObjects C` and `Fun(Δ¹, C)` to the mounted
   subcomplex `eilenbergMacLaneObjects C n` (`eilenbergMacLaneObjectsIsoInPointed`). In an
   `∞`-topos `X`, the `n`-connectivity condition is additionally characterized by finality of the
   `(n - 1)`-truncation of `X` (`isPointedEilenbergMacLaneObject_iff_of_isLocalizationMorphism`,
   `isPointedEilenbergMacLaneObject_iff_exists_truncation_isFinal`).
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_endpoint_zero
    arrowVertexOfEdge_endpoint_one)
open scoped Simplicial

universe u

namespace HigherToposTheory.PointedGroupEMDefinition

noncomputable section

/-! ### Clause 1: Pointed objects `X_*` -/

/-- **HTT Definition 7.2.2.1 (clause 1).** A pointed object of an `∞`-category `C` is a morphism
`p : 1 ⟶ X` in `C` (an object of `Fun(Δ¹, C)`) whose source is a final object of `C`. -/
@[expose] def IsPointedObject {C : SSet.{u}}
    (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : Prop :=
  IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p)

/-- Defining unfolding of `IsPointedObject`. -/
theorem isPointedObject_iff {C : SSet.{u}}
    (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsPointedObject p ↔ IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p) :=
  Iff.rfl

/-- An arrow `p : t ⟶ x` in `C` is a pointed object iff its source `t` is final in `C`. -/
theorem isPointedObject_arrowVertexOfEdge_iff {C : SSet.{u}} {t x : C _⦋0⦌} (p : Edge t x) :
    IsPointedObject (arrowVertexOfEdge p) ↔ IsFinal C t := by
  rw [isPointedObject_iff, arrowVertexOfEdge_endpoint_zero]

/-- The object property on `h(Fun(Δ¹, C))` selecting pointed objects of `C`. -/
@[expose] def pointedObjectProperty (C : SSet.{u}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory := fun p ↦
  IsPointedObject (HomotopyCategory.objEquiv p)

/-- **HTT Definition 7.2.2.1 (clause 1).** The mounted subcomplex `pointedObjects C` is literally
the full subcategory of `Fun(Δ¹, C)` spanned by the pointed objects of `C`. -/
theorem pointedObjects_eq_fullSubcategory_isPointedObject (C : SSet.{u}) :
    pointedObjects C =
      fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (pointedObjectProperty C) := by
  rw [pointedObjects_eq_fullSubcategory C]
  ext d x
  simp only [mem_fullSubcategory_obj, pointedObjectProperty, IsPointedObject]
  refine forall_congr' fun v ↦ ?_
  exact stronglyFinal_iff_isFinal _

/-- Degreewise membership characterization of `pointedObjects C`. -/
theorem mem_pointedObjects_obj_iff {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : ((ihom (Δ[1] : SSet.{u})).obj C).obj d) :
    x ∈ (pointedObjects C).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop, IsPointedObject (((ihom (Δ[1] : SSet.{u})).obj C).map v.op x) := by
  rw [pointedObjects_eq_fullSubcategory_isPointedObject C, mem_fullSubcategory_obj]
  rfl

/-- A vertex of `Fun(Δ¹, C)` belongs to `pointedObjects C` iff it is a pointed object. -/
theorem mem_pointedObjects_obj_zero_iff {C : SSet.{u}}
    (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    p ∈ (pointedObjects C).obj (op ⦋0⦌) ↔ IsPointedObject p := by
  rw [pointedObjects_eq_fullSubcategory_isPointedObject C, mem_fullSubcategory_obj_zero]
  rfl

/-- A morphism `p : t ⟶ x` belongs to `pointedObjects C` iff `t` is a final object of `C`. -/
theorem mem_pointedObjects_arrowVertexOfEdge_iff {C : SSet.{u}} {t x : C _⦋0⦌} (p : Edge t x) :
    arrowVertexOfEdge p ∈ (pointedObjects C).obj (op ⦋0⦌) ↔ IsFinal C t := by
  rw [mem_pointedObjects_obj_zero_iff, isPointedObject_arrowVertexOfEdge_iff]

/-- Every vertex of `pointedObjects C` has final source in `C`. -/
theorem pointedObjects_source_isFinal {C : SSet.{u}}
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p.val) :=
  (mem_pointedObjects_obj_zero_iff p.val).1 p.property

/-- Target evaluation on a vertex of `pointedObjects C` agrees with `arrowEndpoint C 1`. -/
theorem pointedObjectsTarget_app_zero {C : SSet.{u}}
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    (pointedObjectsTarget C).app (op ⦋0⦌) p = (arrowEndpoint C 1).app (op ⦋0⦌) p.val :=
  rfl

/-- Being a pointed object is invariant under isomorphism in `h(Fun(Δ¹, C))`. -/
theorem isPointedObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {p q : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (e : HomotopyCategory.mk p ≅ HomotopyCategory.mk q) :
    IsPointedObject p ↔ IsPointedObject q := by
  let e₀ : HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) p) ≅
      HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) q) :=
    (SSet.mapHomotopyCategory (arrowEndpoint C 0)).mapIso e
  rw [isPointedObject_iff, isPointedObject_iff,
    ← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
  exact SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e₀

/-- Every vertex in the image of `finalUndercategoryToPointed ht` is a pointed object of `C`. -/
theorem finalUndercategoryToPointed_vertex_isPointedObject {C : SSet.{u}} {t : C _⦋0⦌}
    (ht : IsFinal C t)
    (x : (simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsPointedObject ((finalUndercategoryToPointed ht).app (op ⦋0⦌) x).val :=
  pointedObjects_source_isFinal _

/-- HTT §1.2.11 pullback characterization of `pointedObjects C` as a full subcategory of
`Fun(Δ¹, C)`. -/
@[expose] def pointedObjectsFullSubcategoryPullbackIso (C : SSet.{u}) :
    (pointedObjects C : SSet.{u}) ≅
      fullSubcategoryPullback ((ihom (Δ[1] : SSet.{u})).obj C) (pointedObjectProperty C) :=
  { hom := Subcomplex.homOfLE (pointedObjects_eq_fullSubcategory_isPointedObject C).le
    inv := Subcomplex.homOfLE (pointedObjects_eq_fullSubcategory_isPointedObject C).ge
    hom_inv_id := by
      apply (cancel_mono (pointedObjects C).ι).1
      rfl
    inv_hom_id := by
      apply (cancel_mono (fullSubcategory _ (pointedObjectProperty C)).ι).1
      rfl } ≪≫
    fullSubcategoryPullbackIso ((ihom (Δ[1] : SSet.{u})).obj C) (pointedObjectProperty C)

/-- The HTT §1.2.11 pullback comparison for `pointedObjects C` commutes with the inclusion into
`Fun(Δ¹, C)`. -/
@[reassoc (attr := simp)]
theorem pointedObjectsFullSubcategoryPullbackIso_hom_fst (C : SSet.{u}) :
    (pointedObjectsFullSubcategoryPullbackIso C).hom ≫
        pullback.fst (nerveAdjunction.unit.app ((ihom (Δ[1] : SSet.{u})).obj C))
          (fullSubcategoryNerveInclusion ((ihom (Δ[1] : SSet.{u})).obj C)
            (pointedObjectProperty C)) =
      (pointedObjects C).ι :=
  (Category.assoc _ _ _).trans
    ((congrArg (Subcomplex.homOfLE (pointedObjects_eq_fullSubcategory_isPointedObject C).le ≫ ·)
      (fullSubcategoryPullbackIso_hom_fst ((ihom (Δ[1] : SSet.{u})).obj C)
        (pointedObjectProperty C))).trans rfl)

/-! ### Clause 2: Group objects `Grp(X)` -/

/-- **HTT Definition 7.2.2.1 (clause 2).** A simplicial object `U : N(Δ)ᵒᵖ ⟶ C` is a group object
iff it is a groupoid object and `U₀` (the value at `[0]`) is a final object of `C`. -/
theorem isGroupObject_iff_groupoid_and_final_degree_zero {C : SSet.{u}}
    (U : SimplicialObjectIn C) :
    IsGroupObject U ↔
      IsGroupoidObject U ∧
        IsFinal C (U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)))) := by
  rw [isGroupObject_iff, SimplicialObjectIn.yonedaEquiv_degree]

/-- **HTT Definition 7.2.2.1 (clause 2).** `groupObjects C` is literally the full subcategory of
`simplicialObjectCategory C = C_Δ` spanned by the group objects of `C`. -/
theorem groupObjects_eq_fullSubcategory_groupObjectProperty (C : SSet.{u}) :
    groupObjects C = fullSubcategory (simplicialObjectCategory C) (groupObjectProperty C) :=
  rfl

/-- Degreewise membership characterization of `groupObjects C` in `C_Δ`. -/
theorem mem_groupObjects_obj_iff {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x : (simplicialObjectCategory C).obj d) :
    x ∈ (groupObjects C).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop,
        IsGroupObject (simplicialObjectVertexEquiv C ((simplicialObjectCategory C).map v.op x)) :=
  Iff.rfl

/-- A vertex `x` of `C_Δ` belongs to `groupObjects C` iff its associated simplicial object is a
groupoid object whose degree-`0` object is final in `C`. -/
theorem mem_groupObjects_obj_zero_iff_groupoid_and_final {C : SSet.{u}}
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    x ∈ (groupObjects C).obj (op ⦋0⦌) ↔
      IsGroupoidObject (simplicialObjectVertexEquiv C x) ∧
        IsFinal C (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x).degree 0)) :=
  (mem_groupObjects_obj_zero_iff x).trans (isGroupObject_iff _)

/-- A simplicial object `U : N(Δ)ᵒᵖ ⟶ C` corresponds to a vertex of `groupObjects C` iff `U` is a
group object of `C`. -/
theorem mem_groupObjects_symm_iff {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (simplicialObjectVertexEquiv C).symm U ∈ (groupObjects C).obj (op ⦋0⦌) ↔
      IsGroupObject U := by
  rw [mem_groupObjects_obj_zero_iff, Equiv.apply_symm_apply]

/-- Every group object is in particular a groupoid object: `Grp(C) ≤ Gpd(C)` inside `C_Δ`. -/
theorem groupObjects_le_groupoidObjects (C : SSet.{u}) :
    groupObjects C ≤ groupoidObjects C := by
  intro d x hx v
  exact (hx v).1

/-- The canonical inclusion `Grp(C) ⟶ Gpd(C)` of full subcategories of `C_Δ`. -/
@[expose] def groupObjectsToGroupoidObjects (C : SSet.{u}) :
    (groupObjects C : SSet.{u}) ⟶ (groupoidObjects C : SSet.{u}) :=
  Subcomplex.homOfLE (groupObjects_le_groupoidObjects C)

@[reassoc (attr := simp)]
theorem groupObjectsToGroupoidObjects_ι (C : SSet.{u}) :
    groupObjectsToGroupoidObjects C ≫ (groupoidObjects C).ι = (groupObjects C).ι :=
  rfl

/-- The object property on `h(Gpd(C))` selecting groupoid objects with final `U₀`. -/
@[expose] def groupObjectInGroupoidProperty (C : SSet.{u}) :
    ObjectProperty (groupoidObjects C : SSet.{u}).HomotopyCategory := fun X ↦
  IsFinal C (SSet.yonedaEquiv
    ((simplicialObjectVertexEquiv C (HomotopyCategory.objEquiv X).val).degree 0))

/-- The full subcategory of `groupoidObjects C` spanned by groupoid objects with final `U₀`. -/
@[expose] def groupObjectsInGroupoidObjects (C : SSet.{u}) :
    (groupoidObjects C : SSet.{u}).Subcomplex :=
  fullSubcategory (groupoidObjects C : SSet.{u}) (groupObjectInGroupoidProperty C)

/-- A vertex of `Gpd(C)` lies in `groupObjectsInGroupoidObjects C` iff its degree-`0` object is
final in `C`. -/
theorem mem_groupObjectsInGroupoidObjects_obj_zero_iff {C : SSet.{u}}
    (x : (groupoidObjects C : SSet.{u}) _⦋0⦌) :
    x ∈ (groupObjectsInGroupoidObjects C).obj (op ⦋0⦌) ↔
      IsFinal C (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x.val).degree 0)) :=
  mem_fullSubcategory_obj_zero _ x

/-- Canonical isomorphism identifying `groupObjects C` with the full subcategory of
`groupoidObjects C` spanned by groupoid objects whose degree-`0` object is final. -/
@[expose] def groupObjectsIsoInGroupoidObjects (C : SSet.{u}) :
    (groupObjects C : SSet.{u}) ≅ (groupObjectsInGroupoidObjects C : SSet.{u}) where
  hom := Subcomplex.lift (groupObjectsToGroupoidObjects C) (by
    rintro d _ ⟨x, rfl⟩ v
    exact (x.property v).2)
  inv := Subcomplex.lift ((groupObjectsInGroupoidObjects C).ι ≫ (groupoidObjects C).ι) (by
    rintro d _ ⟨x, rfl⟩ v
    exact ⟨x.val.property v, x.property v⟩)
  hom_inv_id := by
    apply (cancel_mono (groupObjects C).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      groupObjectsToGroupoidObjects_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono ((groupObjectsInGroupoidObjects C).ι ≫ (groupoidObjects C).ι)).1
    rw [Category.assoc, ← Category.assoc (Subcomplex.lift (groupObjectsToGroupoidObjects C) _),
      Subcomplex.lift_ι, groupObjectsToGroupoidObjects_ι, Subcomplex.lift_ι, Category.id_comp]

@[reassoc (attr := simp)]
theorem groupObjectsIsoInGroupoidObjects_hom_ι (C : SSet.{u}) :
    (groupObjectsIsoInGroupoidObjects C).hom ≫ (groupObjectsInGroupoidObjects C).ι =
      groupObjectsToGroupoidObjects C := by
  dsimp only [groupObjectsIsoInGroupoidObjects]
  exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem groupObjectsIsoInGroupoidObjects_inv_toGroupoidObjects (C : SSet.{u}) :
    (groupObjectsIsoInGroupoidObjects C).inv ≫ groupObjectsToGroupoidObjects C =
      (groupObjectsInGroupoidObjects C).ι := by
  apply (cancel_mono (groupoidObjects C).ι).1
  rw [Category.assoc, groupObjectsToGroupoidObjects_ι]
  dsimp only [groupObjectsIsoInGroupoidObjects]
  exact Subcomplex.lift_ι _ _

/-- HTT §1.2.11 pullback characterization of `groupObjects C` as a full subcategory of `C_Δ`. -/
@[expose] def groupObjectsFullSubcategoryPullbackIso (C : SSet.{u}) :
    (groupObjects C : SSet.{u}) ≅
      fullSubcategoryPullback (simplicialObjectCategory C) (groupObjectProperty C) :=
  fullSubcategoryPullbackIso (simplicialObjectCategory C) (groupObjectProperty C)

@[reassoc (attr := simp)]
theorem groupObjectsFullSubcategoryPullbackIso_hom_fst (C : SSet.{u}) :
    (groupObjectsFullSubcategoryPullbackIso C).hom ≫
        pullback.fst (nerveAdjunction.unit.app (simplicialObjectCategory C))
          (fullSubcategoryNerveInclusion (simplicialObjectCategory C) (groupObjectProperty C)) =
      (groupObjects C).ι :=
  fullSubcategoryPullbackIso_hom_fst (simplicialObjectCategory C) (groupObjectProperty C)

/-- In any `∞`-category `C`, a constant simplicial object `SSet.const x` is a group object iff `x`
is a final object of `C`. -/
theorem isGroupObject_const_iff {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsGroupObject (SSet.const x : SimplicialObjectIn C) ↔ IsFinal C x := by
  rw [isGroupObject_iff_groupoid_and_final_degree_zero]
  have hx0 : (SSet.const x : SimplicialObjectIn C).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))) = x := by
    simp
  rw [hx0]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨isGroupoidObject_const x, hx⟩⟩

/-! ### Clause 3: Eilenberg–MacLane objects `EM_n(X)` -/

/-- Reformulation of `IsEilenbergMacLaneObject` in terms of `IsPointedObject`. -/
theorem isEilenbergMacLaneObject_iff_isPointedObject {C : SSet.{u}} {n : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} :
    IsEilenbergMacLaneObject n p ↔
      IsPointedObject p ∧
        IsTruncatedObject (n : ℤ) ((arrowEndpoint C 1).app (op ⦋0⦌) p) ∧
        IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
          ((arrowEndpoint C 1).app (op ⦋0⦌) p) :=
  isEilenbergMacLaneObject_iff

/-- **HTT Definition 7.2.2.1 (clause 3).** A pointed object `p : 1 ⟶ X` (as a vertex of
`pointedObjects C`) is an Eilenberg–MacLane object of degree `n` if its target `X` is both
`n`-truncated and `n`-connective. -/
@[expose] def IsPointedEilenbergMacLaneObject {C : SSet.{u}} (n : ℕ)
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) : Prop :=
  IsTruncatedObject (n : ℤ) ((pointedObjectsTarget C).app (op ⦋0⦌) p) ∧
    IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
      ((pointedObjectsTarget C).app (op ⦋0⦌) p)

/-- Defining unfolding of `IsPointedEilenbergMacLaneObject`. -/
theorem isPointedEilenbergMacLaneObject_iff {C : SSet.{u}} {n : ℕ}
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsPointedEilenbergMacLaneObject n p ↔
      IsTruncatedObject (n : ℤ) ((pointedObjectsTarget C).app (op ⦋0⦌) p) ∧
        IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
          ((pointedObjectsTarget C).app (op ⦋0⦌) p) :=
  Iff.rfl

/-- Compatibility between `IsPointedEilenbergMacLaneObject` (on vertices of `X_*`) and the mounted
`IsEilenbergMacLaneObject` (on vertices of `Fun(Δ¹, X)`). -/
theorem isPointedEilenbergMacLaneObject_iff_val {C : SSet.{u}} {n : ℕ}
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsPointedEilenbergMacLaneObject n p ↔ IsEilenbergMacLaneObject n p.val := by
  rw [isPointedEilenbergMacLaneObject_iff, isEilenbergMacLaneObject_iff,
    pointedObjectsTarget_app_zero]
  exact ⟨fun h ↦ ⟨pointedObjects_source_isFinal p, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- The object property on `h(Fun(Δ¹, C))` selecting Eilenberg–MacLane objects of degree `n`. -/
@[expose] def eilenbergMacLaneObjectProperty (C : SSet.{u}) (n : ℕ) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory := fun p ↦
  IsEilenbergMacLaneObject n (HomotopyCategory.objEquiv p)

/-- The mounted subcomplex `eilenbergMacLaneObjects C n` is the full subcategory of `Fun(Δ¹, C)` on
`eilenbergMacLaneObjectProperty C n`. -/
theorem eilenbergMacLaneObjects_eq_fullSubcategory (C : SSet.{u}) (n : ℕ) :
    eilenbergMacLaneObjects C n =
      fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (eilenbergMacLaneObjectProperty C n) := by
  rfl

/-- Degreewise membership characterization of `eilenbergMacLaneObjects C n` in `Fun(Δ¹, C)`. -/
theorem mem_eilenbergMacLaneObjects_obj_iff {C : SSet.{u}} {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : ((ihom (Δ[1] : SSet.{u})).obj C).obj d) :
    x ∈ (eilenbergMacLaneObjects C n).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop,
        IsEilenbergMacLaneObject n (((ihom (Δ[1] : SSet.{u})).obj C).map v.op x) := by
  rw [eilenbergMacLaneObjects_eq_fullSubcategory C n, mem_fullSubcategory_obj]
  rfl

/-- The object property on `h(X_*)` selecting Eilenberg–MacLane objects of degree `n`. -/
@[expose] def pointedEilenbergMacLaneProperty (C : SSet.{u}) (n : ℕ) :
    ObjectProperty (pointedObjects C : SSet.{u}).HomotopyCategory := fun p ↦
  IsPointedEilenbergMacLaneObject n (HomotopyCategory.objEquiv p)

/-- **HTT Definition 7.2.2.1 (clause 3).** The literal full subcategory `EM_n(C)` of `pointedObjects C`
(`C_*`) spanned by the Eilenberg–MacLane objects of degree `n`. -/
@[expose] def eilenbergMacLaneObjectsInPointed (C : SSet.{u}) (n : ℕ) :
    (pointedObjects C : SSet.{u}).Subcomplex :=
  fullSubcategory (pointedObjects C : SSet.{u}) (pointedEilenbergMacLaneProperty C n)

/-- Degreewise membership characterization of `eilenbergMacLaneObjectsInPointed C n` in `C_*`. -/
theorem mem_eilenbergMacLaneObjectsInPointed_obj_iff {C : SSet.{u}} {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (pointedObjects C : SSet.{u}).obj d) :
    x ∈ (eilenbergMacLaneObjectsInPointed C n).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop,
        IsPointedEilenbergMacLaneObject n ((pointedObjects C : SSet.{u}).map v.op x) :=
  Iff.rfl

/-- A vertex of `C_*` belongs to `eilenbergMacLaneObjectsInPointed C n` iff its target is both
`n`-truncated and `n`-connective. -/
theorem mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff {C : SSet.{u}} {n : ℕ}
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    p ∈ (eilenbergMacLaneObjectsInPointed C n).obj (op ⦋0⦌) ↔
      IsPointedEilenbergMacLaneObject n p :=
  mem_fullSubcategory_obj_zero _ p

/-- The inclusion of the mounted `eilenbergMacLaneObjects C n` into `pointedObjects C` induced by
`eilenbergMacLaneObjects_le_pointedObjects`. -/
@[expose] def eilenbergMacLaneObjectsToPointed (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
  Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n)

@[reassoc (attr := simp)]
theorem eilenbergMacLaneObjectsToPointed_ι (C : SSet.{u}) (n : ℕ) :
    eilenbergMacLaneObjectsToPointed C n ≫ (pointedObjects C).ι =
      (eilenbergMacLaneObjects C n).ι :=
  rfl

/-- Canonical isomorphism bridging the mounted `eilenbergMacLaneObjects C n` (subcomplex of
`Fun(Δ¹, C)`) and `eilenbergMacLaneObjectsInPointed C n` (literal full subcategory of
`pointedObjects C`). -/
@[expose] def eilenbergMacLaneObjectsIsoInPointed (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}) ≅
      (eilenbergMacLaneObjectsInPointed C n : SSet.{u}) where
  hom := Subcomplex.lift (eilenbergMacLaneObjectsToPointed C n) (by
    rintro d _ ⟨x, rfl⟩ v
    have hv : IsEilenbergMacLaneObject n
        (((ihom (Δ[1] : SSet.{u})).obj C).map v.op x.val) :=
      (mem_eilenbergMacLaneObjects_obj_iff x.val).1 x.property v
    exact (isPointedEilenbergMacLaneObject_iff_val
      ((pointedObjects C : SSet.{u}).map v.op
        ((eilenbergMacLaneObjectsToPointed C n).app d x))).2 hv)
  inv := Subcomplex.lift ((eilenbergMacLaneObjectsInPointed C n).ι ≫ (pointedObjects C).ι) (by
    rintro d _ ⟨x, rfl⟩
    rw [mem_eilenbergMacLaneObjects_obj_iff]
    intro v
    have hv : IsPointedEilenbergMacLaneObject n
        ((pointedObjects C : SSet.{u}).map v.op x.val) :=
      x.property v
    exact (isPointedEilenbergMacLaneObject_iff_val _).1 hv)
  hom_inv_id := by
    apply (cancel_mono (eilenbergMacLaneObjects C n).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      eilenbergMacLaneObjectsToPointed_ι, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono ((eilenbergMacLaneObjectsInPointed C n).ι ≫ (pointedObjects C).ι)).1
    rw [Category.assoc,
      ← Category.assoc (Subcomplex.lift (eilenbergMacLaneObjectsToPointed C n) _),
      Subcomplex.lift_ι, eilenbergMacLaneObjectsToPointed_ι, Subcomplex.lift_ι, Category.id_comp]

@[reassoc (attr := simp)]
theorem eilenbergMacLaneObjectsIsoInPointed_hom_ι (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjectsIsoInPointed C n).hom ≫
        (eilenbergMacLaneObjectsInPointed C n).ι =
      eilenbergMacLaneObjectsToPointed C n := by
  dsimp only [eilenbergMacLaneObjectsIsoInPointed]
  exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem eilenbergMacLaneObjectsIsoInPointed_inv_toPointed (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjectsIsoInPointed C n).inv ≫
        eilenbergMacLaneObjectsToPointed C n =
      (eilenbergMacLaneObjectsInPointed C n).ι := by
  apply (cancel_mono (pointedObjects C).ι).1
  rw [Category.assoc, eilenbergMacLaneObjectsToPointed_ι]
  dsimp only [eilenbergMacLaneObjectsIsoInPointed]
  exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem eilenbergMacLaneObjectsIsoInPointed_hom_ι_comp (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjectsIsoInPointed C n).hom ≫
        (eilenbergMacLaneObjectsInPointed C n).ι ≫ (pointedObjects C).ι =
      (eilenbergMacLaneObjects C n).ι := by
  rw [← Category.assoc, eilenbergMacLaneObjectsIsoInPointed_hom_ι,
    eilenbergMacLaneObjectsToPointed_ι]

/-- `eilenbergMacLaneObjects C n` is a quasicategory whenever `C` is. -/
instance eilenbergMacLaneObjects_quasicategory (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}).Quasicategory := by
  rw [eilenbergMacLaneObjects_eq_fullSubcategory C n]
  exact fullSubcategory_quasicategory _

/-- `eilenbergMacLaneObjectsInPointed C n` is a quasicategory whenever `C` is. -/
instance eilenbergMacLaneObjectsInPointed_quasicategory (C : SSet.{u}) [C.Quasicategory]
    (n : ℕ) :
    (eilenbergMacLaneObjectsInPointed C n : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- HTT §1.2.11 pullback characterization of `EM_n(C)` as a full subcategory of `C_*`. -/
@[expose] def eilenbergMacLaneObjectsInPointedPullbackIso (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjectsInPointed C n : SSet.{u}) ≅
      fullSubcategoryPullback (pointedObjects C : SSet.{u})
        (pointedEilenbergMacLaneProperty C n) :=
  fullSubcategoryPullbackIso (pointedObjects C : SSet.{u}) (pointedEilenbergMacLaneProperty C n)

@[reassoc (attr := simp)]
theorem eilenbergMacLaneObjectsInPointedPullbackIso_hom_fst (C : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjectsInPointedPullbackIso C n).hom ≫
        pullback.fst (nerveAdjunction.unit.app (pointedObjects C : SSet.{u}))
          (fullSubcategoryNerveInclusion (pointedObjects C : SSet.{u})
            (pointedEilenbergMacLaneProperty C n)) =
      (eilenbergMacLaneObjectsInPointed C n).ι :=
  fullSubcategoryPullbackIso_hom_fst (pointedObjects C : SSet.{u})
    (pointedEilenbergMacLaneProperty C n)

/-- Object connectivity is invariant under isomorphism in the homotopy category. -/
theorem isNConnectiveObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (n : WithBot (WithTop ℕ)) :
    IsNConnectiveObject n x ↔ IsNConnectiveObject n y := by
  rw [isNConnectiveObject_iff_exists, isNConnectiveObject_iff_exists]
  constructor
  · rintro ⟨t, f, ht, hf⟩
    obtain ⟨e, he₁, he₀⟩ := ht.exists_hom y
    exact ⟨t, Edge.mk e he₁ he₀, ht,
      (isNConnective_iff_of_isFinal ht ht i f (Edge.mk e he₁ he₀) n).1 hf⟩
  · rintro ⟨t, f, ht, hf⟩
    obtain ⟨e, he₁, he₀⟩ := ht.exists_hom x
    exact ⟨t, Edge.mk e he₁ he₀, ht,
      (isNConnective_iff_of_isFinal ht ht i (Edge.mk e he₁ he₀) f n).2 hf⟩

/-- Being an Eilenberg–MacLane object of degree `n` is invariant under isomorphism in
`h(Fun(Δ¹, C))`. -/
theorem isEilenbergMacLaneObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {p q : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (e : HomotopyCategory.mk p ≅ HomotopyCategory.mk q) :
    IsEilenbergMacLaneObject n p ↔ IsEilenbergMacLaneObject n q := by
  let e₁ : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p) ≅
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) q) :=
    (SSet.mapHomotopyCategory (arrowEndpoint C 1)).mapIso e
  rw [isEilenbergMacLaneObject_iff_isPointedObject, isEilenbergMacLaneObject_iff_isPointedObject]
  exact and_congr (isPointedObject_iff_of_iso e)
    (and_congr (isTruncatedObject_iff_of_iso e₁ (n : ℤ))
      (isNConnectiveObject_iff_of_iso e₁ _))

/-- Being an Eilenberg–MacLane object of degree `n` is invariant under isomorphism in `h(C_*)`. -/
theorem isPointedEilenbergMacLaneObject_iff_of_iso {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {p q : (pointedObjects C : SSet.{u}) _⦋0⦌}
    (e : HomotopyCategory.mk p ≅ HomotopyCategory.mk q) :
    IsPointedEilenbergMacLaneObject n p ↔ IsPointedEilenbergMacLaneObject n q := by
  let e₁ : HomotopyCategory.mk ((pointedObjectsTarget C).app (op ⦋0⦌) p) ≅
      HomotopyCategory.mk ((pointedObjectsTarget C).app (op ⦋0⦌) q) :=
    (SSet.mapHomotopyCategory (pointedObjectsTarget C)).mapIso e
  rw [isPointedEilenbergMacLaneObject_iff, isPointedEilenbergMacLaneObject_iff]
  exact and_congr (isTruncatedObject_iff_of_iso e₁ (n : ℤ))
    (isNConnectiveObject_iff_of_iso e₁ _)

/-- For any final object `t` of an `∞`-category `C`, the zero pointed object `id_t`
(`pointedZeroVertex ht`) is an Eilenberg–MacLane object of every degree `n : ℕ`. -/
theorem isPointedEilenbergMacLaneObject_pointedZeroVertex {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) (n : ℕ) :
    IsPointedEilenbergMacLaneObject n (pointedZeroVertex ht) := by
  rw [isPointedEilenbergMacLaneObject_iff, pointedObjectsTarget_pointedZeroVertex]
  exact ⟨((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega),
    isNConnectiveObject_of_isFinal ht _⟩

/-- The underlying arrow of `pointedZeroVertex ht` is an Eilenberg–MacLane object of every degree
`n : ℕ`. -/
theorem isEilenbergMacLaneObject_pointedZeroVertex {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) (n : ℕ) :
    IsEilenbergMacLaneObject n (pointedZeroVertex ht).val :=
  (isPointedEilenbergMacLaneObject_iff_val (pointedZeroVertex ht)).1
    (isPointedEilenbergMacLaneObject_pointedZeroVertex ht n)

/-! ### `∞`-topos characterization of Eilenberg–MacLane objects -/

section InfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- In an `∞`-topos `X`, an arrow `p : s ⟶ x` with an `(n - 1)`-truncation `τ : x ⟶ t` of its
target is an Eilenberg–MacLane object of degree `n` iff `s` is final, `x` is `n`-truncated, and
the `(n - 1)`-truncation `t` is final (combining HTT Definition 7.2.2.1 with Proposition
6.5.1.12). -/
theorem isEilenbergMacLaneObject_iff_of_isLocalizationMorphism
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} {t : X _⦋0⦌}
    {τ : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty ((n : ℤ) - 1) X)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsEilenbergMacLaneObject n p ↔
      IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p) ∧
        IsTruncatedObject (n : ℤ) ((arrowEndpoint X 1).app (op ⦋0⦌) p) ∧
        IsFinal X t := by
  rw [isEilenbergMacLaneObject_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨o, ho⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨e, he₁, he₀⟩ := ho.exists_hom ((arrowEndpoint X 1).app (op ⦋0⦌) p)
  rw [isNConnectiveObject_iff ho (Edge.mk e he₁ he₀),
    ← connectivityDegreeOfInt_natCast n]
  exact hX.isNConnective_iff_isFinal_of_isLocalizationMorphism (n := (n : ℤ)) (by omega)
    ho (Edge.mk e he₁ he₀) hτ

/-- In an `∞`-topos `X`, a pointed object `p ∈ X_*` with an `(n - 1)`-truncation `τ : X ⟶ t` of
its target is an Eilenberg–MacLane object of degree `n` iff its target `X` is `n`-truncated and
the `(n - 1)`-truncation `t` is final. -/
theorem isPointedEilenbergMacLaneObject_iff_of_isLocalizationMorphism
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    {p : (pointedObjects X : SSet.{u + 1}) _⦋0⦌} {t : X _⦋0⦌}
    {τ : Edge ((pointedObjectsTarget X).app (op ⦋0⦌) p) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty ((n : ℤ) - 1) X)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsPointedEilenbergMacLaneObject n p ↔
      IsTruncatedObject (n : ℤ) ((pointedObjectsTarget X).app (op ⦋0⦌) p) ∧ IsFinal X t := by
  refine (isPointedEilenbergMacLaneObject_iff_val p).trans ?_
  refine (isEilenbergMacLaneObject_iff_of_isLocalizationMorphism hX (p := p.val) hτ).trans ?_
  rw [pointedObjectsTarget_app_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pointedObjects_source_isFinal p, h⟩⟩

/-- In an `∞`-topos `X`, a pointed object `p ∈ X_*` is an Eilenberg–MacLane object of degree `n`
iff its target `X` is `n`-truncated and admits an `(n - 1)`-truncation whose codomain is final. -/
theorem isPointedEilenbergMacLaneObject_iff_exists_truncation_isFinal
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    (p : (pointedObjects X : SSet.{u + 1}) _⦋0⦌) :
    IsPointedEilenbergMacLaneObject n p ↔
      IsTruncatedObject (n : ℤ) ((pointedObjectsTarget X).app (op ⦋0⦌) p) ∧
        ∃ (t : X _⦋0⦌) (τ : Edge ((pointedObjectsTarget X).app (op ⦋0⦌) p) t),
          IsLocalizationMorphism (truncatedObjectProperty ((n : ℤ) - 1) X)
            (SSet.yonedaEquiv.symm τ.edge) ∧ IsFinal X t := by
  constructor
  · intro hp
    obtain ⟨t, τ, hτ, -⟩ :=
      hX.exists_isLocalizationMorphism_truncated (n := (n : ℤ) - 1) (by omega)
        ((pointedObjectsTarget X).app (op ⦋0⦌) p)
    have h := (isPointedEilenbergMacLaneObject_iff_of_isLocalizationMorphism hX hτ).1 hp
    exact ⟨h.1, t, τ, hτ, h.2⟩
  · rintro ⟨hTrunc, t, τ, hτ, ht⟩
    exact (isPointedEilenbergMacLaneObject_iff_of_isLocalizationMorphism hX hτ).2 ⟨hTrunc, ht⟩

end InfinityTopos

end

end HigherToposTheory.PointedGroupEMDefinition
