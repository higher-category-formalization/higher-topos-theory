module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
public import LeanFormalizations.Quasicategories.PointUndercategoryInitial

import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.JoinExtensionsCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import all LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# The strict representable at a pointwise presheaf extension

On the lifted opposite indexing shapes, the strict representable at `x`
is the undercategory of `x`. The total space over the comma at `d` is its
pullback against the overcategory of `d`. Restriction to the literal
identity at `x` includes the fiber at the image of `x`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {C D : SSet.{u}}

/-- Postcompose the original point undercategory by the given simplicial map. -/
def representablePostcomp (g : C ⟶ D) (x : C _⦋0⦌) :
    joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      joinExtensions (SSet.const (g.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) :=
  ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk (U := Under.mk (SSet.const (X := Δ[0]) x))
      (V := Under.mk (SSet.const (X := Δ[0]) (g.app (op ⦋0⦌) x))) g (SSet.const_comp x g))).left

theorem representablePostcomp_projection (g : C ⟶ D) (x : C _⦋0⦌) :
    representablePostcomp g x ≫
        joinExtensionsProjection (SSet.const (g.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) =
      joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g :=
  Arrow.w ((joinExtensionsArrow (Δ[0] : SSet.{u})).map
    (Under.homMk (U := Under.mk (SSet.const (X := Δ[0]) x))
      (V := Under.mk (SSet.const (X := Δ[0]) (g.app (op ⦋0⦌) x))) g (SSet.const_comp x g)))

/-- On every simplex this map postcomposes the original join extension. -/
theorem representablePostcomp_simplex (g : C ⟶ D) (x : C _⦋0⦌) (n : SimplexCategory)
    (s : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).obj (op n)) :
    (joinExtensionsSimplexEquiv (SSet.const (g.app (op ⦋0⦌) x)) n
      ((representablePostcomp g x).app (op n) s)).val =
      (joinExtensionsSimplexEquiv (SSet.const x) n s).val ≫ g :=
  rfl

/-- The map induced by the original simplicial map preserves the literal identity. -/
theorem representablePostcomp_identity (g : C ⟶ D) (x : C _⦋0⦌) :
    (SSet.const (pointUndercategoryIdentity x) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      representablePostcomp g x = SSet.const (pointUndercategoryIdentity (g.app (op ⦋0⦌) x)) := by
  rw [SSet.const_comp]
  congr 1
  apply (joinExtensionsSimplexEquiv (SSet.const (g.app (op ⦋0⦌) x)) ⦋0⦌).injective
  apply Subtype.ext
  rw [representablePostcomp_simplex]
  exact SSet.const_comp x g

private theorem isCategoricalEquivalence_pullback_fst_of_leftFibrations
    {E C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : E ⟶ D} {g : C ⟶ D}
    (hp : leftFibrations p) (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p g) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : D.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hr : HigherToposTheory.IsRightFibration (opFunctor.map p) :=
    (isRightFibration_iff_rightFibrations _).2 ((leftFibrations_iff_op_rightFibrations p).1 hp)
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hr).1
  have hOp : SimplicialMap.IsCategoricalEquivalence (opFunctor.map g) :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff g).2 hg.categoricalEquivalences)
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let sq := (IsPullback.of_hasPullback p g).map opFunctor
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (categoricalEquivalences_op_iff _).1
  have h : SimplicialMap.IsCategoricalEquivalence (opFunctor.map (pullback.fst p g)) := by
    rw [← sq.isoPullback_hom_fst]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso sq.isoPullback.hom).comp
      (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart hOp)
  exact h.categoricalEquivalences

/-- The comparison from the strict representable to the representable
presented in an ambient quasicategory, over the original indexing shape. -/
def representablePresentationComparison (g : C ⟶ D) (x : C _⦋0⦌) :
    joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback (joinExtensionsProjection (SSet.const (g.app (op ⦋0⦌) x) : Δ[0] ⟶ D)) g :=
  pullback.lift (representablePostcomp g x)
    (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (representablePostcomp_projection g x)

theorem isCategoricalEquivalence_representablePresentationComparison
    [C.Quasicategory] [D.Quasicategory] (g : C ⟶ D)
    (hg : SimplicialMap.IsCategoricalEquivalence g) (x : C _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence (representablePresentationComparison g x) := by
  let p := joinExtensionsProjection (SSet.const (g.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)
  have h := isCategoricalEquivalence_pullback_fst_of_leftFibrations
    (p := p) (leftFibrations_joinExtensionsProjection _) hg
  apply h.of_postcomp
  rw [representablePresentationComparison, pullback.lift_fst]
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  have aux (y : (Δ[0] : SSet.{u}) ⟶ D) (w : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g = y) :
      categoricalEquivalences (((joinExtensionsArrow (Δ[0] : SSet.{u})).map
        (Under.homMk (U := Under.mk (SSet.const (X := Δ[0]) x)) (V := Under.mk y) g w)).left) := by
    subst y
    exact categoricalEquivalences_joinExtensionsPostcomp (SSet.const x) g hg.categoricalEquivalences
  exact aux _ (SSet.const_comp x g)

/-- The total space of the strict representable over the pointwise comma at `d`. -/
abbrev representableCommaTotal (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :=
  pullback (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
    (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))

/-- The strict overcategory fiber at the original image point. -/
abbrev representableCommaFiber (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :=
  pullback ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
    (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))

/-- The map of indexing shapes over the original target picks the literal
identity of the source undercategory. -/
def representableCommaIdentity (g : C ⟶ D) (x : C _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g) ⟶
      Over.mk (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g) :=
  Over.homMk (SSet.const (pointUndercategoryIdentity x)) (by
    change (SSet.const (pointUndercategoryIdentity x) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g) =
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g
    rw [← Category.assoc, SSet.const_comp, joinExtensionsProjection_app_identity])

/-- The map from the image fiber into the strict comma total space uses the
literal identity of the source undercategory. -/
def representableCommaIdentityInclusion (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :
    representableCommaFiber g x d ⟶ representableCommaTotal g x d :=
  ((Over.pullback (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))).map
    (representableCommaIdentity g x)).left

@[reassoc]
theorem representableCommaIdentityInclusion_fst (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :
    representableCommaIdentityInclusion g x d ≫
        pullback.fst (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
          (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) =
      pullback.fst ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
        (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) ≫
        SSet.const (pointUndercategoryIdentity x) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem representableCommaIdentityInclusion_snd (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :
    representableCommaIdentityInclusion g x d ≫
        pullback.snd (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
          (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) =
      pullback.snd ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)
        (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) :=
  Over.w ((Over.pullback _).map (representableCommaIdentity g x))

/-- Base change of the initial identity along the literal comma right fibration. -/
theorem leftAnodyne_representableCommaIdentityInclusion [C.Quasicategory] [D.Quasicategory]
    (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) :
    leftAnodyneExtensions (representableCommaIdentityInclusion g x d) :=
  leftAnodyne_pullback_of_rightFibrations
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    (representableCommaIdentity g x) (isInitial_pointUndercategoryIdentity x).leftAnodyneExtensions_point

/-- The geometric test for a prescribed map out of the strict comma total
space reduces to its restriction along the original identity of `x`. -/
theorem geometricWeakEquivalence_representableComma_iff [C.Quasicategory] [D.Quasicategory]
    (g : C ⟶ D) (x : C _⦋0⦌) (d : D _⦋0⦌) {Y : SSet.{u}}
    (m : representableCommaTotal g x d ⟶ Y) :
    simplicialGeometricWeakEquivalences m ↔
      simplicialGeometricWeakEquivalences (representableCommaIdentityInclusion g x d ≫ m) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h : W (representableCommaIdentityInclusion g x d) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _
        (leftAnodyne_representableCommaIdentityInclusion g x d))
  exact ⟨W.comp_mem _ _ h, W.of_precomp _ _ h⟩

/-- The projection of the presented representable to the original indexing shape. -/
abbrev presentedRepresentableProjection {Z : SSet.{u}} (j : C ⟶ Z) (x : C _⦋0⦌) :=
  pullback.snd
    (joinExtensionsProjection (SSet.const (j.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ Z)) j

/-- The representable comparison over the target of the original indexing map. -/
def representablePresentationOver {Z : SSet.{u}} (g : C ⟶ D) (j : C ⟶ Z) (x : C _⦋0⦌) :
    Over.mk (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g) ⟶
      Over.mk (presentedRepresentableProjection j x ≫ g) :=
  Over.homMk (representablePresentationComparison j x) (by
    change representablePresentationComparison j x ≫ presentedRepresentableProjection j x ≫ g =
      joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g
    rw [← Category.assoc, representablePresentationComparison, pullback.lift_snd])

/-- Base change of the representable comparison over the literal pointwise comma. -/
theorem geometricWeakEquivalence_representablePresentationComma {Z : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [Z.Quasicategory]
    (g : C ⟶ D) (j : C ⟶ Z) (hj : SimplicialMap.IsCategoricalEquivalence j)
    (x : C _⦋0⦌) (d : D _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (((Over.pullback (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))).map
        (representablePresentationOver g j x)).left) := by
  let p := simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
  let m := representablePresentationOver g j x
  let r := pullback.fst (presentedRepresentableProjection j x ≫ g) p
  have hr : HigherToposTheory.IsRightFibration r :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.pullback_fst _ _ ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  let : InnerFibration r := ⟨rightFibrations_le_innerFibrations _
    ((isRightFibration_iff_rightFibrations _).1 hr)⟩
  let q := joinExtensionsProjection (SSet.const (j.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ Z)
  let : InnerFibration (pullback.snd q j) :=
    ⟨leftFibrations_le_innerFibrations _ (leftFibrations.of_isPullback
      (IsPullback.of_hasPullback q j) (leftFibrations_joinExtensionsProjection _))⟩
  let : (pullback q j).Quasicategory := quasicategory_of_innerFibration (pullback.snd q j)
  let : (pullback (presentedRepresentableProjection j x ≫ g) p).Quasicategory :=
    quasicategory_of_innerFibration r
  let : (Over.mk (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ g)).left.Quasicategory :=
    quasicategory_joinExtensions _
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hr).1
  have eqv := isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart
    (show SimplicialMap.IsCategoricalEquivalence m.left from
      isCategoricalEquivalence_representablePresentationComparison j hj x)
  have sq := isPullback_overPullbackMap p m
  have h : SimplicialMap.IsCategoricalEquivalence (((Over.pullback p).map m).left) := by
    rw [← sq.isoPullback_hom_fst]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso sq.isoPullback.hom).comp eqv
  exact simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isCategoricalEquivalence h)

/-- A cone of the actual space classifier is colimiting if its base and apex
are compared to the strict representable comma and image fiber, and the
inclusions agree after restriction to the literal identity. -/
theorem isColimitDiagram_of_representableCommaComparison
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ spaces.{u})
    (b : representableCommaTotal (oppositeLift f) (ULift.up (opObjEquiv.symm x))
      (ULift.up (opObjEquiv.symm d)) ⟶
        pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K))
    (a : representableCommaFiber (oppositeLift f) (ULift.up (opObjEquiv.symm x))
      (ULift.up (opObjEquiv.symm d)) ⟶
        pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K))
    (hb : simplicialGeometricWeakEquivalences b) (ha : simplicialGeometricWeakEquivalences a)
    (h : toKanHomotopyCategory.map
        (representableCommaIdentityInclusion (oppositeLift f) (ULift.up (opObjEquiv.symm x))
          (ULift.up (opObjEquiv.symm d)) ≫ b ≫
            pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) =
      toKanHomotopyCategory.map
        (a ≫ pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K))) :
    IsColimitDiagram q := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.op).Quasicategory :=
    (quasicategory_ulift_iff A.op).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B.op).Quasicategory :=
    (quasicategory_ulift_iff B.op).2 inferInstance
  let p := pullback.snd pointedSpacesProjection q
  let base := pullback.fst p (simplicialRightConeDiagram.app K)
  let apex := pullback.fst p (simplicialRightConePoint.app K)
  have hp : leftFibrations p :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection q)
      leftFibrations_pointedSpacesProjection
  have hapex : simplicialGeometricWeakEquivalences apex :=
    simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_leftFibration_rightCone_apexInclusion p hp)
  have hComp : simplicialGeometricWeakEquivalences (b ≫ base) := by
    apply (geometricWeakEquivalence_representableComma_iff (oppositeLift f) _ _ _).2
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    rw [h]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences.comp_mem _ _ ha hapex)
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact isColimitDiagram_of_geometric_pointedBaseInclusion q (W.of_precomp b base hb hComp)

end

end HigherToposTheory.presheaves
