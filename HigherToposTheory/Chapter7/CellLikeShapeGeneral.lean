module

public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.IntrinsicToposShape
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.ShapeFunctorRemark

import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.Tactic.TFAE

/-!
# Cell-like geometric morphisms induce equivalences of shapes for general ∞-topoi

Completes [HTT Remark 7.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799)
(April 9, 2017 IAS edition, printed p. 781, PDF p. 799) unconditionally for arbitrary ∞-topoi,
combining:

* HTT Definition 7.3.6.1 (`IsToposCellLike IsProperGeometricMorphism`,
  `HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison` and
  `HigherToposTheory.Chapter7.ProperGeometricMorphisms`),
* HTT Proposition 6.3.4.1 & Definitions 7.1.6.1, 7.1.6.3, 7.1.6.11
  (`ToposShape.proSpaces`, `IsInfinityTopos.intrinsicShape`, `ToposShape.intrinsicShapeMap`,
  `ToposShape.IsIntrinsicShapeEquivalence`, `ToposShape.HasTrivialShape`,
  `HigherToposTheory.Chapter7.IntrinsicToposShape`),
* HTT Remark 7.1.6.5 (`ToposShape.shapeFunctorRTop`, `ShapeFunctorRemark.IsRTopShapeEquivalence`,
  `HigherToposTheory.Chapter7.ShapeFunctorRemark`), and
* the earlier parameterized treatment in
  `HigherToposTheory.Chapter7.CellLikeShapeEquivalence`.

No auxiliary geometric morphism to `𝒮` is assumed, and properness is not used in the proof (every
result is proved both for literal cell-like geometric morphisms
`IsToposCellLike IsProperGeometricMorphism p` and more generally for any geometric morphism with
`HasFullyFaithfulInverseImage p`).

## Main results

1. **First clause (unit equivalence in `Fun(Y, Y)`)**:
   * `isIso_unitClass_iff_hasFullyFaithfulInverseImage` and `unitEquivalence_tfae`: for any
     geometric morphism `p : X ⟶ Y` of ∞-topoi and any adjunction unit transformation
     `η : 𝟙 Y ⟶ p^* ≫ p_*` (`η.IsUnit`), full faithfulness of `p^*` is equivalent to
     `IsIso (ToposShape.unitClass η)` in `hFun(Y, Y)`, to `IsEquivalenceCylinder η.h` in
     `Fun(Y, Y)`, to pointwise invertibility of `η.component F` for every `F ∈ Y`, and to
     `AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y)`.
   * `isIso_unitClass_of_hasFullyFaithfulInverseImage`, `isIso_unitClass_of_isToposCellLike`,
     `isEquivalenceCylinder_unit_of_isToposCellLike`,
     `isIso_unit_component_of_isToposCellLike`, `areHomotopic_unit_id_of_isToposCellLike`.

2. **Second clause and combined HTT Remark 7.3.6.3 (unconditional shape equivalence in `hPro(𝒮)`)**:
   * `cellLike_unit_and_shapeEquivalence` (**HTT Remark 7.3.6.3**): for arbitrary ∞-topoi `X, Y`
     and any literal cell-like geometric morphism `p : X ⟶ Y`
     (`IsToposCellLike IsProperGeometricMorphism p`), every unit transformation `𝟙 Y ⟶ p^* ≫ p_*`
     is an equivalence of functors in `Fun(Y, Y)`, `p` induces an equivalence of shapes
     `Sh(X) ⟶ Sh(Y)` in `hPro(𝒮)` under both `ToposShape.shapeFunctorRTop`
     (`ShapeFunctorRemark.IsRTopShapeEquivalence p`) and `ToposShape.intrinsicShapeMap`
     (`ToposShape.IsIntrinsicShapeEquivalence p`) as well as `ToposShape.IsShapeEquivalence p q`
     for every `q : Y ⟶ spaces.{u}`, and `ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y`.
   * `hasFullyFaithfulInverseImage_unit_and_shapeEquivalence`: the same combined conclusion
     assuming only `HasFullyFaithfulInverseImage p` (properness is not used).
   * `isRTopShapeEquivalence_of_isToposCellLike`,
     `isIso_shapeFunctorRTop_map_of_isToposCellLike`,
     `isIso_shapeFunctorRTop_map_of_hasFullyFaithfulInverseImage`,
     `shapeFunctorRTopIsoOfHasFullyFaithfulInverseImage`,
     `shapeFunctorRTopIsoOfIsToposCellLike`,
     `isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage`,
     `isIntrinsicShapeEquivalence_of_isToposCellLike`,
     `intrinsicShapeIsoOfHasFullyFaithfulInverseImage`,
     `intrinsicShapeIsoOfIsToposCellLike`,
     `hasTrivialShape_iff_of_hasFullyFaithfulInverseImage`,
     `hasTrivialShape_iff_of_isToposCellLike`,
     `cellLike_shapeFunctorRTop_map_eq_unit`, and
     `isIso_shapeFunctorRTop_map_edge_of_hasFullyFaithfulInverseImage`,
     `isIso_shapeFunctorRTop_map_edge_of_isToposCellLike`.

3. **Compatibility with `CellLikeShapeEquivalence`**:
   * `cellLikeShapeEquivalence_iff_toposShape`,
     `cellLikeShapeEquivalence_iff_isRTopShapeEquivalence`,
     `cellLikeShapeEquivalence_iff_isIntrinsicShapeEquivalence`, and
     `cellLikeHasTrivialShape_iff_toposHasTrivialShape`: bridges the earlier parameterized
     `CellLikeShapeEquivalence` predicates to the unconditional §7.1.6 API without introducing a
     new shape-equivalence predicate.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ShapeFunctorRemark
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikeShapeGeneral

noncomputable section

variable {X Y : SSet.{u + 1}}

/-! ### Section 1: First clause — adjunction units are equivalences in `Fun(Y, Y)` -/

/-- For any geometric morphism `p : X ⟶ Y` of ∞-topoi and any unit transformation `η` of
`p^* ⊣ p_*`, the class `ToposShape.unitClass η` in `hFun(Y, Y)` is an isomorphism if and only if
`p^*` is fully faithful. -/
theorem isIso_unitClass_iff_hasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (ToposShape.unitClass η) ↔ HasFullyFaithfulInverseImage p := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  constructor
  · intro hIso
    refine (η.isFullyFaithful_iff_isIso_component hη).2 fun y ↦ ?_
    have hpt := (PointwiseIsomorphisms.isIso_homMk_iff _).1 hIso y
    have hedge : (((η.postcompose Y).component (functionSpaceVertexEquiv Y Y (𝟙 Y))).map
        (evalAtVertex y Y)).edge = (η.component y).edge :=
      (η.postcompose_component (functionSpaceVertexEquiv Y Y (𝟙 Y)) y).trans
        (congrArg (fun z ↦ (η.component z).edge)
          (evalAtVertex_app_functionSpaceVertexEquiv (𝟙 Y) y))
    exact isIso_homMk_of_edge_eq _ _ hedge hpt
  · exact ToposShape.isIso_unitClass_of_isFullyFaithful η hη

/-- **HTT Remark 7.3.6.3 (first clause, equivalences of unit characterizations).**
For any geometric morphism `p : X ⟶ Y` between ∞-topoi and any unit transformation
`η : 𝟙 Y ⟶ p^* ≫ p_*` (`η.IsUnit`), the following five conditions are equivalent:
1. `p^*` is fully faithful (`HasFullyFaithfulInverseImage p`);
2. `ToposShape.unitClass η` is an isomorphism in `hFun(Y, Y)`;
3. `η.h` is an equivalence cylinder in `Fun(Y, Y)`;
4. `η.component F : F ⟶ p_* p^* F` is an equivalence in `Y` for every object `F`;
5. `p^* ≫ p_*` is homotopic to `𝟙 Y`. -/
theorem unitEquivalence_tfae
    (p : GeometricMorphism.{u, u + 1} X Y)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    [HasFullyFaithfulInverseImage p,
      IsIso (ToposShape.unitClass η),
      IsEquivalenceCylinder η.h,
      ∀ F : Y _⦋0⦌, IsIso (HomotopyCategory.homMk (η.component F)),
      AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y)].TFAE := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  tfae_have 1 ↔ 2 := (isIso_unitClass_iff_hasFullyFaithfulInverseImage p η hη).symm
  tfae_have 1 ↔ 3 :=
    (CellLikeShapeEquivalence.isEquivalenceCylinder_unit_iff_isFullyFaithful_inverseImage
      p η hη).symm
  tfae_have 1 ↔ 4 := η.isFullyFaithful_iff_isIso_component hη
  tfae_have 1 ↔ 5 := hasFullyFaithfulInverseImage_iff_areHomotopic_id p
  tfae_finish

/-- If `p : X ⟶ Y` has fully faithful inverse image `p^*`, then every unit transformation
`η : 𝟙 Y ⟶ p^* ≫ p_*` represents an isomorphism `ToposShape.unitClass η` in `hFun(Y, Y)`. -/
theorem isIso_unitClass_of_hasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (ToposShape.unitClass η) :=
  (isIso_unitClass_iff_hasFullyFaithfulInverseImage p η hη).2 hp

/-- If `p : X ⟶ Y` is cell-like (for any properness predicate `Proper`, in particular
`IsProperGeometricMorphism`), then every unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` represents an
isomorphism `ToposShape.unitClass η` in `hFun(Y, Y)`. -/
theorem isIso_unitClass_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (ToposShape.unitClass η) :=
  isIso_unitClass_of_hasFullyFaithfulInverseImage p hp.2 η hη

/-- If `p : X ⟶ Y` is cell-like, then every unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` is an
equivalence cylinder in `Fun(Y, Y)`. -/
theorem isEquivalenceCylinder_unit_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsEquivalenceCylinder η.h :=
  CellLikeShapeEquivalence.isEquivalenceCylinder_unit_of_isFullyFaithful_inverseImage p hp.2 η hη

/-- If `p : X ⟶ Y` is cell-like, then every component `F ⟶ p_* p^* F` of a unit transformation
is an equivalence in `Y`. -/
theorem isIso_unit_component_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit)
    (F : Y _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (η.component F)) :=
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  (η.isFullyFaithful_iff_isIso_component hη).1 hp.2 F

/-- If `p : X ⟶ Y` is cell-like, then `p^* ≫ p_*` is homotopic to `𝟙 Y`. -/
theorem areHomotopic_unit_id_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) :=
  (hasFullyFaithfulInverseImage_iff_areHomotopic_id p).1 hp.2

/-! ### Section 2: Second clause & combined HTT Remark 7.3.6.3 via `shapeFunctorRTop` -/

/-- Every geometric morphism `p : X ⟶ Y` with fully faithful inverse image is mapped by the
unconditional shape functor `ToposShape.shapeFunctorRTop : hRTop ⥤ hPro(𝒮)` to an isomorphism
`Sh(X) ⟶ Sh(Y)` in `hPro(𝒮)`. Properness is not used. -/
theorem isIso_shapeFunctorRTop_map_of_hasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) :=
  isRTopShapeEquivalence_of_isFullyFaithful hp

/-- Every cell-like geometric morphism `p : X ⟶ Y` is a choice-free shape equivalence
(`ShapeFunctorRemark.IsRTopShapeEquivalence p`). -/
theorem isRTopShapeEquivalence_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    IsRTopShapeEquivalence p :=
  isRTopShapeEquivalence_of_isFullyFaithful hp.2

/-- Every cell-like geometric morphism `p : X ⟶ Y` is mapped by `ToposShape.shapeFunctorRTop` to
an isomorphism `Sh(X) ⟶ Sh(Y)` in `hPro(𝒮)`. -/
theorem isIso_shapeFunctorRTop_map_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) :=
  isRTopShapeEquivalence_of_isToposCellLike p hp

/-- The explicit isomorphism `Sh(X) ≅ Sh(Y)` in `hPro(𝒮)` induced by `ToposShape.shapeFunctorRTop`
on any geometric morphism `p : X ⟶ Y` with fully faithful inverse image. -/
def shapeFunctorRTopIsoOfHasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex p.sourceTopos)) ≅
      ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex p.targetTopos)) :=
  haveI : IsIso (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) :=
    isIso_shapeFunctorRTop_map_of_hasFullyFaithfulInverseImage p hp
  asIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)))

@[simp]
theorem shapeFunctorRTopIsoOfHasFullyFaithfulInverseImage_hom
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    (shapeFunctorRTopIsoOfHasFullyFaithfulInverseImage p hp).hom =
      ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) := by
  rfl

/-- The explicit isomorphism `Sh(X) ≅ Sh(Y)` in `hPro(𝒮)` induced by `ToposShape.shapeFunctorRTop`
on any cell-like geometric morphism `p : X ⟶ Y`. -/
def shapeFunctorRTopIsoOfIsToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex p.sourceTopos)) ≅
      ToposShape.shapeFunctorRTop.obj (HomotopyCategory.mk (toposVertex p.targetTopos)) :=
  shapeFunctorRTopIsoOfHasFullyFaithfulInverseImage p hp.2

@[simp]
theorem shapeFunctorRTopIsoOfIsToposCellLike_hom
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    (shapeFunctorRTopIsoOfIsToposCellLike p hp).hom =
      ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) := by
  rfl

/-- Every geometric morphism `p : X ⟶ Y` with fully faithful inverse image satisfies
`ToposShape.IsIntrinsicShapeEquivalence p` (its induced `ToposShape.intrinsicShapeMap` is an
isomorphism in `hPro(𝒮)`). -/
theorem isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    ToposShape.IsIntrinsicShapeEquivalence p :=
  ToposShape.isIso_intrinsicShapeMap_of_isFullyFaithful p.sourceTopos p.targetTopos p hp

/-- Every cell-like geometric morphism `p : X ⟶ Y` satisfies
`ToposShape.IsIntrinsicShapeEquivalence p`. -/
theorem isIntrinsicShapeEquivalence_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    ToposShape.IsIntrinsicShapeEquivalence p :=
  isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage p hp.2

/-- The explicit isomorphism `Sh(X) ≅ Sh(Y)` of intrinsic shapes in `hPro(𝒮)` induced by a
geometric morphism `p : X ⟶ Y` with fully faithful inverse image. -/
def intrinsicShapeIsoOfHasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    HomotopyCategory.mk p.sourceTopos.intrinsicShape ≅
      HomotopyCategory.mk p.targetTopos.intrinsicShape :=
  haveI : IsIso (ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p) :=
    isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage p hp
  asIso (ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p)

@[simp]
theorem intrinsicShapeIsoOfHasFullyFaithfulInverseImage_hom
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    (intrinsicShapeIsoOfHasFullyFaithfulInverseImage p hp).hom =
      ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p := by
  rfl

/-- The explicit isomorphism `Sh(X) ≅ Sh(Y)` of intrinsic shapes in `hPro(𝒮)` induced by a
cell-like geometric morphism `p : X ⟶ Y`. -/
def intrinsicShapeIsoOfIsToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    HomotopyCategory.mk p.sourceTopos.intrinsicShape ≅
      HomotopyCategory.mk p.targetTopos.intrinsicShape :=
  intrinsicShapeIsoOfHasFullyFaithfulInverseImage p hp.2

@[simp]
theorem intrinsicShapeIsoOfIsToposCellLike_hom
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    (intrinsicShapeIsoOfIsToposCellLike p hp).hom =
      ToposShape.intrinsicShapeMap p.sourceTopos p.targetTopos p := by
  rfl

/-- Unconditional preservation of `ToposShape.HasTrivialShape` in both directions along any
geometric morphism `p : X ⟶ Y` with fully faithful inverse image. -/
theorem hasTrivialShape_iff_of_hasFullyFaithfulInverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y :=
  isRTopShapeEquivalence_hasTrivialShape_iff (isRTopShapeEquivalence_of_isFullyFaithful hp)

/-- Unconditional preservation of `ToposShape.HasTrivialShape` in both directions along any
cell-like geometric morphism `p : X ⟶ Y`. -/
theorem hasTrivialShape_iff_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike Proper p) :
    ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y :=
  hasTrivialShape_iff_of_hasFullyFaithfulInverseImage p hp.2

/-- Any edge `e : Edge x y` in `rTop.{u}` represented by a geometric morphism `p` with fully
faithful inverse image is sent by `ToposShape.shapeFunctorRTop` to an isomorphism in `hPro(𝒮)`. -/
theorem isIso_shapeFunctorRTop_map_edge_of_hasFullyFaithfulInverseImage
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (he : AreHomotopic p.pushforward (ToposShape.edgePushforward e))
    (hp : HasFullyFaithfulInverseImage p) :
    IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk e)) :=
  (isIso_shapeFunctorRTop_map_homMk_iff_isRTopShapeEquivalence e p he).2
    (isRTopShapeEquivalence_of_isFullyFaithful hp)

/-- Any edge `e : Edge x y` in `rTop.{u}` represented by a cell-like geometric morphism `p` is sent
by `ToposShape.shapeFunctorRTop` to an isomorphism in `hPro(𝒮)`. -/
theorem isIso_shapeFunctorRTop_map_edge_of_isToposCellLike
    {Proper : ∀ {A B : SSet.{u + 1}}, GeometricMorphism.{u, u + 1} A B → Prop}
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (he : AreHomotopic p.pushforward (ToposShape.edgePushforward e))
    (hp : IsToposCellLike Proper p) :
    IsIso (ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk e)) :=
  isIso_shapeFunctorRTop_map_edge_of_hasFullyFaithfulInverseImage e p he hp.2

/-- Explicit unit-origin identity behind HTT Remark 7.3.6.3: for any geometric morphism
`p : X ⟶ Y` with fully faithful inverse image, any `q : Y ⟶ spaces.{u}`, and any adjunction unit
`η : 𝟙 Y ⟶ p^* ≫ p_*` (`η.IsUnit`), the unit class `ToposShape.unitClass η` is an isomorphism in
`hFun(Y, Y)` whose whiskering by `q^*` and `q_*` matches
`ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p))` in
`hPro(𝒮)` up to the canonical object comparison isomorphisms `shapeFunctorRTopObjIso`. -/
theorem cellLike_shapeFunctorRTop_map_eq_unit
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (ToposShape.unitClass η) ∧
    IsIso (ToposShape.shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge p))) ∧
    (shapeFunctorRTopObjIso (p.comp q)).inv ≫
        ToposShape.shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge p)) ≫
        (shapeFunctorRTopObjIso q).hom =
      ToposShape.proHomEquiv
        (ToposShape.isProSpace_shapeFunctor q)
        (ToposShape.isProSpace_shapeFunctor (p.comp q))
        ((mapHomotopyCategory ((pre q.inverseImage).app spaces.{u})).map
          ((mapHomotopyCategory ((ihom Y).map q.pushforward)).map
            (ToposShape.unitClass η))) := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  exact ⟨isIso_unitClass_of_hasFullyFaithfulInverseImage p hp η hη,
    isIso_shapeFunctorRTop_map_of_hasFullyFaithfulInverseImage p hp,
    shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_unit p q η hη⟩

/-- **HTT Remark 7.3.6.3 (without properness).** Let `p : X ⟶ Y` be a geometric morphism between
arbitrary ∞-topoi whose inverse image `p^*` is fully faithful (`HasFullyFaithfulInverseImage p`).
Then:
1. Every unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` is an equivalence of functors in `Fun(Y, Y)`
   (`IsIso (ToposShape.unitClass η)` and `IsEquivalenceCylinder η.h`), and
   `AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y)`.
2. `p` induces an equivalence of shapes `Sh(X) ⟶ Sh(Y)` in `hPro(𝒮)` unconditionally:
   `ToposShape.shapeFunctorRTop` sends `p` to an isomorphism (`IsRTopShapeEquivalence p`),
   `ToposShape.intrinsicShapeMap` is an isomorphism (`ToposShape.IsIntrinsicShapeEquivalence p`),
   and `ToposShape.IsShapeEquivalence p q` holds for every `q : Y ⟶ spaces.{u}`.
3. `ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y`. -/
theorem hasFullyFaithfulInverseImage_unit_and_shapeEquivalence
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : HasFullyFaithfulInverseImage p) :
    (letI : Y.Quasicategory := p.leftExact.1
      ∀ (η : AdjunctionUnitTransformation p.inverseImage p.pushforward),
        η.IsUnit → IsIso (ToposShape.unitClass η) ∧ IsEquivalenceCylinder η.h) ∧
    AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) ∧
    IsRTopShapeEquivalence p ∧
    ToposShape.IsIntrinsicShapeEquivalence p ∧
    (∀ q : GeometricMorphism.{u, u + 1} Y spaces.{u}, ToposShape.IsShapeEquivalence p q) ∧
    (ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y) := by
  refine ⟨fun η hη ↦ ⟨isIso_unitClass_of_hasFullyFaithfulInverseImage p hp η hη,
      CellLikeShapeEquivalence.isEquivalenceCylinder_unit_of_isFullyFaithful_inverseImage
        p hp η hη⟩,
    (hasFullyFaithfulInverseImage_iff_areHomotopic_id p).1 hp,
    isRTopShapeEquivalence_of_isFullyFaithful hp,
    isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage p hp,
    fun q ↦ ToposShape.isShapeEquivalence_of_isFullyFaithful p q hp,
    hasTrivialShape_iff_of_hasFullyFaithfulInverseImage p hp⟩

/-- **HTT Remark 7.3.6.3.** Let `p : X ⟶ Y` be a cell-like geometric morphism between arbitrary
∞-topoi (`IsToposCellLike IsProperGeometricMorphism p`, HTT Definition 7.3.6.1). Then:
1. Every unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` is an equivalence of functors in `Fun(Y, Y)`
   (`IsIso (ToposShape.unitClass η)` and `IsEquivalenceCylinder η.h`), and
   `AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y)`.
2. `p` induces an equivalence of shapes `Sh(X) ⟶ Sh(Y)` in `hPro(𝒮)` (HTT §7.1.6):
   `ToposShape.shapeFunctorRTop` sends `p` to an isomorphism (`IsRTopShapeEquivalence p`),
   `ToposShape.intrinsicShapeMap` is an isomorphism (`ToposShape.IsIntrinsicShapeEquivalence p`),
   and `ToposShape.IsShapeEquivalence p q` holds for every `q : Y ⟶ spaces.{u}`.
3. `ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y`.

Properness is not used in the proof; see `hasFullyFaithfulInverseImage_unit_and_shapeEquivalence`
for the form assuming only `HasFullyFaithfulInverseImage p`. -/
theorem cellLike_unit_and_shapeEquivalence
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    (letI : Y.Quasicategory := p.leftExact.1
      ∀ (η : AdjunctionUnitTransformation p.inverseImage p.pushforward),
        η.IsUnit → IsIso (ToposShape.unitClass η) ∧ IsEquivalenceCylinder η.h) ∧
    AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) ∧
    IsRTopShapeEquivalence p ∧
    ToposShape.IsIntrinsicShapeEquivalence p ∧
    (∀ q : GeometricMorphism.{u, u + 1} Y spaces.{u}, ToposShape.IsShapeEquivalence p q) ∧
    (ToposShape.HasTrivialShape X ↔ ToposShape.HasTrivialShape Y) :=
  hasFullyFaithfulInverseImage_unit_and_shapeEquivalence p hp.2

/-! ### Section 3: Compatibility bridges with `CellLikeShapeEquivalence` -/

/-- The earlier parameterized predicate `CellLikeShapeEquivalence.IsShapeEquivalence p q` is
equivalent to the canonical `Pro(𝒮)` predicate `ToposShape.IsShapeEquivalence p q`. -/
theorem cellLikeShapeEquivalence_iff_toposShape
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    CellLikeShapeEquivalence.IsShapeEquivalence p q ↔ ToposShape.IsShapeEquivalence p q := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  obtain ⟨e, he_eq, he_val⟩ := ToposShape.exists_shapeClass_eq_homMk p q η hη
  rw [CellLikeShapeEquivalence.isShapeEquivalence_iff_forall_isUnit]
  have hL : (∀ (η' : AdjunctionUnitTransformation p.inverseImage p.pushforward),
      η'.IsUnit → IsEquivalenceCylinder (CellLikeShapeEquivalence.shapeComparison p q η').h) ↔
      IsEquivalenceCylinder (CellLikeShapeEquivalence.shapeComparison p q η).h :=
    ⟨fun h ↦ h η hη, fun h η' hη' ↦
      (CellLikeShapeEquivalence.isEquivalenceCylinder_shapeComparison_iff_of_isUnit
        p q hη hη').1 h⟩
  rw [hL, CellLikeShapeEquivalence.isEquivalenceCylinder_shapeComparison_iff p q η]
  rw [ToposShape.IsShapeEquivalence, ToposShape.isIso_shapeMap_iff, ← he_eq,
    PointwiseIsomorphisms.isIso_homMk_iff]
  refine forall_congr' fun K ↦ ?_
  constructor
  · intro hK
    exact isIso_homMk_of_edge_eq _ _ (he_val K).symm hK
  · intro hK
    exact isIso_homMk_of_edge_eq _ _ (he_val K) hK

/-- `CellLikeShapeEquivalence.IsShapeEquivalence p q` is equivalent to the choice-free predicate
`ShapeFunctorRemark.IsRTopShapeEquivalence p` (independent of `q : Y ⟶ spaces.{u}`). -/
theorem cellLikeShapeEquivalence_iff_isRTopShapeEquivalence
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    CellLikeShapeEquivalence.IsShapeEquivalence p q ↔ IsRTopShapeEquivalence p :=
  (cellLikeShapeEquivalence_iff_toposShape p q).trans
    (isRTopShapeEquivalence_iff_isShapeEquivalence p q).symm

/-- `CellLikeShapeEquivalence.IsShapeEquivalence p q` is equivalent to the intrinsic predicate
`ToposShape.IsIntrinsicShapeEquivalence p` (independent of `q : Y ⟶ spaces.{u}`). -/
theorem cellLikeShapeEquivalence_iff_isIntrinsicShapeEquivalence
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    CellLikeShapeEquivalence.IsShapeEquivalence p q ↔ ToposShape.IsIntrinsicShapeEquivalence p :=
  (cellLikeShapeEquivalence_iff_toposShape p q).trans
    (ToposShape.isShapeEquivalence_iff_isIntrinsicShapeEquivalence p q)

/-- `CellLikeShapeEquivalence.HasTrivialShape q` agrees with the choice-free predicate
`ToposShape.HasTrivialShape X` for every geometric morphism `q : X ⟶ spaces.{u}`. -/
theorem cellLikeHasTrivialShape_iff_toposHasTrivialShape
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    CellLikeShapeEquivalence.HasTrivialShape q ↔ ToposShape.HasTrivialShape X :=
  (ToposShape.hasTrivialShape_iff_areHomotopic q).symm

end

end HigherToposTheory.CellLikeShapeGeneral
