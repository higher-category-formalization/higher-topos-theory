module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter6.EtaleComposites
public import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
public import HigherToposTheory.Chapter6.SliceMappingSpaces
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter6.UniversalColimits
public import Mathlib.CategoryTheory.Widesubcategory

import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.ReflectiveTopos
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.CategoryTheory.LiftingProperties.Limits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.RightAdjointUniqueness
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.SpacesDescent.SliceTriangleComposition

/-!
# Étale geometric morphisms and the slice Cartesian fibration

This module formalizes [HTT Remarks 6.3.5.3 and
6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635) (Lurie, *Higher Topos Theory*,
April 9, 2017, printed pp. 617–619, PDF pp. 635–637).

## HTT Remark 6.3.5.3

- `LeftGeometricMorphism`: left-adjoint orientation `f^* : Y ⟶ X` of a geometric morphism of
  ∞-topoi, with canonical equivalence `leftRightEquiv` to `GeometricMorphism X Y`.
- `IsEtaleLeftGeometricMorphism` and `IsEtaleRightGeometricMorphism`: étaleness of bare functors
  in the left-adjoint (`f^* : Y ⟶ X`) and right-adjoint (`f_* : X ⟶ Y`) orientations.
- `isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism`: a geometric morphism
  `f^* : Y ⟶ X` is étale if and only if its right adjoint `f_* : X ⟶ Y` is étale.
- Closure under identities, categorical equivalences, and composition in both orientations
  (`isEtale_geometricMorphismId`, `LeftGeometricMorphism.isEtale_id`,
  `GeometricMorphism.isEtale_of_categoricalEquivalences_inverseImage`,
  `GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward`,
  `GeometricMorphism.IsEtale.comp`, `LeftGeometricMorphism.IsEtale.comp`, and their bare-functor
  counterparts), together with cancellation (`LeftGeometricMorphism.isEtale_comp_iff`).
- Subcategory comparison between left- and right-adjoint orientations:
  - At the hom-∞-category level: `adjointFunctorEquivalence_of_section_restricts` and
    `exists_adjointFunctorEquivalence_restricts` factor the general restriction of HTT Proposition
    5.2.6.2 to any pair of adjoint-invariant full subcomplexes of `Fun^L` and `Fun^R`, retaining
    both the strict inclusion-compatibility equation and the vertexwise adjunction (matching the
    comparison contract of Hub #3752 for HTT Definition 6.3.1.10 / Remark 6.3.1.11). Specializing
    to étale morphisms yields `etaleAdjointFunctorEquivalence_of_section`,
    `exists_etaleAdjointFunctorEquivalence`, and on equivalence cores
    `exists_etaleAdjointCoreEquivalence`.
  - At the homotopy-category level: `HomotopyRTopEt` and `HomotopyLTopEt` are constructed as
    Mathlib `WideSubcategory` subcategories of `HomotopyRTop` and `HomotopyLTop`, with faithful
    `wideSubcategoryInclusion` functors and equivalence `homotopyRTopEtEquivLTopEtOp :
    HomotopyRTopEt ≌ (HomotopyLTopEt)ᵒᵖ` restricting `homotopyRTopEquivLTopOp :
    HomotopyRTop ≌ (HomotopyLTop)ᵒᵖ` compatibly with the inclusions.

## HTT Remark 6.3.5.10

For any ∞-topos `X` in `SSet.{u + 1}`:
- `targetEval X : Fun(Δ¹, X) ⟶ X` is both a Cartesian fibration (`isCartesianFibration_targetEval`)
  and a coCartesian fibration (`isCocartesianFibration_targetEval`), whose strict fiber over
  `U : X _⦋0⦌` is an ∞-topos (`isInfinityTopos_targetEvalFiber`) canonically equivalent to the slice
  ∞-topos `X_{/U}` (`categoricalEquivalences_targetEvalFiber_comparison`).
- For every morphism `α : Δ[1] ⟶ X` (from `U` to `V`), every Cartesian pullback functor
  `α^* : X_{/V} ⟶ X_{/U}` has a left adjoint which is a slicewise equivalence
  (`exists_leftAdjoint_slicewiseEquivalence_slicePullback`), is an étale inverse image functor
  (`isEtaleInverseImage_slicePullback`, `isInverseImageFunctor_slicePullback`), and is the inverse
  image of an étale geometric morphism `X_{/U} ⟶ X_{/V}`
  (`exists_etaleGeometricMorphism_slicePullback`,
  `exists_etaleLeftGeometricMorphism_slicePullback`, and on strict arrow fibers
  `exists_etaleGeometricMorphism_arrowPullback`), compatible with the slice projections over `X`
  (`areHomotopic_slicePullback_comp_sliceInverseImage`).
- Pullback transitions are functorial on identities (`areHomotopic_slicePullback_const`), homotopic
  edges (`areHomotopic_slicePullback_of_homMk_eq`), and 2-simplices
  (`areHomotopic_slicePullback_comp`), assembling into functors
  `sliceHomotopyFunctor : (X.HomotopyCategory)ᵒᵖ ⥤ HomotopyLTopEt` and
  `sliceHomotopyRightFunctor : X.HomotopyCategory ⥤ HomotopyRTopEt`.
- Over a final object `t` of `X`, the slice projection `X_{/t} ⟶ X` is a trivial Kan fibration and
  yields an étale equivalence `X_{/t} ≃ X` (`exists_etaleEquivalence_sliceOverFinal`,
  `nonempty_sliceHomotopyFunctor_finalIso`), and pullback along `U ⟶ t` corresponds to the slice
  inverse image `π_U^* : X ⟶ X_{/U}` (`areHomotopic_slicePullback_toFinal`).
- Étale-over-`X` characterization: Corollary 6.3.5.9 identifies maps over `X` between étale
  ∞-topoi as automatically étale (`isEtale_of_comm_over_etale`,
  `isEtale_of_comm_pushforward_over_etale`, `isEtaleLeftGeometricMorphism_of_comm_over_etale`);
  Remark 6.3.5.7 gives the mapping-space equivalence `Map_X(U, V) ≃ Map_{LTop_{X/}}(X_{/V}, X_{/U})`
  with all fiber points étale (`exists_etaleSlice_mappingSpace_equivalence`); and the essential image
  consists precisely of the étale ∞-topoi over `X` (`exists_sliceEquivalence_of_isEtale`,
  `isEtale_iff_exists_sliceEquivalence`).

## Open premises and planned-row boundaries

- The global ∞-categories `LTop` and `RTop` are defined in **HTT Definition 6.3.1.5** (Hub #3205),
  and their global ∞-categorical antiequivalence `LTop ≃ RTopᵒᵖ` is **HTT Corollary 6.3.1.8**
  (Hub #3280); neither is yet defined in the Book. (By contrast, **HTT Definition 6.3.1.10** and
  **Remark 6.3.1.11**—tracked in Hub #3752—concern the pairwise functor ∞-categories `Fun_*(X, Y)`
  and `Fun^*(Y, X)`.)
- Both `6.3.5.3` and `6.3.5.10` accordingly remain `planned` in `docs/ledger.csv`:
  - For **Remark 6.3.5.3**, the global ∞-categorical subcategories `LTop^ét`, `RTop^ét` and the
    global antiequivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ` remain open premises pending 6.3.1.5 / 6.3.1.8
    (Hub #3205, #3280).
  - For **Remark 6.3.5.10** (and downstream Hub #3650), `sliceHomotopyFunctor` lands in
    `HomotopyLTopEt` without the coslice target `(LTop^ét)_{X/}`; the global coherent classifier
    `χ : Xᵒᵖ ⟶ (LTop^ét)_{X/}` and the identification of the abstract mapping-space equivalence
    `Map_X(U, V) ≃ Map_{LTop_{X/}}(X_{/V}, X_{/U})` with the map induced on morphisms by `χ` and
    the chosen pullback functor remain open premises pending 6.3.1.5 / 6.3.1.8.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint cylinderMappingFiber
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFibration

noncomputable section

/-! ### Auxiliary lemmas on étale equivalences -/

private theorem isEtaleInverseImage_of_categoricalEquivalences_aux {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e)
    {t : B _⦋0⦌} (ht : IsFinal B t) : IsEtaleInverseImage e := by
  obtain ⟨e', he', h₁, h₂⟩ := exists_homotopyInverse' he
  have hadj : IsQuasicategoryLeftAdjoint e' e := isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁
  exact (IsSlicewiseEquivalence.of_categoricalEquivalences he').isEtaleInverseImage hadj ht

private theorem isEtaleInverseImage_id_aux {X : SSet.{v}} [X.Quasicategory]
    {t : X _⦋0⦌} (ht : IsFinal X t) : IsEtaleInverseImage (𝟙 X) :=
  isEtaleInverseImage_of_categoricalEquivalences_aux (categoricalEquivalences.id_mem X) ht

/-! ### Part 1: Left- and right-adjoint orientations of étale geometric morphisms (HTT Remark 6.3.5.3) -/

section Remark6353

set_option linter.checkUnivs false in
/-- Left-adjoint orientation `f^* : Y ⟶ X` of a geometric morphism of ∞-topoi. -/
structure LeftGeometricMorphism (Y X : SSet.{max (u + 1) v}) where
  /-- The domain `Y` of the inverse image functor is an ∞-topos. -/
  sourceTopos : IsInfinityTopos.{u, v} Y
  /-- The codomain `X` of the inverse image functor is an ∞-topos. -/
  targetTopos : IsInfinityTopos.{u, v} X
  /-- The left exact left adjoint `f^* : Y ⟶ X`. -/
  inverseImage : Y ⟶ X
  /-- The right adjoint direct image `f_* : X ⟶ Y`. -/
  pushforward : X ⟶ Y
  /-- The adjunction `f^* ⊣ f_*`. -/
  adjunction : IsQuasicategoryLeftAdjoint inverseImage pushforward
  /-- The inverse image `f^*` is left exact. -/
  leftExact : IsLeftExact inverseImage

/-- Pass from a left-adjoint geometric morphism `f^* : Y ⟶ X` to the corresponding right-adjoint
geometric morphism `f_* : X ⟶ Y`. -/
@[expose] def LeftGeometricMorphism.toGeometricMorphism {Y X : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} Y X) : GeometricMorphism.{u, v} X Y where
  sourceTopos := f.targetTopos
  targetTopos := f.sourceTopos
  pushforward := f.pushforward
  inverseImage := f.inverseImage
  adjunction := f.adjunction
  leftExact := f.leftExact

/-- Pass from a right-adjoint geometric morphism `f_* : X ⟶ Y` to its left-adjoint orientation
`f^* : Y ⟶ X`. -/
@[expose] def LeftGeometricMorphism.ofGeometricMorphism {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) : LeftGeometricMorphism.{u, v} Y X where
  sourceTopos := f.targetTopos
  targetTopos := f.sourceTopos
  inverseImage := f.inverseImage
  pushforward := f.pushforward
  adjunction := f.adjunction
  leftExact := f.leftExact

/-- Canonical bijection between left-adjoint geometric morphisms `Y ⟶ X` and right-adjoint
geometric morphisms `X ⟶ Y`. -/
@[expose] def leftRightEquiv (Y X : SSet.{max (u + 1) v}) :
    LeftGeometricMorphism.{u, v} Y X ≃ GeometricMorphism.{u, v} X Y where
  toFun := LeftGeometricMorphism.toGeometricMorphism
  invFun := LeftGeometricMorphism.ofGeometricMorphism
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity geometric morphism `𝟙 X : X ⟶ X` (right-adjoint orientation). -/
@[expose] def geometricMorphismId {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    GeometricMorphism.{u, v} X X := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact
    { sourceTopos := hX
      targetTopos := hX
      pushforward := 𝟙 X
      inverseImage := 𝟙 X
      adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Category.comp_id]; exact .refl _) (by rw [Category.comp_id]; exact .refl _)
      leftExact := isLeftExact_of_isIso (𝟙 X) }

@[simp]
theorem geometricMorphismId_pushforward {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : (geometricMorphismId hX).pushforward = 𝟙 X := rfl

@[simp]
theorem geometricMorphismId_inverseImage {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : (geometricMorphismId hX).inverseImage = 𝟙 X := rfl

/-- The identity left-adjoint geometric morphism `𝟙 X : X ⟶ X`. -/
@[expose] def LeftGeometricMorphism.id {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : LeftGeometricMorphism.{u, v} X X :=
  LeftGeometricMorphism.ofGeometricMorphism (geometricMorphismId hX)

@[simp]
theorem LeftGeometricMorphism.id_inverseImage {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : (LeftGeometricMorphism.id hX).inverseImage = 𝟙 X := rfl

@[simp]
theorem LeftGeometricMorphism.id_pushforward {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : (LeftGeometricMorphism.id hX).pushforward = 𝟙 X := rfl

/-- Composition of left-adjoint geometric morphisms `f^* : X ⟶ Y` and `g^* : Y ⟶ Z`. The inverse
images compose in forward order and the pushforwards compose in reverse order. -/
@[expose] def LeftGeometricMorphism.comp {X Y Z : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} X Y) (g : LeftGeometricMorphism.{u, v} Y Z) :
    LeftGeometricMorphism.{u, v} X Z :=
  LeftGeometricMorphism.ofGeometricMorphism (g.toGeometricMorphism.comp f.toGeometricMorphism)

@[simp]
theorem LeftGeometricMorphism.comp_inverseImage {X Y Z : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} X Y) (g : LeftGeometricMorphism.{u, v} Y Z) :
    (f.comp g).inverseImage = f.inverseImage ≫ g.inverseImage := rfl

@[simp]
theorem LeftGeometricMorphism.comp_pushforward {X Y Z : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} X Y) (g : LeftGeometricMorphism.{u, v} Y Z) :
    (f.comp g).pushforward = g.pushforward ≫ f.pushforward := rfl

@[simp]
theorem LeftGeometricMorphism.toGeometricMorphism_comp {X Y Z : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} X Y) (g : LeftGeometricMorphism.{u, v} Y Z) :
    (f.comp g).toGeometricMorphism = g.toGeometricMorphism.comp f.toGeometricMorphism := rfl

/-- **HTT Remark 6.3.5.3.** A left-adjoint geometric morphism `f^* : Y ⟶ X` is *étale* if and only
if its right adjoint `f_* : X ⟶ Y` is étale. -/
@[expose] def LeftGeometricMorphism.IsEtale {Y X : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} Y X) : Prop :=
  f.toGeometricMorphism.IsEtale

theorem LeftGeometricMorphism.isEtale_iff_toGeometricMorphism {Y X : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} Y X) :
    f.IsEtale ↔ f.toGeometricMorphism.IsEtale :=
  Iff.rfl

theorem LeftGeometricMorphism.isEtale_iff_pushforward {Y X : SSet.{max (u + 1) v}}
    (f : LeftGeometricMorphism.{u, v} Y X) :
    f.IsEtale ↔ ∃ (U : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y) (e : X ⟶ simplicialOvercategory U)
      (p : Y ⟶ simplicialOvercategory U) (q : simplicialOvercategory U ⟶ Y),
      categoricalEquivalences e ∧
        IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p ∧
        IsQuasicategoryLeftAdjoint p q ∧ AreHomotopic f.pushforward (e ≫ q) :=
  f.toGeometricMorphism.isEtale_iff_pushforward

set_option linter.checkUnivs false in
/-- A functor `f : X ⟶ Y` is a (right-adjoint) geometric morphism of ∞-topoi. -/
@[expose] def IsRightGeometricMorphism {X Y : SSet.{max (u + 1) v}} (f : X ⟶ Y) : Prop :=
  ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = f

set_option linter.checkUnivs false in
/-- A functor `f : Y ⟶ X` is a (left-adjoint) geometric morphism of ∞-topoi. -/
@[expose] def IsLeftGeometricMorphism {Y X : SSet.{max (u + 1) v}} (f : Y ⟶ X) : Prop :=
  ∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = f

set_option linter.checkUnivs false in
/-- A functor `f : X ⟶ Y` is an étale (right-adjoint) geometric morphism of ∞-topoi. -/
@[expose] def IsEtaleRightGeometricMorphism {X Y : SSet.{max (u + 1) v}} (f : X ⟶ Y) : Prop :=
  ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = f ∧ φ.IsEtale

set_option linter.checkUnivs false in
/-- A functor `f : Y ⟶ X` is an étale (left-adjoint) geometric morphism of ∞-topoi. -/
@[expose] def IsEtaleLeftGeometricMorphism {Y X : SSet.{max (u + 1) v}} (f : Y ⟶ X) : Prop :=
  ∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = f ∧ φ.IsEtale

theorem IsEtaleLeftGeometricMorphism.isLeftGeometricMorphism {Y X : SSet.{max (u + 1) v}}
    {f : Y ⟶ X} (hf : IsEtaleLeftGeometricMorphism.{u, v} f) :
    IsLeftGeometricMorphism.{u, v} f :=
  let ⟨φ, hφ, _⟩ := hf; ⟨φ, hφ⟩

theorem IsEtaleRightGeometricMorphism.isRightGeometricMorphism {X Y : SSet.{max (u + 1) v}}
    {f : X ⟶ Y} (hf : IsEtaleRightGeometricMorphism.{u, v} f) :
    IsRightGeometricMorphism.{u, v} f :=
  let ⟨φ, hφ, _⟩ := hf; ⟨φ, hφ⟩

/-- **[HTT Remark 6.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635).** Let
`fLeft : Y ⟶ X` be left adjoint to `fRight : X ⟶ Y`. Then `fLeft` is an étale left-adjoint
geometric morphism of ∞-topoi if and only if its right adjoint `fRight` is an étale right-adjoint
geometric morphism of ∞-topoi. -/
theorem isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism
    {X Y : SSet.{max (u + 1) v}} {fLeft : Y ⟶ X} {fRight : X ⟶ Y}
    (hadj : IsQuasicategoryLeftAdjoint fLeft fRight) :
    IsEtaleLeftGeometricMorphism.{u, v} fLeft ↔ IsEtaleRightGeometricMorphism.{u, v} fRight := by
  constructor
  · rintro ⟨φ, hφ, hEt⟩
    exact ⟨φ.replacePushforward fRight (hφ.symm ▸ hadj), rfl, hEt⟩
  · rintro ⟨φ, hφ, hEt⟩
    have : X.Quasicategory := φ.sourceTopos.quasicategory_ambient
    have : Y.Quasicategory := φ.targetTopos.quasicategory_ambient
    have hadj' : IsQuasicategoryLeftAdjoint fLeft φ.pushforward := hφ.symm ▸ hadj
    have hHom : AreHomotopic φ.inverseImage fLeft :=
      φ.adjunction.areHomotopic_of_commonRightAdjoint hadj'
    exact ⟨φ.replaceInverseImage fLeft hadj', rfl, hEt.of_areHomotopic hHom⟩

/-- Homotopy invariance of being an étale left-adjoint geometric morphism. -/
theorem isEtaleLeftGeometricMorphism_iff_of_areHomotopic {Y X : SSet.{max (u + 1) v}}
    {f g : Y ⟶ X} (h : AreHomotopic f g) :
    IsEtaleLeftGeometricMorphism.{u, v} f ↔ IsEtaleLeftGeometricMorphism.{u, v} g := by
  suffices key : ∀ {f g : Y ⟶ X}, AreHomotopic f g →
      IsEtaleLeftGeometricMorphism.{u, v} f → IsEtaleLeftGeometricMorphism.{u, v} g from
    ⟨key h, key h.symm⟩
  rintro f g h ⟨φ, rfl, hEt⟩
  have : Y.Quasicategory := φ.targetTopos.quasicategory_ambient
  have : X.Quasicategory := φ.sourceTopos.quasicategory_ambient
  exact ⟨φ.replaceInverseImage g ((h.isQuasicategoryLeftAdjoint_iff_left _).1 φ.adjunction),
    rfl, hEt.of_areHomotopic h⟩

/-- Homotopy invariance of being an étale right-adjoint geometric morphism. -/
theorem isEtaleRightGeometricMorphism_iff_of_areHomotopic {X Y : SSet.{max (u + 1) v}}
    {f g : X ⟶ Y} (h : AreHomotopic f g) :
    IsEtaleRightGeometricMorphism.{u, v} f ↔ IsEtaleRightGeometricMorphism.{u, v} g := by
  suffices key : ∀ {f g : X ⟶ Y}, AreHomotopic f g →
      IsEtaleRightGeometricMorphism.{u, v} f → IsEtaleRightGeometricMorphism.{u, v} g from
    ⟨key h, key h.symm⟩
  rintro f g h ⟨φ, rfl, hEt⟩
  have : Y.Quasicategory := φ.targetTopos.quasicategory_ambient
  have : X.Quasicategory := φ.sourceTopos.quasicategory_ambient
  exact ⟨φ.replacePushforward g ((h.isQuasicategoryLeftAdjoint_iff_right _).1 φ.adjunction),
    rfl, hEt⟩

section UniverseUPlusOne

variable {X Y Z : SSet.{u + 1}}

/-- For ∞-topoi in `SSet.{u + 1}`, a functor `f : Y ⟶ X` is an étale left-adjoint geometric
morphism if and only if it is an inverse image functor and an étale inverse image. -/
theorem isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X) (f : Y ⟶ X) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} f ↔
      IsInverseImageFunctor f ∧ IsEtaleInverseImage f := by
  constructor
  · rintro ⟨φ, rfl, hEt⟩
    exact ⟨.of_geometricMorphism φ, hEt⟩
  · rintro ⟨hInv, hEt⟩
    obtain ⟨g, hg⟩ := hY.exists_rightAdjoint hX hInv.1
    exact ⟨⟨hX, hY, g, f, hg, hInv.2⟩, rfl, hEt⟩

/-- For ∞-topoi in `SSet.{u + 1}`, a functor `f : X ⟶ Y` is an étale right-adjoint geometric
morphism if and only if it admits the pushforward factorization `X ≃ Y_{/U} ⟶ Y` of HTT p. 617. -/
theorem isEtaleRightGeometricMorphism_iff_factorization
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) (f : X ⟶ Y) :
    IsEtaleRightGeometricMorphism.{u, u + 1} f ↔
      ∃ (U : (Δ[0] : SSet.{u + 1}) ⟶ Y) (e : X ⟶ simplicialOvercategory U)
        (p : Y ⟶ simplicialOvercategory U) (q : simplicialOvercategory U ⟶ Y),
        categoricalEquivalences e ∧
          IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p ∧
          IsQuasicategoryLeftAdjoint p q ∧ AreHomotopic f (e ≫ q) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  constructor
  · rintro ⟨φ, rfl, hEt⟩
    exact φ.isEtale_iff_pushforward.1 hEt
  · rintro ⟨U, e, p, q, he, hp, hq, hfac⟩
    have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
    obtain ⟨e', he', h₁, h₂⟩ := exists_homotopyInverse' he
    have hadj_eq : IsQuasicategoryLeftAdjoint (p ≫ e') (e ≫ q) :=
      isQuasicategoryLeftAdjoint_comp p e' q e hq
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
    have hadj_f : IsQuasicategoryLeftAdjoint (p ≫ e') f :=
      hadj_eq.of_areHomotopic_right hfac.symm
    have hLeftExact : IsLeftExact (p ≫ e') :=
      (hp.isLeftExact_right hY.admitsFiniteColimits_op).comp
        (isLeftExact_of_categoricalEquivalences he')
    let φ : GeometricMorphism.{u, u + 1} X Y := ⟨hX, hY, f, p ≫ e', hadj_f, hLeftExact⟩
    refine ⟨φ, rfl, φ.isEtale_iff_pushforward.2 ⟨U, e, p, q, he, hp, hq, hfac⟩⟩

/-- Identity geometric morphisms are étale. -/
theorem isEtale_geometricMorphismId (hX : IsInfinityTopos.{u, u + 1} X) :
    (geometricMorphismId hX).IsEtale := by
  have := hX.quasicategory_ambient
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  exact isEtaleInverseImage_id_aux ht

/-- Identity left-adjoint geometric morphisms are étale. -/
theorem LeftGeometricMorphism.isEtale_id (hX : IsInfinityTopos.{u, u + 1} X) :
    (LeftGeometricMorphism.id hX).IsEtale :=
  isEtale_geometricMorphismId hX

theorem isEtaleLeftGeometricMorphism_id (hX : IsInfinityTopos.{u, u + 1} X) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (𝟙 X) :=
  ⟨geometricMorphismId hX, rfl, isEtale_geometricMorphismId hX⟩

theorem isEtaleRightGeometricMorphism_id (hX : IsInfinityTopos.{u, u + 1} X) :
    IsEtaleRightGeometricMorphism.{u, u + 1} (𝟙 X) :=
  ⟨geometricMorphismId hX, rfl, isEtale_geometricMorphismId hX⟩

/-- Every geometric morphism whose inverse image is a categorical equivalence is étale. -/
theorem GeometricMorphism.isEtale_of_categoricalEquivalences_inverseImage
    (φ : GeometricMorphism.{u, u + 1} X Y) (he : categoricalEquivalences φ.inverseImage) :
    φ.IsEtale := by
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  obtain ⟨t, ht⟩ := φ.sourceTopos.connectivityAmbient.exists_isFinal
  exact isEtaleInverseImage_of_categoricalEquivalences_aux he ht

/-- Every geometric morphism whose pushforward is a categorical equivalence is étale. -/
theorem GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward
    (φ : GeometricMorphism.{u, u + 1} X Y) (he : categoricalEquivalences φ.pushforward) :
    φ.IsEtale := by
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  obtain ⟨e', he', h₁, h₂⟩ := exists_homotopyInverse' he
  have hHom : AreHomotopic φ.inverseImage e' :=
    φ.adjunction.areHomotopic_of_commonRightAdjoint
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
  obtain ⟨t, ht⟩ := φ.sourceTopos.connectivityAmbient.exists_isFinal
  exact (isEtaleInverseImage_of_categoricalEquivalences_aux he' ht).of_areHomotopic hHom.symm

theorem isEtaleRightGeometricMorphism_of_categoricalEquivalences
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsEtaleRightGeometricMorphism.{u, u + 1} e := by
  obtain ⟨φ, rfl, -, -⟩ := exists_geometricMorphism_of_equivalence hX hY he
  exact ⟨φ, rfl, GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward φ he⟩

theorem isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    {e : Y ⟶ X} (he : categoricalEquivalences e) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} e := by
  have := hY.quasicategory_ambient
  have := hX.quasicategory_ambient
  obtain ⟨e', he', h₁, h₂⟩ := exists_homotopyInverse' he
  exact (isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)).2
      (isEtaleRightGeometricMorphism_of_categoricalEquivalences hX hY he')

/-- Composition of étale geometric morphisms is étale (right-adjoint orientation). -/
theorem GeometricMorphism.IsEtale.comp {f : GeometricMorphism.{u, u + 1} X Y}
    {g : GeometricMorphism.{u, u + 1} Y Z} (hf : f.IsEtale) (hg : g.IsEtale) :
    (f.comp g).IsEtale :=
  (GeometricMorphism.isEtale_comp_iff f hg).2 hf

/-- Composition of étale left-adjoint geometric morphisms is étale. -/
theorem LeftGeometricMorphism.IsEtale.comp {f : LeftGeometricMorphism.{u, u + 1} X Y}
    {g : LeftGeometricMorphism.{u, u + 1} Y Z} (hf : f.IsEtale) (hg : g.IsEtale) :
    (f.comp g).IsEtale :=
  GeometricMorphism.IsEtale.comp hg hf

/-- Cancellation of étale left-adjoint geometric morphisms (HTT Corollary 6.3.5.9 in the
left-adjoint orientation). -/
theorem LeftGeometricMorphism.isEtale_comp_iff {f : LeftGeometricMorphism.{u, u + 1} X Y}
    (hf : f.IsEtale) (g : LeftGeometricMorphism.{u, u + 1} Y Z) :
    (f.comp g).IsEtale ↔ g.IsEtale :=
  GeometricMorphism.isEtale_comp_iff g.toGeometricMorphism hf

theorem isEtaleLeftGeometricMorphism_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsEtaleLeftGeometricMorphism.{u, u + 1} f)
    (hg : IsEtaleLeftGeometricMorphism.{u, u + 1} g) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (f ≫ g) := by
  obtain ⟨φ, rfl, hφ⟩ := hf
  obtain ⟨ψ, rfl, hψ⟩ := hg
  exact ⟨ψ.comp φ, rfl, GeometricMorphism.IsEtale.comp hψ hφ⟩

theorem isEtaleRightGeometricMorphism_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsEtaleRightGeometricMorphism.{u, u + 1} f)
    (hg : IsEtaleRightGeometricMorphism.{u, u + 1} g) :
    IsEtaleRightGeometricMorphism.{u, u + 1} (f ≫ g) := by
  obtain ⟨φ, rfl, hφ⟩ := hf
  obtain ⟨ψ, rfl, hψ⟩ := hg
  exact ⟨φ.comp ψ, rfl, GeometricMorphism.IsEtale.comp hφ hψ⟩

/-! #### Hom-∞-category comparison: `Fun^{ét,*}(Y, X) ≃ (Fun^{ét}_*(X, Y))ᵒᵖ` -/

/-- The full subcategory of `FunLeft Y X` spanned by étale left-adjoint geometric morphisms
`Y ⟶ X`. -/
@[expose] def etaleLeftGeometricSubcomplex (Y X : SSet.{u + 1}) :
    (FunLeft Y X : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (FunLeft Y X : SSet.{u + 1}) fun x ↦
    IsEtaleLeftGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x).val)

/-- The full subcategory of `FunRight X Y` spanned by étale right-adjoint geometric morphisms
`X ⟶ Y`. -/
@[expose] def etaleRightGeometricSubcomplex (X Y : SSet.{u + 1}) :
    (FunRight X Y : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (FunRight X Y : SSet.{u + 1}) fun x ↦
    IsEtaleRightGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv X Y (HomotopyCategory.objEquiv x).val)

theorem quasicategory_etaleLeftGeometricSubcomplex (Y X : SSet.{u + 1})
    [Y.Quasicategory] [X.Quasicategory] :
    (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}).Quasicategory := by
  have : (FunLeft Y X : SSet.{u + 1}).Quasicategory := leftQuasicategory
  exact fullSubcategory_quasicategory _

theorem quasicategory_etaleRightGeometricSubcomplex (X Y : SSet.{u + 1})
    [X.Quasicategory] [Y.Quasicategory] :
    (etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).Quasicategory := by
  have : (FunRight X Y : SSet.{u + 1}).Quasicategory := by
    have := functorSimplicialSet_quasicategory X Y
    exact fullSubcategory_quasicategory _
  exact fullSubcategory_quasicategory _

theorem mem_etaleLeftGeometricSubcomplex_zero {Y X : SSet.{u + 1}}
    (v : (FunLeft Y X : SSet.{u + 1}) _⦋0⦌) :
    v ∈ (etaleLeftGeometricSubcomplex Y X).obj (op ⦋0⦌) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (functorSimplicialSetVertexEquiv Y X v.val) :=
  mem_fullSubcategory_obj_zero _ v

theorem mem_etaleRightGeometricSubcomplex_zero {X Y : SSet.{u + 1}}
    (v : (FunRight X Y : SSet.{u + 1}) _⦋0⦌) :
    v ∈ (etaleRightGeometricSubcomplex X Y).obj (op ⦋0⦌) ↔
      IsEtaleRightGeometricMorphism.{u, u + 1} (functorSimplicialSetVertexEquiv X Y v.val) :=
  mem_fullSubcategory_obj_zero _ v

/-! #### Shared restriction of HTT Proposition 5.2.6.2 to adjoint-invariant full subcategories -/

private theorem adjoint_paired_endpoints {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (p : (Paired C D) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app (op ⦋0⦌) p).val)
      (functorSimplicialSetVertexEquiv D C
        (SSet.opObjEquiv ((rightEndpoint C D).app (op ⦋0⦌) p)).val) := by
  have h := Families.adjoint_at p.property (𝟙 (Δ[0] : SSet.{v}))
  rwa [leftAt_id, rightAt_id] at h

private theorem pairedFullSubcategory_mem_iff {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {PL : ObjectProperty (FunLeft C D : SSet.{v}).HomotopyCategory}
    {PR : ObjectProperty (FunRight D C : SSet.{v}).HomotopyCategory}
    (hAdj : ∀ (x : (FunLeft C D : SSet.{v}) _⦋0⦌) (y : (FunRight D C : SSet.{v}) _⦋0⦌),
      IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C D x.val)
        (functorSimplicialSetVertexEquiv D C y.val) →
      (PL (HomotopyCategory.mk x) ↔ PR (HomotopyCategory.mk y)))
    (d : SimplexCategoryᵒᵖ) (σ : (Paired C D).obj d) :
    σ ∈ ((fullSubcategory (FunLeft C D : SSet.{v}) PL).preimage (leftEndpoint C D)).obj d ↔
      SSet.opObjEquiv ((rightEndpoint C D).app d σ) ∈
        (fullSubcategory (FunRight D C : SSet.{v}) PR).obj d := by
  let BL := fullSubcategory (FunLeft C D : SSet.{v}) PL
  let BR := fullSubcategory (FunRight D C : SSet.{v}) PR
  let P := Paired C D
  constructor
  · intro hσ v
    let rv : ⦋0⦌ ⟶ d.unop := SimplexCategory.rev.map v
    have hvL : (FunLeft C D : SSet.{v}).map rv.op ((leftEndpoint C D).app d σ) ∈
        BL.obj (op ⦋0⦌) :=
      (mem_fullSubcategory_obj_zero _ _).2 (hσ rv)
    have hnatL : (FunLeft C D : SSet.{v}).map rv.op ((leftEndpoint C D).app d σ) =
        (leftEndpoint C D).app (op ⦋0⦌) (P.map rv.op σ) :=
      (NatTrans.naturality_apply (leftEndpoint C D) rv.op σ).symm
    rw [hnatL] at hvL
    have hPR := (hAdj _ _ (adjoint_paired_endpoints (P.map rv.op σ))).1
      ((mem_fullSubcategory_obj_zero PL _).1 hvL)
    have hnatR : ((FunRight D C : SSet.{v}).op).map rv.op ((rightEndpoint C D).app d σ) =
        (rightEndpoint C D).app (op ⦋0⦌) (P.map rv.op σ) :=
      (NatTrans.naturality_apply (rightEndpoint C D) rv.op σ).symm
    have hrev : (FunRight D C : SSet.{v}).map v.op
          (SSet.opObjEquiv ((rightEndpoint C D).app d σ)) =
        SSet.opObjEquiv (((FunRight D C : SSet.{v}).op).map rv.op
          ((rightEndpoint C D).app d σ)) := by
      change (FunRight D C : SSet.{v}).map v.op _ =
        (FunRight D C : SSet.{v}).map (SimplexCategory.rev.map rv).op _
      rw [SimplexCategory.rev_map_rev_map]
      rfl
    rw [hrev, hnatR]
    exact hPR
  · intro hσ v
    let rv : ⦋0⦌ ⟶ d.unop := SimplexCategory.rev.map v
    have hvR : PR (HomotopyCategory.mk
        ((FunRight D C : SSet.{v}).map rv.op
          (SSet.opObjEquiv ((rightEndpoint C D).app d σ)))) := hσ rv
    have hrev : (FunRight D C : SSet.{v}).map rv.op
          (SSet.opObjEquiv ((rightEndpoint C D).app d σ)) =
        SSet.opObjEquiv (((FunRight D C : SSet.{v}).op).map v.op
          ((rightEndpoint C D).app d σ)) := rfl
    have hnatR : ((FunRight D C : SSet.{v}).op).map v.op ((rightEndpoint C D).app d σ) =
        (rightEndpoint C D).app (op ⦋0⦌) (P.map v.op σ) :=
      (NatTrans.naturality_apply (rightEndpoint C D) v.op σ).symm
    rw [hrev, hnatR] at hvR
    have hPL := (hAdj _ _ (adjoint_paired_endpoints (P.map v.op σ))).2 hvR
    have hnatL : (FunLeft C D : SSet.{v}).map v.op ((leftEndpoint C D).app d σ) =
        (leftEndpoint C D).app (op ⦋0⦌) (P.map v.op σ) :=
      (NatTrans.naturality_apply (leftEndpoint C D) v.op σ).symm
    rw [hnatL]
    exact hPL

private theorem isPullback_subcomplex_preimage {P Q : SSet.{v}} (f : P ⟶ Q) (B : Q.Subcomplex) :
    let PE : P.Subcomplex := B.preimage f
    let pB : (PE : SSet.{v}) ⟶ (B : SSet.{v}) :=
      Subcomplex.lift (PE.ι ≫ f) (by rintro d _ ⟨σ, rfl⟩; exact σ.property)
    IsPullback PE.ι pB f B.ι := by
  intro PE pB
  have hpB_comp : pB ≫ B.ι = PE.ι ≫ f := Subcomplex.lift_ι _ _
  have hmem (s : PullbackCone f B.ι) : Subcomplex.range s.fst ≤ PE := by
    rintro d _ ⟨x, rfl⟩
    have hx : f.app d (s.fst.app d x) = B.ι.app d (s.snd.app d x) :=
      ConcreteCategory.congr_hom (congr_app s.condition d) x
    change f.app d (s.fst.app d x) ∈ B.obj d
    rw [hx]
    exact (s.snd.app d x).property
  exact ⟨⟨hpB_comp.symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (hmem s))
    (fun s ↦ Subcomplex.lift_ι s.fst (hmem s))
    (fun s ↦ (cancel_mono B.ι).1 (by
      rw [Category.assoc, hpB_comp, Subcomplex.lift_ι_assoc s.fst (hmem s), s.condition]))
    (fun s m h₁ _ ↦ (cancel_mono PE.ι).1
      (h₁.trans (Subcomplex.lift_ι s.fst (hmem s)).symm))⟩⟩

private theorem isPullback_subcomplex_op_preimage {P R : SSet.{v}} (g : P ⟶ R.op)
    (PE : P.Subcomplex) (C : R.Subcomplex)
    (hiff : ∀ (d : SimplexCategoryᵒᵖ) (σ : P.obj d), σ ∈ PE.obj d ↔ SSet.opObjEquiv (g.app d σ) ∈ C.obj d) :
    ∃ pC : (PE : SSet.{v}) ⟶ (C : SSet.{v}).op,
      IsPullback PE.ι pC g (opFunctor.map C.ι) := by
  let pC : (PE : SSet.{v}) ⟶ (C : SSet.{v}).op :=
    { app := fun d ↦ TypeCat.ofHom fun (σ : PE.toSSet.obj d) ↦
        (SSet.opObjEquiv (X := (C : SSet.{v}))).symm
          ⟨SSet.opObjEquiv (g.app d σ.val), (hiff d σ.val).1 σ.property⟩
      naturality := fun d₁ d₂ k ↦ by
        ext σ
        apply (SSet.opObjEquiv (X := (C : SSet.{v}))).injective
        apply Subtype.ext
        exact congrArg SSet.opObjEquiv (ConcreteCategory.congr_hom (g.naturality k) σ.val) }
  have hpC_comp : pC ≫ opFunctor.map C.ι = PE.ι ≫ g := by
    ext d σ
    exact SSet.opObjEquiv.injective rfl
  have hmem (s : PullbackCone g (opFunctor.map C.ι)) : Subcomplex.range s.fst ≤ PE := by
    rintro d _ ⟨x, rfl⟩
    refine (hiff d (s.fst.app d x)).2 ?_
    have hx : g.app d (s.fst.app d x) = (opFunctor.map C.ι).app d (s.snd.app d x) :=
      ConcreteCategory.congr_hom (congr_app s.condition d) x
    rw [hx]
    exact (SSet.opObjEquiv (s.snd.app d x)).property
  have : Mono (opFunctor.map C.ι) := inferInstanceAs (Mono (SSet.opEquivalence.functor.map C.ι))
  refine ⟨pC, ⟨hpC_comp.symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (hmem s))
    (fun s ↦ Subcomplex.lift_ι s.fst (hmem s))
    (fun s ↦ (cancel_mono (opFunctor.map C.ι)).1 (by
      rw [Category.assoc, hpC_comp, Subcomplex.lift_ι_assoc s.fst (hmem s), s.condition]))
    (fun s m h₁ _ ↦ (cancel_mono PE.ι).1
      (h₁.trans (Subcomplex.lift_ι s.fst (hmem s)).symm))⟩⟩

/-- **Shared restriction of HTT Proposition 5.2.6.2 (every section).**
Given quasicategories `C` and `D` and full subcategories `BL ⊆ Fun^L(C, D)` and `BR ⊆ Fun^R(D, C)`
whose vertex predicates correspond under `IsQuasicategoryLeftAdjoint`, every section `s` of
`leftEndpoint C D` restricts to a categorical equivalence `F_sub : BL ⟶ BRᵒᵖ` commuting strictly
with the inclusions into `Fun^L(C, D) ⟶ Fun^R(D, C)ᵒᵖ` and sending each vertex of `BL` to a right
adjoint. This factors the restriction machinery shared between geometric morphisms (HTT Remark
6.3.1.11 / Hub #3752) and étale geometric morphisms (HTT Remark 6.3.5.3 / Hub #3891). -/
theorem adjointFunctorEquivalence_of_section_restricts
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {PL : ObjectProperty (FunLeft C D : SSet.{v}).HomotopyCategory}
    {PR : ObjectProperty (FunRight D C : SSet.{v}).HomotopyCategory}
    (hAdj : ∀ (x : (FunLeft C D : SSet.{v}) _⦋0⦌) (y : (FunRight D C : SSet.{v}) _⦋0⦌),
      IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C D x.val)
        (functorSimplicialSetVertexEquiv D C y.val) →
      (PL (HomotopyCategory.mk x) ↔ PR (HomotopyCategory.mk y)))
    {s : (FunLeft C D : SSet.{v}) ⟶ Paired C D}
    (hs : s ≫ leftEndpoint C D = 𝟙 _) :
    let BL := fullSubcategory (FunLeft C D : SSet.{v}) PL
    let BR := fullSubcategory (FunRight D C : SSet.{v}) PR
    ∃ F_sub : (BL : SSet.{v}) ⟶ (BR : SSet.{v}).op,
      categoricalEquivalences F_sub ∧
      F_sub ≫ opFunctor.map BR.ι = BL.ι ≫ (s ≫ rightEndpoint C D) ∧
      ∀ v : (BL : SSet.{v}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv C D v.val.val)
          (functorSimplicialSetVertexEquiv D C
            (SSet.opObjEquiv (F_sub.app (op ⦋0⦌) v)).val.val) := by
  intro BL BR
  let PE : (Paired C D).Subcomplex := BL.preimage (leftEndpoint C D)
  let pL : (PE : SSet.{v}) ⟶ (BL : SSet.{v}) :=
    Subcomplex.lift (PE.ι ≫ leftEndpoint C D) (by rintro d _ ⟨σ, rfl⟩; exact σ.property)
  have sqL : IsPullback PE.ι pL (leftEndpoint C D) BL.ι :=
    isPullback_subcomplex_preimage (leftEndpoint C D) BL
  obtain ⟨pR, sqR⟩ := isPullback_subcomplex_op_preimage (rightEndpoint C D) PE BR
    (pairedFullSubcategory_mem_iff hAdj)
  have hEnd := TwistedAttachment.endpointFibrations (C := C) (D := D)
  have hpL : (monomorphisms SSet.{v}).rlp pL := fun _ _ i hi ↦ by
    have := hEnd.1 i hi; exact sqL.hasLiftingProperty i
  have hpR : (monomorphisms SSet.{v}).rlp pR := fun _ _ i hi ↦ by
    have := hEnd.2 i hi; exact sqR.hasLiftingProperty i
  let s_sub : (BL : SSet.{v}) ⟶ (PE : SSet.{v}) :=
    Subcomplex.lift (BL.ι ≫ s) (by
      rintro d _ ⟨x, rfl⟩
      change (leftEndpoint C D).app d (s.app d (BL.ι.app d x)) ∈ BL.obj d
      have hsec := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) (BL.ι.app d x)
      change (leftEndpoint C D).app d (s.app d (BL.ι.app d x)) = BL.ι.app d x at hsec
      rw [hsec]
      exact x.property)
  have hs_sub_ι : s_sub ≫ PE.ι = BL.ι ≫ s := Subcomplex.lift_ι _ _
  have hs_sub : s_sub ≫ pL = 𝟙 _ := by
    apply (cancel_mono BL.ι).1
    rw [Category.id_comp, Category.assoc, sqL.w.symm, ← Category.assoc, hs_sub_ι, Category.assoc,
      hs, Category.comp_id]
  have hF_cat : categoricalEquivalences (s_sub ≫ pR) :=
    categoricalEquivalences.comp_mem s_sub pR
      (categoricalEquivalences.of_postcomp s_sub pL (categoricalEquivalence_of_rlp_monomorphisms hpL)
        (hs_sub ▸ categoricalEquivalences.id_mem _))
      (categoricalEquivalence_of_rlp_monomorphisms hpR)
  refine ⟨s_sub ≫ pR, hF_cat, ?_, fun v ↦ ?_⟩
  · rw [Category.assoc, sqR.w.symm, ← Category.assoc, hs_sub_ι, Category.assoc]
  · have hadj := adjoint_paired_endpoints (s_sub.app (op ⦋0⦌) v).val
    have hvl : ((leftEndpoint C D).app (op ⦋0⦌) (s_sub.app (op ⦋0⦌) v).val) = v.val := by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hs_sub (op ⦋0⦌)) v
      have hv' : BL.ι.app (op ⦋0⦌) (pL.app (op ⦋0⦌) (s_sub.app (op ⦋0⦌) v)) = v.val :=
        congrArg (BL.ι.app (op ⦋0⦌)) hv
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sqL.w.symm (op ⦋0⦌))
        (s_sub.app (op ⦋0⦌) v)
      exact hw.symm.trans hv'
    have hvr : SSet.opObjEquiv ((rightEndpoint C D).app (op ⦋0⦌) (s_sub.app (op ⦋0⦌) v).val) =
        (SSet.opObjEquiv ((s_sub ≫ pR).app (op ⦋0⦌) v)).val := by
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sqR.w.symm (op ⦋0⦌))
        (s_sub.app (op ⦋0⦌) v)
      exact (congrArg SSet.opObjEquiv hw).symm
    rw [hvl, hvr] at hadj
    exact hadj

/-- **Shared restriction of HTT Proposition 5.2.6.2 (existential form).**
There exists a categorical equivalence `F : Fun^L(C, D) ⟶ Fun^R(D, C)ᵒᵖ` (from Proposition
5.2.6.2) together with a categorical equivalence `F_sub : BL ⟶ BRᵒᵖ` commuting strictly with the
subcomplex inclusions and sending every vertex of `BL` to a right adjoint. -/
theorem exists_adjointFunctorEquivalence_restricts
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {PL : ObjectProperty (FunLeft C D : SSet.{v}).HomotopyCategory}
    {PR : ObjectProperty (FunRight D C : SSet.{v}).HomotopyCategory}
    (hAdj : ∀ (x : (FunLeft C D : SSet.{v}) _⦋0⦌) (y : (FunRight D C : SSet.{v}) _⦋0⦌),
      IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv C D x.val)
        (functorSimplicialSetVertexEquiv D C y.val) →
      (PL (HomotopyCategory.mk x) ↔ PR (HomotopyCategory.mk y))) :
    let BL := fullSubcategory (FunLeft C D : SSet.{v}) PL
    let BR := fullSubcategory (FunRight D C : SSet.{v}) PR
    ∃ (F : (FunLeft C D : SSet.{v}) ⟶ (FunRight D C : SSet.{v}).op)
      (F_sub : (BL : SSet.{v}) ⟶ (BR : SSet.{v}).op),
      categoricalEquivalences F ∧
      categoricalEquivalences F_sub ∧
      F_sub ≫ opFunctor.map BR.ι = BL.ι ≫ F ∧
      ∀ v : (BL : SSet.{v}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv C D v.val.val)
          (functorSimplicialSetVertexEquiv D C
            (SSet.opObjEquiv (F_sub.app (op ⦋0⦌) v)).val.val) := by
  let B := (⊥ : (FunLeft C D : SSet.{v}).Subcomplex)
  obtain ⟨s, hs, _, hF⟩ := TwistedAttachment.relativeComparison B.ι
    (Subcomplex.isInitialBot.to (Paired C D)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨F_sub, hFsub, hcomm, hadj⟩ := adjointFunctorEquivalence_of_section_restricts hAdj hs
  exact ⟨s ≫ rightEndpoint C D, F_sub, hF, hFsub, hcomm, hadj⟩

/-- **Étale hom-∞-category antiequivalence (HTT Remark 6.3.5.3 + Proposition 5.2.6.2, every
section).** Every section `s` of `leftEndpoint Y X` restricts to a categorical equivalence
`F_et : Fun^{ét,*}(Y, X) ⟶ Fun^{ét}_*(X, Y)ᵒᵖ` commuting strictly with the inclusions into
`Fun^L(Y, X) ⟶ Fun^R(X, Y)ᵒᵖ` and sending each étale inverse image to a right adjoint. -/
theorem etaleAdjointFunctorEquivalence_of_section [Y.Quasicategory] [X.Quasicategory]
    {s : (FunLeft Y X : SSet.{u + 1}) ⟶ Paired Y X}
    (hs : s ≫ leftEndpoint Y X = 𝟙 _) :
    ∃ F_et : (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) ⟶
        (etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).op,
      categoricalEquivalences F_et ∧
      F_et ≫ opFunctor.map (etaleRightGeometricSubcomplex X Y).ι =
        (etaleLeftGeometricSubcomplex Y X).ι ≫ (s ≫ rightEndpoint Y X) ∧
      ∀ v : (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val.val)
          (functorSimplicialSetVertexEquiv X Y
            (SSet.opObjEquiv (F_et.app (op ⦋0⦌) v)).val.val) :=
  adjointFunctorEquivalence_of_section_restricts
    (PL := fun x ↦ IsEtaleLeftGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x).val))
    (PR := fun x ↦ IsEtaleRightGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv X Y (HomotopyCategory.objEquiv x).val))
    (fun _ _ hadj ↦ isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism hadj) hs

/-- **Étale hom-∞-category antiequivalence (HTT Remark 6.3.5.3 + Proposition 5.2.6.2).** For any
∞-topoi `X` and `Y`, the canonical antiequivalence `F : Fun^L(Y, X) ⟶ Fun^R(X, Y)ᵒᵖ` of
Proposition 5.2.6.2 restricts strictly along the inclusions to a categorical equivalence
`F_et : Fun^{ét,*}(Y, X) ⟶ Fun^{ét}_*(X, Y)ᵒᵖ` sending each étale left-adjoint geometric morphism
to a right adjoint. -/
theorem exists_etaleAdjointFunctorEquivalence (hY : IsInfinityTopos.{u, u + 1} Y)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ (F : (FunLeft Y X : SSet.{u + 1}) ⟶ (FunRight X Y : SSet.{u + 1}).op)
      (F_et : (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) ⟶
        (etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).op),
      categoricalEquivalences F ∧
      categoricalEquivalences F_et ∧
      F_et ≫ opFunctor.map (etaleRightGeometricSubcomplex X Y).ι =
        (etaleLeftGeometricSubcomplex Y X).ι ≫ F ∧
      ∀ v : (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val.val)
          (functorSimplicialSetVertexEquiv X Y
            (SSet.opObjEquiv (F_et.app (op ⦋0⦌) v)).val.val) := by
  have := hY.quasicategory_ambient
  have := hX.quasicategory_ambient
  exact exists_adjointFunctorEquivalence_restricts
    (PL := fun x ↦ IsEtaleLeftGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x).val))
    (PR := fun x ↦ IsEtaleRightGeometricMorphism.{u, u + 1}
      (functorSimplicialSetVertexEquiv X Y (HomotopyCategory.objEquiv x).val))
    (fun _ _ hadj ↦ isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism hadj)

/-- On equivalence cores (mapping spaces), passing to right adjoints restricts the core of
`Fun^L(Y, X) ⟶ Fun^R(X, Y)ᵒᵖ` strictly along the inclusions to a categorical equivalence (homotopy
equivalence of Kan complexes) `core(Fun^{ét,*}(Y, X)) ⟶ core(Fun^{ét}_*(X, Y)ᵒᵖ)` sending each
vertex to a right adjoint. -/
theorem exists_etaleAdjointCoreEquivalence (hY : IsInfinityTopos.{u, u + 1} Y)
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ (F : (FunLeft Y X : SSet.{u + 1}) ⟶ (FunRight X Y : SSet.{u + 1}).op)
      (F_core : (equivalenceCore (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) :
          SSet.{u + 1}) ⟶
        (equivalenceCore (etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).op :
          SSet.{u + 1})),
      categoricalEquivalences F ∧
      categoricalEquivalences F_core ∧
      F_core ≫ equivalenceCoreMap (opFunctor.map (etaleRightGeometricSubcomplex X Y).ι) =
        equivalenceCoreMap (etaleLeftGeometricSubcomplex Y X).ι ≫ equivalenceCoreMap F ∧
      ∀ v : (equivalenceCore (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1}) :
          SSet.{u + 1}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val.val.val)
          (functorSimplicialSetVertexEquiv X Y
            (SSet.opObjEquiv (F_core.app (op ⦋0⦌) v).val).val.val) := by
  have := hY.quasicategory_ambient
  have := hX.quasicategory_ambient
  have := quasicategory_etaleLeftGeometricSubcomplex Y X
  have := quasicategory_etaleRightGeometricSubcomplex X Y
  have : ((etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).op).Quasicategory := quasicategory_op
  obtain ⟨F, F_et, hF, hFet, hcomm, hadj⟩ := exists_etaleAdjointFunctorEquivalence hY hX
  have := equivalenceCore_kanComplex (etaleLeftGeometricSubcomplex Y X : SSet.{u + 1})
  have := equivalenceCore_kanComplex (etaleRightGeometricSubcomplex X Y : SSet.{u + 1}).op
  refine ⟨F, equivalenceCoreMap F_et, hF,
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hFet),
    ?_, fun v ↦ hadj v.val⟩
  apply (cancel_mono (equivalenceCore (FunRight X Y : SSet.{u + 1}).op).ι).1
  simp only [Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc, hcomm]

/-! #### Homotopy-category comparison: `hRTop^ét ≃ (hLTop^ét)ᵒᵖ` -/

/-- A bundled ∞-topos in `SSet.{u + 1}` with `u`-small colimits. -/
structure InfinityTopos where
  /-- The underlying simplicial set. -/
  carrier : SSet.{u + 1}
  /-- Proof that `carrier` is an ∞-topos. -/
  isInfinityTopos : IsInfinityTopos.{u, u + 1} carrier

instance (X : InfinityTopos.{u}) : X.carrier.Quasicategory :=
  X.isInfinityTopos.quasicategory_ambient

/-- Equivalence relation of homotopy on right-adjoint geometric morphisms. -/
@[expose] def rightGeometricSetoid (X Y : InfinityTopos.{u}) :
    Setoid (GeometricMorphism.{u, u + 1} X.carrier Y.carrier) where
  r f g := AreHomotopic f.pushforward g.pushforward
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence relation of homotopy on left-adjoint geometric morphisms. -/
@[expose] def leftGeometricSetoid (Y X : InfinityTopos.{u}) :
    Setoid (LeftGeometricMorphism.{u, u + 1} Y.carrier X.carrier) where
  r f g := AreHomotopic f.inverseImage g.inverseImage
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Objects of the homotopy category `hRTop` of ∞-topoi and right-adjoint geometric morphisms. -/
structure HomotopyRTop where
  /-- The underlying ∞-topos. -/
  topos : InfinityTopos.{u}

/-- Objects of the homotopy category `hLTop` of ∞-topoi and left-adjoint geometric morphisms. -/
structure HomotopyLTop where
  /-- The underlying ∞-topos. -/
  topos : InfinityTopos.{u}

instance : Category.{u + 1} HomotopyRTop.{u} where
  Hom X Y := Quotient (rightGeometricSetoid X.topos Y.topos)
  id X := Quotient.mk _ (geometricMorphismId X.topos.isInfinityTopos)
  comp {X Y Z} := Quotient.lift₂ (fun f g ↦ Quotient.mk _ (f.comp g)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ((h₁.comp_right _).trans (h₂.comp_left _))
  id_comp := by
    intro X Y f
    refine Quotient.inductionOn f fun φ ↦ Quotient.sound ?_
    change AreHomotopic (𝟙 X.topos.carrier ≫ φ.pushforward) φ.pushforward
    rw [Category.id_comp]; exact .refl _
  comp_id := by
    intro X Y f
    refine Quotient.inductionOn f fun φ ↦ Quotient.sound ?_
    change AreHomotopic (φ.pushforward ≫ 𝟙 Y.topos.carrier) φ.pushforward
    rw [Category.comp_id]; exact .refl _
  assoc := by
    intro W X Y Z f g h
    refine Quotient.inductionOn₃ f g h fun φ ψ χ ↦ Quotient.sound ?_
    change AreHomotopic ((φ.pushforward ≫ ψ.pushforward) ≫ χ.pushforward)
      (φ.pushforward ≫ ψ.pushforward ≫ χ.pushforward)
    rw [Category.assoc]; exact .refl _

instance : Category.{u + 1} HomotopyLTop.{u} where
  Hom Y X := Quotient (leftGeometricSetoid Y.topos X.topos)
  id X := Quotient.mk _ (LeftGeometricMorphism.id X.topos.isInfinityTopos)
  comp {X Y Z} := Quotient.lift₂ (fun f g ↦ Quotient.mk _ (f.comp g)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ((h₁.comp_right _).trans (h₂.comp_left _))
  id_comp := by
    intro X Y f
    refine Quotient.inductionOn f fun φ ↦ Quotient.sound ?_
    change AreHomotopic (𝟙 X.topos.carrier ≫ φ.inverseImage) φ.inverseImage
    rw [Category.id_comp]; exact .refl _
  comp_id := by
    intro X Y f
    refine Quotient.inductionOn f fun φ ↦ Quotient.sound ?_
    change AreHomotopic (φ.inverseImage ≫ 𝟙 Y.topos.carrier) φ.inverseImage
    rw [Category.comp_id]; exact .refl _
  assoc := by
    intro W X Y Z f g h
    refine Quotient.inductionOn₃ f g h fun φ ψ χ ↦ Quotient.sound ?_
    change AreHomotopic ((φ.inverseImage ≫ ψ.inverseImage) ≫ χ.inverseImage)
      (φ.inverseImage ≫ ψ.inverseImage ≫ χ.inverseImage)
    rw [Category.assoc]; exact .refl _

/-- Étale right-adjoint geometric morphisms form a multiplicative morphism property on
`HomotopyRTop`. -/
@[expose] def HomotopyRTop.IsEtale : MorphismProperty HomotopyRTop.{u} :=
  fun _ _ f ↦ Quotient.liftOn f (fun φ ↦ φ.IsEtale) fun φ ψ h ↦ propext <| by
    have hInv := (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage φ ψ).1 h
    exact ⟨fun hφ ↦ hφ.of_areHomotopic hInv, fun hψ ↦ hψ.of_areHomotopic hInv.symm⟩

/-- Étale left-adjoint geometric morphisms form a multiplicative morphism property on
`HomotopyLTop`. -/
@[expose] def HomotopyLTop.IsEtale : MorphismProperty HomotopyLTop.{u} :=
  fun _ _ f ↦ Quotient.liftOn f (fun φ ↦ φ.IsEtale) fun _ _ h ↦ propext
    ⟨fun hφ ↦ hφ.of_areHomotopic h, fun hψ ↦ hψ.of_areHomotopic h.symm⟩

instance : HomotopyRTop.IsEtale.{u}.IsMultiplicative where
  id_mem X := isEtale_geometricMorphismId X.topos.isInfinityTopos
  comp_mem f g hf hg :=
    Quotient.inductionOn₂ f g (fun _ _ hφ hψ ↦ GeometricMorphism.IsEtale.comp hφ hψ) hf hg

instance : HomotopyLTop.IsEtale.{u}.IsMultiplicative where
  id_mem X := LeftGeometricMorphism.isEtale_id X.topos.isInfinityTopos
  comp_mem f g hf hg :=
    Quotient.inductionOn₂ f g (fun _ _ hφ hψ ↦ LeftGeometricMorphism.IsEtale.comp hφ hψ) hf hg

/-- The étale homotopy wide subcategory `hRTop^ét` of `hRTop`. -/
abbrev HomotopyRTopEt := WideSubcategory HomotopyRTop.IsEtale.{u}

/-- The étale homotopy wide subcategory `hLTop^ét` of `hLTop`. -/
abbrev HomotopyLTopEt := WideSubcategory HomotopyLTop.IsEtale.{u}

/-- Wide subcategory inclusion `hRTop^ét ⥤ hRTop`. -/
abbrev homotopyRTopEtInclusion : HomotopyRTopEt.{u} ⥤ HomotopyRTop.{u} :=
  wideSubcategoryInclusion HomotopyRTop.IsEtale.{u}

/-- Wide subcategory inclusion `hLTop^ét ⥤ hLTop`. -/
abbrev homotopyLTopEtInclusion : HomotopyLTopEt.{u} ⥤ HomotopyLTop.{u} :=
  wideSubcategoryInclusion HomotopyLTop.IsEtale.{u}

/-- Canonical contravariant equivalence `hRTop ≃ hLTopᵒᵖ`. -/
@[expose] def homotopyRTopToLTopOp : HomotopyRTop.{u} ⥤ (HomotopyLTop.{u})ᵒᵖ where
  obj X := op ⟨X.topos⟩
  map {X Y} f := Quiver.Hom.op <| Quotient.liftOn f
    (fun φ ↦ Quotient.mk _ (LeftGeometricMorphism.ofGeometricMorphism φ))
    fun φ ψ h ↦ Quotient.sound
      ((GeometricMorphism.areHomotopic_pushforward_iff_inverseImage φ ψ).1 h)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- Inverse equivalence `hLTopᵒᵖ ⥤ hRTop`. -/
@[expose] def homotopyLTopOpToRTop : (HomotopyLTop.{u})ᵒᵖ ⥤ HomotopyRTop.{u} where
  obj X := ⟨X.unop.topos⟩
  map {X Y} f := Quotient.liftOn f.unop
    (fun φ ↦ Quotient.mk _ φ.toGeometricMorphism)
    fun φ ψ h ↦ Quotient.sound
      ((GeometricMorphism.areHomotopic_pushforward_iff_inverseImage
        φ.toGeometricMorphism ψ.toGeometricMorphism).2 h)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    refine Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- The canonical equivalence of homotopy categories `hRTop ≃ hLTopᵒᵖ`. -/
@[expose] def homotopyRTopEquivLTopOp : HomotopyRTop.{u} ≌ (HomotopyLTop.{u})ᵒᵖ where
  functor := homotopyRTopToLTopOp
  inverse := homotopyLTopOpToRTop
  unitIso := NatIso.ofComponents
    (fun (X : HomotopyRTop.{u}) ↦ eqToIso (by cases X; rfl))
    fun {X Y} f ↦ by
      rcases X with ⟨tX⟩
      rcases Y with ⟨tY⟩
      refine Quotient.inductionOn f fun _ ↦ ?_
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents
    (fun (X : (HomotopyLTop.{u})ᵒᵖ) ↦ eqToIso (by rcases X with ⟨⟨t⟩⟩; rfl))
    fun {X Y} f ↦ by
      rcases X with ⟨⟨tX⟩⟩
      rcases Y with ⟨⟨tY⟩⟩
      rcases f with ⟨f⟩
      refine Quotient.inductionOn f fun _ ↦ ?_
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp := fun ⟨t⟩ ↦ by
    change homotopyRTopToLTopOp.map (𝟙 (HomotopyRTop.mk t)) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- **HTT Remark 6.3.5.3 (homotopy-category level).** The canonical equivalence `hRTop ≃ hLTopᵒᵖ`
restricts to an equivalence of wide subcategories `hRTop^ét ≃ (hLTop^ét)ᵒᵖ`. -/
@[expose] def homotopyRTopEtToLTopEtOp : HomotopyRTopEt.{u} ⥤ (HomotopyLTopEt.{u})ᵒᵖ where
  obj X := op ⟨⟨X.obj.topos⟩⟩
  map {X Y} f := Quiver.Hom.op ⟨(homotopyRTopToLTopOp.map f.hom).unop, by
    rcases f with ⟨f, hf⟩
    exact Quotient.inductionOn f (fun _ hφ ↦ hφ) hf⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    exact Quotient.inductionOn₂ f g (fun _ _ _ _ ↦ rfl) hf hg

@[expose] def homotopyLTopEtOpToRTopEt : (HomotopyLTopEt.{u})ᵒᵖ ⥤ HomotopyRTopEt.{u} where
  obj X := ⟨⟨X.unop.obj.topos⟩⟩
  map {X Y} f := ⟨homotopyLTopOpToRTop.map (Quiver.Hom.op f.unop.hom), by
    rcases f with ⟨⟨f, hf⟩⟩
    exact Quotient.inductionOn f (fun _ hφ ↦ hφ) hf⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    rcases f with ⟨⟨f, hf⟩⟩
    rcases g with ⟨⟨g, hg⟩⟩
    exact Quotient.inductionOn₂ f g (fun _ _ _ _ ↦ rfl) hf hg

theorem homotopyRTopEtToLTopEtOp_comp_inclusion :
    homotopyRTopEtToLTopEtOp.{u} ⋙ homotopyLTopEtInclusion.{u}.op =
      homotopyRTopEtInclusion.{u} ⋙ homotopyRTopToLTopOp.{u} :=
  rfl

theorem homotopyLTopEtOpToRTopEt_comp_inclusion :
    homotopyLTopEtOpToRTopEt.{u} ⋙ homotopyRTopEtInclusion.{u} =
      homotopyLTopEtInclusion.{u}.op ⋙ homotopyLTopOpToRTop.{u} :=
  rfl

/-- **HTT Remark 6.3.5.3.** Canonical equivalence `hRTop^ét ≃ (hLTop^ét)ᵒᵖ`. -/
@[expose] def homotopyRTopEtEquivLTopEtOp : HomotopyRTopEt.{u} ≌ (HomotopyLTopEt.{u})ᵒᵖ where
  functor := homotopyRTopEtToLTopEtOp
  inverse := homotopyLTopEtOpToRTopEt
  unitIso := NatIso.ofComponents
    (fun (X : HomotopyRTopEt.{u}) ↦ eqToIso (by rcases X with ⟨⟨t⟩⟩; rfl))
    fun {X Y} f ↦ by
      rcases X with ⟨⟨tX⟩⟩
      rcases Y with ⟨⟨tY⟩⟩
      rcases f with ⟨f, hf⟩
      refine Quotient.inductionOn f (fun _ _ ↦ ?_) hf
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents
    (fun (X : (HomotopyLTopEt.{u})ᵒᵖ) ↦ eqToIso (by rcases X with ⟨⟨⟨t⟩⟩⟩; rfl))
    fun {X Y} f ↦ by
      rcases X with ⟨⟨⟨tX⟩⟩⟩
      rcases Y with ⟨⟨⟨tY⟩⟩⟩
      rcases f with ⟨⟨f, hf⟩⟩
      refine Quotient.inductionOn f (fun _ _ ↦ ?_) hf
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp := fun ⟨⟨t⟩⟩ ↦ by
    change homotopyRTopEtToLTopEtOp.map (𝟙 (WideSubcategory.mk (HomotopyRTop.mk t))) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

end UniverseUPlusOne

end Remark6353

/-! ### Part 2: The slice Cartesian fibration `Fun(Δ¹, X) ⟶ X` (HTT Remark 6.3.5.10) -/

section Remark63510

variable {X : SSet.{u + 1}}

/-- Target evaluation projection `p : Fun(Δ¹, X) ⟶ X` of [HTT Remark
6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637). -/
abbrev targetEval (X : SSet.{u + 1}) :
    (ihom (Δ[1] : SSet.{u + 1})).obj X ⟶ X :=
  arrowEndpoint X 1

/-- **HTT Remark 6.3.5.10 (Cartesian fibration).** For every ∞-topos `X`, the target evaluation
projection `p : Fun(Δ¹, X) ⟶ X` is a Cartesian fibration. -/
theorem isCartesianFibration_targetEval (hX : IsInfinityTopos.{u, u + 1} X) :
    IsCartesianFibration (targetEval X) :=
  hX.connectivityAmbient.isCartesianFibration

/-- The target evaluation projection `Fun(Δ¹, X) ⟶ X` is also a coCartesian fibration. -/
theorem isCocartesianFibration_targetEval (hX : IsInfinityTopos.{u, u + 1} X) :
    IsCocartesianFibration (targetEval X) := by
  have := hX.quasicategory_ambient
  exact isCocartesianFibration_arrowEndpoint_one X

/-- An edge of `Fun(Δ¹, X)` is `targetEval`-Cartesian if and only if the corresponding square in
`X` is a pullback square. -/
theorem isCartesianEdge_targetEval_iff_isPullbackSquare (hX : IsInfinityTopos.{u, u + 1} X)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    IsCartesianEdge (targetEval X) e ↔ IsPullbackSquare (uncurry e) := by
  have := hX.quasicategory_ambient
  exact isCartesianEdge_arrowTarget_iff_isPullbackSquare e

/-- Every strict fiber `Fun(Δ¹, X) ×_X {U}` of `targetEval X` is canonically categorically
equivalent to the slice ∞-topos `X_{/U}`. -/
theorem categoricalEquivalences_targetEvalFiber_comparison (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) :
    categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have := hX.quasicategory_ambient
  exact categoricalEquivalences_overcategoryToFixedTargetArrowFiber _

/-- Every strict fiber `Fun(Δ¹, X) ×_X {U}` of `targetEval X` is an ∞-topos. -/
theorem isInfinityTopos_targetEvalFiber (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    IsInfinityTopos.{u, u + 1}
      (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have := hX.quasicategory_ambient
  have : InnerFibration (pullback.snd (arrowEndpoint X 1)
      (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hX)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  exact (isInfinityTopos_simplicialOvercategory hX U).of_categoricalEquivalences
    (categoricalEquivalences_targetEvalFiber_comparison hX U)

/-! #### Pullback transitions along every morphism `α : U ⟶ V` are étale geometric morphisms -/

private theorem slicePullbackPostcomposeLeftAdjoint [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g)
    (s : simplicialOvercategory (edgeEndpointPoint α 0) ⟶ simplicialOvercategory α)
    (h₁ : AreHomotopic (overEdgeToSource α ≫ s) (𝟙 _))
    (h₂ : AreHomotopic (s ≫ overEdgeToSource α) (𝟙 _)) :
    IsQuasicategoryLeftAdjoint (s ≫ overEdgeToTarget α) g := by
  have hC := isCartesianFibration_targetEval hX
  let M := slicePullbackCorrespondence α
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hC
  have hc : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_arrowEndpoint_one X)
  let a := overEdgeToSource α
  let f₀ := overEdgeToTarget α
  have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource α
  have hb : categoricalEquivalences (𝟙 (simplicialOvercategory (edgeEndpointPoint α 1))) :=
    categoricalEquivalences.id_mem _
  have := quasicategory_simplicialOvercategory α
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  let N := M.rechart a (𝟙 _) ha hb
  have hf₀ : N.IsAssociatedLeft f₀ :=
    isAssociatedLeft_rechart_of_overEdge α (𝟙 _) a (𝟙 _) ha hb f₀ (Category.id_comp _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨r, hr⟩ := N.exists_isAssociatedRight hp
  have hfr : IsQuasicategoryLeftAdjoint f₀ r :=
    ⟨{ toIntervalCorrespondence := N
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hp
       cocartesian := hc }, hf₀, hr⟩
  have hrg : AreHomotopic (r ≫ a) g := by
    have h := M.areHomotopic_rechart_right hp ha hb hg hr
    rwa [Category.id_comp] at h
  exact (isQuasicategoryLeftAdjoint_comp s f₀ a r
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) hfr).of_areHomotopic_right hrg

/-- Postcomposition along the original edge is left adjoint to slice pullback.
Any section of source restriction can supply the triangles for postcomposition. -/
theorem isQuasicategoryLeftAdjoint_slicePullbackPostcompose [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g)
    (s : simplicialOvercategory (edgeEndpointPoint α 0) ⟶ simplicialOvercategory α)
    (hs : s ≫ overEdgeToSource α = 𝟙 _) :
    IsQuasicategoryLeftAdjoint (s ≫ overEdgeToTarget α) g := by
  let a := overEdgeToSource α
  change s ≫ a = 𝟙 _ at hs
  have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource α
  have := quasicategory_simplicialOvercategory α
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  obtain ⟨s₀, _, h₁, _⟩ := exists_homotopyInverse' ha
  have hss : AreHomotopic s s₀ := by
    simpa only [← Category.assoc, hs, Category.id_comp, Category.comp_id] using
      (h₁.comp_left s).symm
  exact slicePullbackPostcomposeLeftAdjoint hX α hg s ((hss.comp_left a).trans h₁) (hs ▸ .refl _)

/-- For any morphism `α : Δ[1] ⟶ X` in an ∞-topos `X`, every Cartesian pullback functor
`α^* : X_{/V} ⟶ X_{/U}` has a left adjoint `α_! : X_{/U} ⟶ X_{/V}` which is a slicewise
equivalence and commutes with the slice projections to `X` up to homotopy. -/
theorem exists_leftAdjoint_slicewiseEquivalence_slicePullback [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    ∃ f : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
        simplicialOvercategory (edgeEndpointPoint α 1),
      IsQuasicategoryLeftAdjoint f g ∧ IsSlicewiseEquivalence f ∧
        AreHomotopic (f ≫ simplicialOvercategoryProjection (edgeEndpointPoint α 1))
          (simplicialOvercategoryProjection (edgeEndpointPoint α 0)) := by
  let a := overEdgeToSource α
  let f₀ := overEdgeToTarget α
  let p₀ := simplicialOvercategoryProjection (edgeEndpointPoint α 0)
  let p₁ := simplicialOvercategoryProjection (edgeEndpointPoint α 1)
  have hap : a ≫ p₀ = f₀ ≫ p₁ :=
    (simplicialOvercategoryRestrict_projection _ _).trans
      (simplicialOvercategoryRestrict_projection _ _).symm
  have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource α
  have := quasicategory_simplicialOvercategory α
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' ha
  have hadj : IsQuasicategoryLeftAdjoint (s ≫ f₀) g :=
    slicePullbackPostcomposeLeftAdjoint hX α hg s h₁ h₂
  have hf₀_sw : IsSlicewiseEquivalence f₀ :=
    (isSlicewiseEquivalence_simplicialOvercategoryProjection _).comp_iff.1
      (hap ▸ (IsSlicewiseEquivalence.of_categoricalEquivalences ha).comp
        (isSlicewiseEquivalence_simplicialOvercategoryProjection _))
  refine ⟨s ≫ f₀, hadj, (IsSlicewiseEquivalence.of_categoricalEquivalences hs).comp hf₀_sw, ?_⟩
  rw [Category.assoc, ← hap, ← Category.assoc]
  simpa only [Category.id_comp] using h₂.comp_right p₀

/-- For every morphism `α : U ⟶ V` in an ∞-topos `X`, every Cartesian pullback functor
`α^* : X_{/V} ⟶ X_{/U}` is an étale inverse image. -/
theorem isEtaleInverseImage_slicePullback [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    IsEtaleInverseImage g := by
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  obtain ⟨f, hadj, hsw, -⟩ := exists_leftAdjoint_slicewiseEquivalence_slicePullback hX α hg
  exact hsw.isEtaleInverseImage hadj (isFinal_overcategoryVertex_id (edgeVertex α 0))

/-- For every morphism `α : U ⟶ V` in an ∞-topos `X`, every Cartesian pullback functor
`α^* : X_{/V} ⟶ X_{/U}` preserves small colimits and is left exact (i.e., is an inverse image
functor). -/
theorem isInverseImageFunctor_slicePullback [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    IsInverseImageFunctor g := by
  obtain ⟨f, hadj, -, -⟩ := exists_leftAdjoint_slicewiseEquivalence_slicePullback hX α hg
  have hV : IsInfinityTopos.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint α 1)) :=
    isInfinityTopos_simplicialOvercategory hX (edgeVertex α 1)
  refine ⟨fun {K} _ q hq ↦ ?_, hadj.isLeftExact_right hV.admitsFiniteColimits_op⟩
  exact (hasUniversalColimitsOfShape_iff_slicePullback.1
    (hX.hasSmallUniversalColimits K)).2 α g hg q hq

/-- **[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637).** For every
morphism `α : U ⟶ V` in an ∞-topos `X`, every Cartesian pullback functor `α^* : X_{/V} ⟶ X_{/U}`
is an étale left-adjoint geometric morphism of ∞-topoi. -/
theorem isEtaleLeftGeometricMorphism_slicePullback [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} g :=
  (isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage
    (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 1))
    (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 0)) g).2
      ⟨isInverseImageFunctor_slicePullback hX α hg, isEtaleInverseImage_slicePullback hX α hg⟩

/-- **HTT Remark 6.3.5.10.** Every Cartesian pullback functor `α^* : X_{/V} ⟶ X_{/U}` along a
morphism `α : U ⟶ V` in `X` is the inverse image of an étale geometric morphism
`X_{/U} ⟶ X_{/V}`. -/
theorem exists_etaleGeometricMorphism_slicePullback [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    ∃ φ : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint α 0))
        (simplicialOvercategory (edgeEndpointPoint α 1)),
      φ.inverseImage = g ∧ φ.IsEtale :=
  isEtaleLeftGeometricMorphism_slicePullback hX α hg

/-- **HTT Remark 6.3.5.10** in the left-adjoint orientation `LeftGeometricMorphism`. -/
theorem exists_etaleLeftGeometricMorphism_slicePullback [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    ∃ φ : LeftGeometricMorphism.{u, u + 1}
        (simplicialOvercategory (edgeEndpointPoint α 1))
        (simplicialOvercategory (edgeEndpointPoint α 0)),
      (slicePullbackCorrespondence α).IsAssociatedRight φ.inverseImage ∧ φ.IsEtale := by
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hX) α
  obtain ⟨φ, hφ, hEt⟩ := exists_etaleGeometricMorphism_slicePullback hX α hg
  exact ⟨LeftGeometricMorphism.ofGeometricMorphism φ, by
    change (slicePullbackCorrespondence α).IsAssociatedRight φ.inverseImage
    rwa [hφ], hEt⟩

/-- Compatibility over `X`: for any morphism `α : U ⟶ V` in `X`, any Cartesian pullback functor
`α^* : X_{/V} ⟶ X_{/U}`, and any slice geometric morphisms `π_U : X_{/U} ⟶ X` and
`π_V : X_{/V} ⟶ X` (from HTT Proposition 6.3.5.1), we have `π_V^* ≫ α^* ≃ π_U^*`. -/
theorem areHomotopic_slicePullback_comp_sliceInverseImage [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g)
    (π₀ : GeometricMorphism.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint α 0)) X)
    (hπ₀ : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (edgeEndpointPoint α 0)) π₀.inverseImage)
    (π₁ : GeometricMorphism.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint α 1)) X)
    (hπ₁ : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (edgeEndpointPoint α 1)) π₁.inverseImage) :
    AreHomotopic (π₁.inverseImage ≫ g) π₀.inverseImage := by
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  obtain ⟨f, hfg, -, hfp⟩ := exists_leftAdjoint_slicewiseEquivalence_slicePullback hX α hg
  have hcomp : IsQuasicategoryLeftAdjoint
      (f ≫ simplicialOvercategoryProjection (edgeEndpointPoint α 1)) (π₁.inverseImage ≫ g) :=
    isQuasicategoryLeftAdjoint_comp f _ g π₁.inverseImage hfg hπ₁
  exact (hcomp.of_areHomotopic_left hfp).areHomotopic_rightAdjoint hπ₀

/-- **HTT Remark 6.3.5.10 (strict arrow fibers).** For every morphism `α : U ⟶ V` in an ∞-topos
`X`, every Cartesian pullback functor `g' : X^{/V} ⟶ X^{/U}` between strict fibers of `targetEval X`
is the inverse image of an étale geometric morphism of ∞-topoi. -/
theorem exists_etaleGeometricMorphism_arrowPullback (hX : IsInfinityTopos.{u, u + 1} X)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g' : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint α 0)}
    (hg' : (arrowPullbackCorrespondence α).IsAssociatedRight g') :
    ∃ φ : GeometricMorphism.{u, u + 1}
        (fixedTargetArrowFiber (edgeEndpointPoint α 0))
        (fixedTargetArrowFiber (edgeEndpointPoint α 1)),
      φ.inverseImage = g' ∧ φ.IsEtale := by
  have := hX.quasicategory_ambient
  have hC := isCartesianFibration_targetEval hX
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hC α
  have hHom := areHomotopic_slicePullback_arrowPullback hC α g hg g' hg'
  let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint α 0)
  let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint α 1)
  have hu₀ : categoricalEquivalences u₀ := categoricalEquivalences_targetEvalFiber_comparison hX _
  have hu₁ : categoricalEquivalences u₁ := categoricalEquivalences_targetEvalFiber_comparison hX _
  have hF₀ := isInfinityTopos_targetEvalFiber hX (edgeVertex α 0)
  have hF₁ := isInfinityTopos_targetEvalFiber hX (edgeVertex α 1)
  have := hF₀.quasicategory_ambient
  have := hF₁.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  obtain ⟨v₁, hv₁, -, h₂⟩ := exists_homotopyInverse' hu₁
  have hv₁Et : IsEtaleLeftGeometricMorphism.{u, u + 1} v₁ :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hF₁
      (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 1)) hv₁
  have hgEt : IsEtaleLeftGeometricMorphism.{u, u + 1} g :=
    isEtaleLeftGeometricMorphism_slicePullback hX α hg
  have hu₀Et : IsEtaleLeftGeometricMorphism.{u, u + 1} u₀ :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences
      (isInfinityTopos_simplicialOvercategory hX (edgeVertex α 0)) hF₀ hu₀
  have hcompEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (v₁ ≫ g ≫ u₀) :=
    isEtaleLeftGeometricMorphism_comp hv₁Et (isEtaleLeftGeometricMorphism_comp hgEt hu₀Et)
  have hEq : AreHomotopic (v₁ ≫ g ≫ u₀) g' := by
    have hA : AreHomotopic (v₁ ≫ g ≫ u₀) (v₁ ≫ u₁ ≫ g') := hHom.comp_left v₁
    have hB : AreHomotopic ((v₁ ≫ u₁) ≫ g') g' := by
      simpa only [Category.id_comp] using h₂.comp_right g'
    exact hA.trans (by simpa only [Category.assoc] using hB)
  exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic hEq).1 hcompEt

/-! #### Functoriality of slice pullbacks and homotopy-category functor `hXᵒᵖ ⥤ hLTop^ét` -/

/-- Pullback along a constant (identity) edge `SSet.const U : Δ[1] ⟶ X` is homotopic to the
identity functor on `X_{/U}`. -/
theorem areHomotopic_slicePullback_const [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌)
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.const U : (Δ[1] : SSet.{u + 1}) ⟶ X) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.const U : (Δ[1] : SSet.{u + 1}) ⟶ X) 0)}
    (hg : (slicePullbackCorrespondence (SSet.const U : (Δ[1] : SSet.{u + 1}) ⟶ X)).IsAssociatedRight g) :
    AreHomotopic g (eqToHom (congrArg simplicialOvercategory
      (by simp [edgeEndpointPoint]))) := by
  let e : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.const U
  let M := slicePullbackCorrespondence e
  have hC := isCartesianFibration_targetEval hX
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hC
  have hEnd (k : Fin 2) : edgeEndpointPoint e k = SSet.const U := by
    simp [e, edgeEndpointPoint]
  have heq : edgeEndpointPoint e 1 = edgeEndpointPoint e 0 :=
    (hEnd 1).trans (hEnd 0).symm
  let i : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0) :=
    eqToHom (congrArg simplicialOvercategory heq)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint e 0)
  have hi : M.IsAssociatedRight i := by
    let p := arrowEndpoint X 1
    let A := simplicialOvercategory (edgeEndpointPoint e 1)
    let j : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1) ≫ pullback.fst p _
    have hjp : j ≫ p = SSet.const U := by
      dsimp only [j]
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change _ ≫ SSet.const (edgeVertex e 1) = SSet.const U
      rw [SSet.comp_const]
      simp [e, edgeVertex]
    let H : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback p e :=
      pullback.lift (CartesianMonoidalCategory.fst A (Δ[1] : SSet.{u + 1}) ≫ j)
        (CartesianMonoidalCategory.snd A (Δ[1] : SSet.{u + 1})) (by
          rw [Category.assoc, hjp, SSet.comp_const, SSet.comp_const])
    have hface (k : Fin 2) (hk : edgeEndpointPoint e 1 = edgeEndpointPoint e k) :
        IntervalCorrespondence.intervalFace A k ≫ H =
          eqToHom (congrArg simplicialOvercategory hk) ≫
            overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e k) ≫
              (SimplicialCorrespondence.edgeEndpointFiberIso p e k).inv ≫
                pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm k)) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp]
        have hIso : (SimplicialCorrespondence.edgeEndpointFiberIso p e k).inv ≫
            pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
              pullback.fst p e = pullback.fst p (edgeEndpointPoint e k) := by
          have h := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso p e k).inv ≫ ·)
            (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e k)
          simpa only [Iso.inv_hom_id_assoc] using h.symm
        simp only [Category.assoc]
        rw [hIso]
        have htr : ∀ {v w : (Δ[0] : SSet.{u + 1}) ⟶ X} (h : v = w),
            overcategoryToFixedTargetArrowFiber v ≫ pullback.fst p v =
              eqToHom (congrArg simplicialOvercategory h) ≫
                overcategoryToFixedTargetArrowFiber w ≫ pullback.fst p w := by
          intro v w h; subst h; simp
        exact htr hk
      · rw [Category.assoc, pullback.lift_snd, CartesianMonoidalCategory.lift_snd]
        simp only [Category.assoc, pullback.condition, SSet.comp_const]
    refine ⟨⟨H, pullback.lift_snd _ _ _, ?_, ?_⟩, fun x ↦ ?_⟩
    · change IntervalCorrespondence.intervalFace A 0 ≫ H = i ≫ M.source ≫ pullback.fst _ _
      simpa only [i, M, slicePullbackCorrespondence, Category.assoc] using hface 0 heq
    · change IntervalCorrespondence.intervalFace A 1 ≫ H = M.target ≫ pullback.fst _ _
      simpa only [M, slicePullbackCorrespondence, eqToHom_refl, Category.id_comp, Category.assoc]
        using hface 1 rfl
    · apply HigherToposTheory.isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
      change IsCartesianEdge p ((IntervalCorrespondence.intervalEdge x ≫ H) ≫ pullback.fst p e)
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IntervalCorrespondence.intervalEdge,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      exact hC.isCartesianEdge_const (j.app (op ⦋0⦌) x)
  exact M.areHomotopic_of_isAssociatedRight hp hg hi

/-- Pullback along a 2-simplex `σ : Δ[2] ⟶ X` composes contravariantly up to homotopy. -/
theorem areHomotopic_slicePullback_comp [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ X)
    {g₂ : simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (2 : Fin 3) ≫ σ) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (2 : Fin 3) ≫ σ) 0)}
    {g₀ : simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (0 : Fin 3) ≫ σ) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (0 : Fin 3) ≫ σ) 0)}
    {g₁ : simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ) 0)}
    (h₂ : (slicePullbackCorrespondence (stdSimplex.δ (2 : Fin 3) ≫ σ)).IsAssociatedRight g₂)
    (h₀ : (slicePullbackCorrespondence (stdSimplex.δ (0 : Fin 3) ≫ σ)).IsAssociatedRight g₀)
    (h₁ : (slicePullbackCorrespondence (stdSimplex.δ (1 : Fin 3) ≫ σ)).IsAssociatedRight g₁)
    (ht : edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ) 1 =
      edgeEndpointPoint (stdSimplex.δ (0 : Fin 3) ≫ σ) 1)
    (hm : edgeEndpointPoint (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 =
      edgeEndpointPoint (stdSimplex.δ (2 : Fin 3) ≫ σ) 1)
    (hs : edgeEndpointPoint (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 =
      edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ) 0) :
    AreHomotopic g₁ (eqToHom (congrArg simplicialOvercategory ht) ≫ g₀ ≫
      eqToHom (congrArg simplicialOvercategory hm) ≫ g₂ ≫
        eqToHom (congrArg simplicialOvercategory hs)) :=
  sliceReindexing_comp_triangle σ (isCartesianFibration_targetEval hX)
    g₂ g₀ g₁ h₂ h₀ h₁ ht hm hs

/-- A chosen étale left-adjoint geometric morphism `X_{/V} ⟶ X_{/U}` presenting pullback along an
edge `e : Edge U V` in an ∞-topos `X`. -/
def slicePullbackMorphism (hX : IsInfinityTopos.{u, u + 1} X) {U V : X _⦋0⦌}
    (e : Edge U V) :
    LeftGeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have h₀ : edgeEndpointPoint α 0 = SSet.const U := by
    change SSet.const (edgeVertex α 0) = SSet.const U
    congr 1
    rw [← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
  have h₁ : edgeEndpointPoint α 1 = SSet.const V := by
    change SSet.const (edgeVertex α 1) = SSet.const V
    congr 1
    rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]
  let h := exists_etaleLeftGeometricMorphism_slicePullback hX α
  let φ := h.choose
  have := (isInfinityTopos_simplicialOvercategory hX V).quasicategory_ambient
  have := (isInfinityTopos_simplicialOvercategory hX U).quasicategory_ambient
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  exact
    { sourceTopos := isInfinityTopos_simplicialOvercategory hX V
      targetTopos := isInfinityTopos_simplicialOvercategory hX U
      inverseImage := eqToHom (congrArg simplicialOvercategory h₁.symm) ≫
        φ.inverseImage ≫ eqToHom (congrArg simplicialOvercategory h₀)
      pushforward := eqToHom (congrArg simplicialOvercategory h₀.symm) ≫
        φ.pushforward ≫ eqToHom (congrArg simplicialOvercategory h₁)
      adjunction := by
        have hA₁ : IsQuasicategoryLeftAdjoint
            (eqToHom (congrArg simplicialOvercategory h₁.symm))
            (eqToHom (congrArg simplicialOvercategory h₁)) :=
          isQuasicategoryLeftAdjoint_of_areHomotopic_id
            (by rw [eqToHom_trans, eqToHom_refl]; exact .refl _)
            (by rw [eqToHom_trans, eqToHom_refl]; exact .refl _)
        have hA₀ : IsQuasicategoryLeftAdjoint
            (eqToHom (congrArg simplicialOvercategory h₀))
            (eqToHom (congrArg simplicialOvercategory h₀.symm)) :=
          isQuasicategoryLeftAdjoint_of_areHomotopic_id
            (by rw [eqToHom_trans, eqToHom_refl]; exact .refl _)
            (by rw [eqToHom_trans, eqToHom_refl]; exact .refl _)
        simpa only [Category.assoc] using
          isQuasicategoryLeftAdjoint_comp _ _ _ _ hA₁
            (isQuasicategoryLeftAdjoint_comp _ _ _ _ φ.adjunction hA₀)
      leftExact :=
        (isLeftExact_of_isIso _).comp (φ.leftExact.comp (isLeftExact_of_isIso _)) }

private theorem slicePullbackMorphism_isAssociatedRight [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {U V : X _⦋0⦌} (e : Edge U V) :
    let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm e.edge
    ∃ (h₀ : edgeEndpointPoint α 0 = SSet.const U) (h₁ : edgeEndpointPoint α 1 = SSet.const V),
      (slicePullbackCorrespondence α).IsAssociatedRight
        (eqToHom (congrArg simplicialOvercategory h₁) ≫
          (slicePullbackMorphism hX e).inverseImage ≫
            eqToHom (congrArg simplicialOvercategory h₀.symm)) := by
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have h₀ : edgeEndpointPoint α 0 = SSet.const U := by
    change SSet.const (edgeVertex α 0) = SSet.const U
    congr 1; rw [← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
  have h₁ : edgeEndpointPoint α 1 = SSet.const V := by
    change SSet.const (edgeVertex α 1) = SSet.const V
    congr 1; rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]
  refine ⟨h₀, h₁, ?_⟩
  have hspec := (exists_etaleLeftGeometricMorphism_slicePullback hX α).choose_spec.1
  have heq : eqToHom (congrArg simplicialOvercategory h₁) ≫
      (slicePullbackMorphism hX e).inverseImage ≫ eqToHom (congrArg simplicialOvercategory h₀.symm) =
      (exists_etaleLeftGeometricMorphism_slicePullback hX α).choose.inverseImage := by
    change eqToHom (congrArg simplicialOvercategory h₁) ≫
      (eqToHom (congrArg simplicialOvercategory h₁.symm) ≫
        (exists_etaleLeftGeometricMorphism_slicePullback hX α).choose.inverseImage ≫
          eqToHom (congrArg simplicialOvercategory h₀)) ≫
      eqToHom (congrArg simplicialOvercategory h₀.symm) = _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rwa [heq]

theorem slicePullbackMorphism_isEtale (hX : IsInfinityTopos.{u, u + 1} X)
    {U V : X _⦋0⦌} (e : Edge U V) : (slicePullbackMorphism hX e).IsEtale := by
  let : X.Quasicategory := hX.quasicategory_ambient
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have h₀ : edgeEndpointPoint α 0 = SSet.const U := by
    change SSet.const (edgeVertex α 0) = SSet.const U
    congr 1; rw [← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
  have h₁ : edgeEndpointPoint α 1 = SSet.const V := by
    change SSet.const (edgeVertex α 1) = SSet.const V
    congr 1; rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]
  let φ := (exists_etaleLeftGeometricMorphism_slicePullback hX α).choose
  have hspec : IsEtaleInverseImage φ.inverseImage :=
    (exists_etaleLeftGeometricMorphism_slicePullback hX α).choose_spec.2
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  have := quasicategory_simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have := quasicategory_simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hIso₁ : IsEtaleInverseImage (eqToHom (congrArg simplicialOvercategory h₁.symm)) :=
    isEtaleInverseImage_of_categoricalEquivalences_aux (categoricalEquivalences.of_isIso _)
      (isFinal_overcategoryVertex_id (edgeVertex α 1))
  have hIso₀ : IsEtaleInverseImage (eqToHom (congrArg simplicialOvercategory h₀)) :=
    isEtaleInverseImage_of_categoricalEquivalences_aux (categoricalEquivalences.of_isIso _)
      (isFinal_overcategoryVertex_id U)
  have hInvEq : (slicePullbackMorphism hX e).inverseImage =
      eqToHom (congrArg simplicialOvercategory h₁.symm) ≫
        (φ.inverseImage ≫ eqToHom (congrArg simplicialOvercategory h₀)) := by
    change eqToHom _ ≫ φ.inverseImage ≫ eqToHom _ = _
    rfl
  change IsEtaleInverseImage (slicePullbackMorphism hX e).inverseImage
  rw [hInvEq]
  exact hIso₁.comp (hspec.comp hIso₀ (isFinal_overcategoryVertex_id U))
    (isFinal_overcategoryVertex_id U)

private theorem isAssociatedRight_transport [X.Quasicategory]
    {a b : (Δ[1] : SSet.{u + 1}) ⟶ X} (hab : a = b)
    {g : simplicialOvercategory (edgeEndpointPoint b 1) ⟶
      simplicialOvercategory (edgeEndpointPoint b 0)}
    (hg : (slicePullbackCorrespondence b).IsAssociatedRight g) :
    (slicePullbackCorrespondence a).IsAssociatedRight
      (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hab) ≫ g ≫
        eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hab.symm)) := by
  subst hab
  simpa using hg

private theorem areHomotopic_slicePullbackMorphism_comp [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {U V W : X _⦋0⦌} {e₁ : Edge U V} {e₂ : Edge V W} {e₃ : Edge U W}
    (t : Edge.CompStruct e₁ e₂ e₃) :
    AreHomotopic (slicePullbackMorphism hX e₃).inverseImage
      ((slicePullbackMorphism hX e₂).inverseImage ≫ (slicePullbackMorphism hX e₁).inverseImage) := by
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm t.simplex
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.d₂
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₂.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.d₀
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₃.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.d₁
  obtain ⟨h₀₁, h₁₁, hg₁⟩ := slicePullbackMorphism_isAssociatedRight hX e₁
  obtain ⟨h₀₂, h₁₂, hg₂⟩ := slicePullbackMorphism_isAssociatedRight hX e₂
  obtain ⟨h₀₃, h₁₃, hg₃⟩ := slicePullbackMorphism_isAssociatedRight hX e₃
  have h' := areHomotopic_slicePullback_comp hX σ
    (isAssociatedRight_transport hδ₂ hg₁)
    (isAssociatedRight_transport hδ₀ hg₂)
    (isAssociatedRight_transport hδ₁ hg₃)
    (by rw [hδ₁, hδ₀, h₁₃, h₁₂]) (by rw [hδ₀, hδ₂, h₀₂, h₁₁]) (by rw [hδ₂, hδ₁, h₀₁, h₀₃])
  have hL := (h'.comp_left (eqToHom (congrArg
      (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₁.symm))).comp_right
    (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₁))
  have hFinal := (hL.comp_left (eqToHom (congrArg simplicialOvercategory h₁₃.symm))).comp_right
    (eqToHom (congrArg simplicialOvercategory h₀₃))
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hFinal

private theorem areHomotopic_slicePullbackMorphism_id [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    AreHomotopic (slicePullbackMorphism hX (Edge.id U)).inverseImage (𝟙 _) := by
  obtain ⟨h₀, h₁, hg⟩ := slicePullbackMorphism_isAssociatedRight hX (Edge.id U)
  have he : SSet.yonedaEquiv.symm (Edge.id U).edge = (SSet.const U : (Δ[1] : SSet.{u + 1}) ⟶ X) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) U,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hc' := areHomotopic_slicePullback_const hX U (isAssociatedRight_transport he.symm hg)
  have h1 := (hc'.comp_left (eqToHom (congrArg
      (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) he))).comp_right
    (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) he.symm))
  have h2 := (h1.comp_left (eqToHom (congrArg simplicialOvercategory h₁.symm))).comp_right
    (eqToHom (congrArg simplicialOvercategory h₀))
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h2

/-- Homotopic edges `e, e' : Edge U V` induce homotopic slice pullback functors `X_{/V} ⟶ X_{/U}`. -/
theorem areHomotopic_slicePullback_of_homMk_eq [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {U V : X _⦋0⦌} {e e' : Edge U V} (h : homMk e = homMk e')
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 0)}
    {g' : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm e'.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm e'.edge) 0)}
    (hg : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm e.edge)).IsAssociatedRight g)
    (hg' : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm e'.edge)).IsAssociatedRight g')
    (h₀ : edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 0 =
      edgeEndpointPoint (SSet.yonedaEquiv.symm e'.edge) 0)
    (h₁ : edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 1 =
      edgeEndpointPoint (SSet.yonedaEquiv.symm e'.edge) 1) :
    AreHomotopic g (eqToHom (congrArg simplicialOvercategory h₁) ≫ g' ≫
      eqToHom (congrArg simplicialOvercategory h₀.symm)) := by
  have hc := areHomotopic_slicePullbackMorphism_comp hX
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (show homMk e ≫ homMk (Edge.id V) = homMk e' by
        rw [HomotopyCategory.homMk_id, Category.comp_id, h])).some
  have hid := areHomotopic_slicePullbackMorphism_id hX V
  have hCh : AreHomotopic (slicePullbackMorphism hX e').inverseImage
      (slicePullbackMorphism hX e).inverseImage :=
    hc.trans (by simpa only [Category.id_comp] using hid.comp_right _)
  obtain ⟨ha₀, ha₁, hga⟩ := slicePullbackMorphism_isAssociatedRight hX e
  obtain ⟨hb₀, hb₁, hgb⟩ := slicePullbackMorphism_isAssociatedRight hX e'
  have hga' : AreHomotopic g (eqToHom (congrArg simplicialOvercategory ha₁) ≫
      (slicePullbackMorphism hX e).inverseImage ≫ eqToHom (congrArg simplicialOvercategory ha₀.symm)) :=
    (slicePullbackCorrespondence _).areHomotopic_of_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_targetEval hX)) hg hga
  have hgb' : AreHomotopic (eqToHom (congrArg simplicialOvercategory hb₁) ≫
      (slicePullbackMorphism hX e').inverseImage ≫ eqToHom (congrArg simplicialOvercategory hb₀.symm))
      g' :=
    (slicePullbackCorrespondence _).areHomotopic_of_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_targetEval hX)) hgb hg'
  have hMid : AreHomotopic
      (eqToHom (congrArg simplicialOvercategory ha₁) ≫ (slicePullbackMorphism hX e).inverseImage ≫
        eqToHom (congrArg simplicialOvercategory ha₀.symm))
      (eqToHom (congrArg simplicialOvercategory h₁) ≫
        (eqToHom (congrArg simplicialOvercategory hb₁) ≫ (slicePullbackMorphism hX e').inverseImage ≫
          eqToHom (congrArg simplicialOvercategory hb₀.symm)) ≫
        eqToHom (congrArg simplicialOvercategory h₀.symm)) := by
    have h1 := (hCh.symm.comp_left (eqToHom (congrArg simplicialOvercategory ha₁))).comp_right
      (eqToHom (congrArg simplicialOvercategory ha₀.symm))
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h1
  exact hga'.trans (hMid.trans ((hgb'.comp_left _).comp_right _))

/-- **HTT Remark 6.3.5.10 (homotopy-category functor).** The contravariant slice functor
`hXᵒᵖ ⥤ hLTop^ét` sending `U` to `X_{/U}` and `α : U ⟶ V` to the homotopy class of the étale
pullback geometric morphism `α^* : X_{/V} ⟶ X_{/U}`. -/
@[expose] def sliceHomotopyFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    X.HomotopyCategoryᵒᵖ ⥤ HomotopyLTopEt.{u} :=
  let : X.Quasicategory := hX.quasicategory_ambient
  { obj := fun U ↦ ⟨⟨⟨simplicialOvercategory
      (SSet.const (HomotopyCategory.objEquiv U.unop) : (Δ[0] : SSet.{u + 1}) ⟶ X),
      isInfinityTopos_simplicialOvercategory hX (HomotopyCategory.objEquiv U.unop)⟩⟩⟩
    map := fun {V U} φ ↦
      let e := (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ.unop).choose
      ⟨Quotient.mk _ (slicePullbackMorphism hX e), slicePullbackMorphism_isEtale hX e⟩
    map_id := fun U ↦ by
      apply WideSubcategory.hom_ext
      refine Quotient.sound ?_
      let u : X _⦋0⦌ := HomotopyCategory.objEquiv U.unop
      let e : Edge u u :=
        (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (𝟙 U.unop)).choose
      have he : homMk e = 𝟙 (HomotopyCategory.mk u) :=
        (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (𝟙 U.unop)).choose_spec
      have hcomp : homMk e ≫ homMk (Edge.id u) = homMk (Edge.id u) := by
        rw [he, Category.id_comp]
      have hc := areHomotopic_slicePullbackMorphism_comp hX
        (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
          hcomp).some
      have hid := areHomotopic_slicePullbackMorphism_id hX u
      have h1 : AreHomotopic
          ((slicePullbackMorphism hX (Edge.id u)).inverseImage ≫
            (slicePullbackMorphism hX e).inverseImage)
          (slicePullbackMorphism hX e).inverseImage := by
        simpa only [Category.id_comp] using hid.comp_right (slicePullbackMorphism hX e).inverseImage
      exact h1.symm.trans (hc.symm.trans hid)
    map_comp := fun {W V U} ψ φ ↦ by
      apply WideSubcategory.hom_ext
      refine Quotient.sound ?_
      let e₁ := (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ.unop).choose
      let e₂ := (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ.unop).choose
      let e₃ := (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
        (φ.unop ≫ ψ.unop)).choose
      have h₁ : homMk e₁ = φ.unop :=
        (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ.unop).choose_spec
      have h₂ : homMk e₂ = ψ.unop :=
        (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom ψ.unop).choose_spec
      have h₃ : homMk e₃ = φ.unop ≫ ψ.unop :=
        (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
          (φ.unop ≫ ψ.unop)).choose_spec
      have hcomp : homMk e₁ ≫ homMk e₂ = homMk e₃ :=
        (congrArg₂ (· ≫ ·) h₁ h₂).trans h₃.symm
      exact areHomotopic_slicePullbackMorphism_comp hX
        (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
          hcomp).some }

/-- Covariant slice functor `hX ⥤ hRTop^ét` obtained by composing `sliceHomotopyFunctor` with the
canonical equivalence `(hLTop^ét)ᵒᵖ ≃ hRTop^ét`. -/
@[expose] def sliceHomotopyRightFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    X.HomotopyCategory ⥤ HomotopyRTopEt.{u} :=
  (sliceHomotopyFunctor hX).rightOp ⋙ homotopyLTopEtOpToRTopEt

/-! #### Behavior over a final object `1_X ∈ X` -/

/-- **HTT Remark 6.3.5.10 (final object).** Over any final object `t` of an ∞-topos `X`, the slice
projection `X_{/t} ⟶ X` is a trivial Kan fibration, yielding an étale geometric morphism
`φ : X_{/t} ⟶ X` whose pushforward is the projection and whose inverse image is a categorical
equivalence (so `X_{/t} ≃ X` as ∞-topoi). -/
theorem exists_etaleEquivalence_sliceOverFinal (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    ∃ φ : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) X,
      φ.pushforward = simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X) ∧
      trivialKanFibrations φ.pushforward ∧
      categoricalEquivalences φ.inverseImage ∧
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
        φ.inverseImage ∧
      φ.IsEtale := by
  have := hX.quasicategory_ambient
  have htriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  let φ := GeometricMorphism.ofTrivialKanFibrations hX htriv
  have hpush : φ.pushforward =
      simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    GeometricMorphism.ofTrivialKanFibrations_pushforward hX htriv
  have hpushCat : categoricalEquivalences φ.pushforward :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms, hpush])
  have hinvCat : categoricalEquivalences φ.inverseImage := by
    have := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
    obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' hpushCat
    have hHom : AreHomotopic φ.inverseImage s :=
      φ.adjunction.areHomotopic_of_commonRightAdjoint
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
    exact categoricalEquivalences_of_areHomotopic hHom.symm hs
  have hadj : IsQuasicategoryLeftAdjoint φ.pushforward φ.inverseImage := by
    have := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
    obtain ⟨s, _, h₁, h₂⟩ := exists_homotopyInverse' hpushCat
    have hHom : AreHomotopic φ.inverseImage s :=
      φ.adjunction.areHomotopic_of_commonRightAdjoint
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
    exact (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂).of_areHomotopic_right hHom.symm
  exact ⟨φ, hpush, hpush ▸ htriv, hinvCat, hpush ▸ hadj,
    GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward φ hpushCat⟩

/-- Over a final object `t` of `X`, the slice functor carries `t` to an object isomorphic to `X`
in `HomotopyLTopEt`. -/
theorem nonempty_sliceHomotopyFunctor_finalIso (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    Nonempty ((sliceHomotopyFunctor hX).obj (op (HomotopyCategory.mk t)) ≅ ⟨⟨⟨X, hX⟩⟩⟩) := by
  have := hX.quasicategory_ambient
  obtain ⟨φ, -, htriv, hinvCat, -, hEt⟩ := exists_etaleEquivalence_sliceOverFinal hX ht
  have := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hpushCat : categoricalEquivalences φ.pushforward :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  obtain ⟨ψ, hψ_push, -, hψ₂⟩ := exists_geometricMorphism_of_equivalence
    hX (isInfinityTopos_simplicialOvercategory hX t) hinvCat
  have hψEt : ψ.IsEtale :=
    GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward ψ (hψ_push ▸ hinvCat)
  have hφ_inv : AreHomotopic (φ.inverseImage ≫ φ.pushforward) (𝟙 X) := by
    obtain ⟨s, -, h₁, h₂⟩ := exists_homotopyInverse' hpushCat
    have hHom : AreHomotopic φ.inverseImage s :=
      φ.adjunction.areHomotopic_of_commonRightAdjoint
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)
    exact (hHom.comp_right φ.pushforward).trans h₂
  have hψ_inv : AreHomotopic ψ.inverseImage φ.pushforward := by
    have h1 : AreHomotopic (ψ.inverseImage ≫ φ.inverseImage) (𝟙 _) := hψ_push ▸ hψ₂
    have h2 := (h1.comp_right φ.pushforward).trans (by rw [Category.id_comp]; exact .refl _)
    have h3 := (hφ_inv.comp_left ψ.inverseImage).symm
    simpa only [Category.assoc, Category.comp_id] using h3.trans h2
  refine ⟨WideSubcategory.isoMk
    { hom := Quotient.mk _ (LeftGeometricMorphism.ofGeometricMorphism ψ)
      inv := Quotient.mk _ (LeftGeometricMorphism.ofGeometricMorphism φ)
      hom_inv_id := by
        refine Quotient.sound ?_
        change AreHomotopic (ψ.inverseImage ≫ φ.inverseImage) (𝟙 _)
        exact hψ_push ▸ hψ₂
      inv_hom_id := by
        refine Quotient.sound ?_
        change AreHomotopic (φ.inverseImage ≫ ψ.inverseImage) (𝟙 _)
        exact (hψ_inv.comp_left φ.inverseImage).trans hφ_inv } hψEt hEt⟩

/-- Pulling back along a morphism `α : U ⟶ t` to a final object `t` of `X` recovers the slice
inverse image `π_U^* : X ⟶ X_{/U}` under the equivalence `X ≃ X_{/t}`. -/
theorem areHomotopic_slicePullback_toFinal [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ X) (ht : IsFinal X (edgeVertex α 1))
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g)
    (π_t : GeometricMorphism.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint α 1)) X)
    (hπ_t : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (edgeEndpointPoint α 1)) π_t.inverseImage)
    (π_U : GeometricMorphism.{u, u + 1} (simplicialOvercategory (edgeEndpointPoint α 0)) X)
    (hπ_U : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (edgeEndpointPoint α 0)) π_U.inverseImage) :
    categoricalEquivalences π_t.inverseImage ∧
      AreHomotopic (π_t.inverseImage ≫ g) π_U.inverseImage := by
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  have htriv : trivialKanFibrations (simplicialOvercategoryProjection (edgeEndpointPoint α 1)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection (edgeVertex α 1)).1 ht
  have hprojCat : categoricalEquivalences
      (simplicialOvercategoryProjection (edgeEndpointPoint α 1)) :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' hprojCat
  have hHom : AreHomotopic π_t.inverseImage s :=
    hπ_t.areHomotopic_rightAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)
  exact ⟨categoricalEquivalences_of_areHomotopic hHom.symm hs,
    areHomotopic_slicePullback_comp_sliceInverseImage hX α hg π_U hπ_U π_t hπ_t⟩

/-! #### Étale-over-`X` full-subcategory characterization & étale-slice correspondence -/

/-- **HTT Remark 6.3.5.10 (full-subcategory identification via Corollary 6.3.5.9).** Given étale
geometric morphisms `f : Y ⟶ X` and `g : Z ⟶ X`, every geometric morphism `h : Z ⟶ Y` commuting
over `X` up to homotopy is automatically étale. -/
theorem isEtale_of_comm_over_etale {Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (g : GeometricMorphism.{u, u + 1} Z X)
    (h : GeometricMorphism.{u, u + 1} Z Y)
    (hf : f.IsEtale) (hg : g.IsEtale)
    (hcomm : AreHomotopic g.inverseImage (f.inverseImage ≫ h.inverseImage)) :
    h.IsEtale :=
  (GeometricMorphism.isEtale_iff_of_comp h f g hcomm hf).2 hg

/-- Pushforward orientation of the full-subcategory identification via Corollary 6.3.5.9. -/
theorem isEtale_of_comm_pushforward_over_etale {Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (g : GeometricMorphism.{u, u + 1} Z X)
    (h : GeometricMorphism.{u, u + 1} Z Y)
    (hf : f.IsEtale) (hg : g.IsEtale)
    (hcomm : AreHomotopic g.pushforward (h.pushforward ≫ f.pushforward)) :
    h.IsEtale :=
  (GeometricMorphism.isEtale_iff_of_comp_pushforward h f g hcomm hf).2 hg

/-- Every inverse image functor `F : Y ⟶ Z` between ∞-topoi étale over `X` that commutes with the
inverse images from `X` is automatically an étale left-adjoint geometric morphism. -/
theorem isEtaleLeftGeometricMorphism_of_comm_over_etale {Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (g : GeometricMorphism.{u, u + 1} Z X)
    (hf : f.IsEtale) (hg : g.IsEtale)
    {F : Y ⟶ Z} (hF : IsInverseImageFunctor F)
    (hcomm : AreHomotopic (f.inverseImage ≫ F) g.inverseImage) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} F := by
  have := f.targetTopos.quasicategory_ambient
  have := f.sourceTopos.quasicategory_ambient
  have := g.sourceTopos.quasicategory_ambient
  exact (isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage f.sourceTopos g.sourceTopos F).2
    ⟨hF, .of_comp g.sourceTopos f.sourceTopos f.targetTopos hf hF (hg.of_areHomotopic hcomm.symm)⟩

/-- **HTT Remark 6.3.5.10 (full faithfulness on mapping spaces via Remarks 6.3.5.7 & 6.3.5.9).**
For any objects `U, V` of an ∞-topos `X` with slice geometric morphisms `π_U : X_{/U} ⟶ X` and
`π_V : X_{/V} ⟶ X`, the homotopy fiber of composition with `π_V^*` from
`Map_{LTop}(X_{/V}, X_{/U})` to `Map_{LTop}(X, X_{/U})` over `π_U^*` is categorically equivalent to
`Map_X(U, V)`, and every inverse image functor in this fiber is étale. -/
theorem exists_etaleSlice_mappingSpace_equivalence {U V : X _⦋0⦌}
    (π_V : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ_V : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π_V.inverseImage)
    (π_U : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ_U : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π_U.inverseImage) :
    ∃ (E : SSet.{u + 1}) (c : inverseImageCore
        (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⟶ E)
      (q : E ⟶ inverseImageCore X
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))),
      categoricalEquivalences c ∧ Fibration q ∧
      c ≫ q = inverseImageCoreRestriction (.of_geometricMorphism π_V) _ ∧
      (∃ d : cylinderMappingFiber U V ⟶ pullback q (SSet.const (inverseImageCoreVertex
          (.of_geometricMorphism π_U)) : (Δ[0] : SSet.{u + 1}) ⟶ _),
        categoricalEquivalences d) ∧
      (∀ F : simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
          simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X),
        IsInverseImageFunctor F → AreHomotopic (π_V.inverseImage ≫ F) π_U.inverseImage →
          IsEtaleLeftGeometricMorphism.{u, u + 1} F) := by
  obtain ⟨E, c, q, hc, hq, hcq, d, hd⟩ :=
    exists_mappingSpace_equivalence_slice_slice π_V hπ_V π_U hπ_U
  refine ⟨E, c, q, hc, hq, hcq, ⟨d, hd⟩, fun F hF hcomm ↦ ?_⟩
  exact (isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage π_V.sourceTopos π_U.sourceTopos F).2
    ⟨hF, isEtaleInverseImage_slice_slice π_V hπ_V π_U hπ_U hF hcomm⟩

/-- **HTT Remark 6.3.5.10 (essential surjectivity onto étale ∞-topoi over `X`).** Every étale
geometric morphism `f : Y ⟶ X` is equivalent over `X` to the slice geometric morphism
`π_U : X_{/U} ⟶ X` for some object `U` of `X`. -/
theorem exists_sliceEquivalence_of_isEtale {Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (hf : f.IsEtale) :
    ∃ (U : X _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
      (e : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
        π.inverseImage ∧
      categoricalEquivalences e ∧
      AreHomotopic (f.inverseImage ≫ e) π.inverseImage ∧
      AreHomotopic f.pushforward (e ≫ π.pushforward) := by
  have hX := f.targetTopos
  have := hX.quasicategory_ambient
  have := f.sourceTopos.quasicategory_ambient
  obtain ⟨U₀, e, he, hU₀⟩ := hf
  obtain ⟨U, rfl⟩ : ∃ U : X _⦋0⦌, SSet.const U = U₀ :=
    ⟨SSet.yonedaEquiv U₀, (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  have := π.sourceTopos.quasicategory_ambient
  have hInv : AreHomotopic (f.inverseImage ≫ e) π.inverseImage :=
    hU₀.areHomotopic_rightAdjoint hπ
  obtain ⟨e', _, h₁, h₂⟩ := exists_homotopyInverse' he
  have hPush : AreHomotopic f.pushforward (e ≫ π.pushforward) := by
    have hadj₁ : IsQuasicategoryLeftAdjoint (f.inverseImage ≫ e) (e' ≫ f.pushforward) :=
      isQuasicategoryLeftAdjoint_comp f.inverseImage e f.pushforward e' f.adjunction
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)
    have hA : AreHomotopic (e' ≫ f.pushforward) π.pushforward :=
      (hadj₁.of_areHomotopic_left hInv).areHomotopic_rightAdjoint π.adjunction
    have hB : AreHomotopic (e ≫ e' ≫ f.pushforward) (e ≫ π.pushforward) := hA.comp_left e
    have hC : AreHomotopic ((e ≫ e') ≫ f.pushforward) f.pushforward := by
      simpa only [Category.id_comp] using h₁.comp_right f.pushforward
    exact hC.symm.trans (by simpa only [Category.assoc] using hB)
  exact ⟨U, π, e, hπ, he, hInv, hPush⟩

/-- **Essential image characterization (HTT Remark 6.3.5.10).** A geometric morphism `f : Y ⟶ X`
is étale if and only if `(Y, f)` is equivalent over `X` to `(X_{/U}, π_U)` for some object `U` of
`X`. -/
theorem isEtale_iff_exists_sliceEquivalence {Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    f.IsEtale ↔
      ∃ (U : X _⦋0⦌)
        (π : GeometricMorphism.{u, u + 1}
          (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
        (e : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)),
        IsQuasicategoryLeftAdjoint
          (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
          π.inverseImage ∧
        categoricalEquivalences e ∧
        AreHomotopic (f.inverseImage ≫ e) π.inverseImage ∧
        AreHomotopic f.pushforward (e ≫ π.pushforward) := by
  constructor
  · exact exists_sliceEquivalence_of_isEtale f
  · rintro ⟨U, π, e, hπ, he, hInv, -⟩
    have := f.targetTopos.quasicategory_ambient
    have := f.sourceTopos.quasicategory_ambient
    have := π.sourceTopos.quasicategory_ambient
    exact ⟨SSet.const U, e, he, hπ.of_areHomotopic_right hInv.symm⟩

end Remark63510

end

end HigherToposTheory.EtaleSliceFibration
