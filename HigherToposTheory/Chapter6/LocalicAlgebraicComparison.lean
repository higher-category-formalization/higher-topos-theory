module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.GeometricMorphismImageFactorization
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.OrdinaryToposCharacterization
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.GeometricMorphismImageTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Yoneda

/-!
# Localic algebraic comparison and the `k = 1` failure (HTT Remark 6.3.6.9)

This module formalizes [HTT Remark 6.3.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656)
(April 9, 2017, printed p. 638):

> *Let `𝒳` be an `n`-localic ∞-topos and let `𝒴` be the `2`-localic ∞-topos associated to the
> `2`-topos `τ≤1 𝒳`, so that we have a geometric morphism `f : 𝒳 → 𝒴`. It follows from
> Corollary 6.3.6.7 that `f` is algebraic. Roughly speaking, this tells us that there is only a very
> superficial interaction between the theory of `k`-categories and "topology," for `k > 2`. On the
> other hand, this statement fails dramatically if `k = 1`: the relationship between an ordinary
> topos and its underlying locale is typically very complicated and not algebraic in any reasonable
> sense.*

## Main results

### Part 1: Truncated restrictions and the `k > 2` algebraic comparison bridge

- `IsEssSurjOnTruncated`: essential surjectivity of a functor on `k`-truncated objects.
- `isTruncatedObject_of_isFullyFaithful`: fully faithful functors reflect `k`-truncated objects.
- `isEssSurjOnTruncated_right_of_comp`: if `f ≈ h ≫ g` with `g` fully faithful and `f` essentially
  surjective on `k`-truncated objects, then `g` is essentially surjective on `k`-truncated objects.
- `truncatedInverseImage`, `truncatedPushforward`, `isQuasicategoryLeftAdjoint_truncated`,
  `isLeftExact_truncatedInverseImage`: every geometric morphism `f : X ⟶ Y` of ∞-topoi restricts
  to an adjunction `τ≤k Y ⇄ τ≤k X` with left exact left adjoint.
- `categoricalEquivalences_truncatedInverseImage_of_truncatedPushforward`,
  `isEssSurjOnTruncated_of_truncatedPushforward_equiv`: if `f_* : τ≤k X ⟶ τ≤k Y` is a categorical
  equivalence, then so is `f^* : τ≤k Y ⟶ τ≤k X`, and `f^*` is essentially surjective on
  `k`-truncated objects.
- `SatisfiesCorollary6367`: the HTT Corollary 6.3.6.7 contract for an ∞-topos `X`.
- `isAlgebraic_of_satisfiesCorollary6367_of_factorization`,
  `isAlgebraic_of_satisfiesCorollary6367`,
  `isAlgebraic_of_truncatedPushforward_one_equiv`: deduction of algebraicity of `f : X ⟶ Y` in
  Remark 6.3.6.9 from Corollary 6.3.6.7 and the mounted Proposition 6.3.6.2 image factorization
  (`GeometricMorphism.image_isInfinityTopos`).
- `satisfiesCorollary6367_of_generatesUnderSmallColimits` (adapted from `@windshower`'s suggestion
  on `higher-topos-theory#1728#issuecomment-7996982529`),
  `satisfiesCorollary6367_printedPresheaves`, `satisfiesCorollary6367_spaces`, and
  `satisfiesCorollary6367_of_forall_isTruncatedObject_one`: unconditional criteria for
  `SatisfiesCorollary6367`, including presheaves on any small `2`-category and the ∞-topos of
  spaces `𝒮`. (The case `k = 2` asked at the end of Remark 6.3.6.9 is not treated here.)

### Part 2: Ordinary Grothendieck `1`-topoi and the unconditional `k = 1` failure `B(ℤ/2ℤ) → Set`

- `OrdinaryGeometricMorphism`, `OrdinaryGeometricMorphism.imageObjects`,
  `OrdinaryGeometricMorphism.IsAlgebraic`: ordinary Grothendieck `1`-topos geometric morphisms and
  their algebraic images (the smallest full subcategory containing `f^* Y` and stable under small
  colimits and finite limits).
- `Z2`, `BZ2`, `ofMulAction`, `mulActionOfObj`: the group `ℤ/2ℤ` and the ordinary Grothendieck
  `1`-topos `B(ℤ/2ℤ) = ((SingleObj Z2)ᵒᵖ ⥤ Type u)` of sets with a `ℤ/2ℤ`-action (involution),
  proved to satisfy `IsOrdinaryTopos` (`isOrdinaryTopos_bZ2`, alongside `isOrdinaryTopos_type`).
- `bZ2ToSet`: the canonical geometric morphism `B(ℤ/2ℤ) → Set` whose inverse image equips a set
  with the trivial `ℤ/2ℤ`-action (`trivialActionFunctor`, proved fully faithful) and whose
  pushforward takes fixed points (`fixedPointsFunctor`).
- `subterminalEquivalence_bZ2_type`, `subobjectTerminalOrderIso_bZ2_type`,
  `subobjectTerminalOrderIso_bZ2_prop`, `isLocale_subobjectTerminal_bZ2`,
  `infinitySieveBZ2OrderIsoProp`: `B(ℤ/2ℤ)` and `Set` have equivalent categories of `(-1)`-truncated
  (subterminal) objects and isomorphic underlying locales (both isomorphic to the trivial 2-element
  locale `Ω = {0, 1}`), and the ∞-topos `𝒫(B(ℤ/2ℤ))` likewise has trivial 2-element sieve locale.
- `bZ2ToSet_imageObjects_eq_trivialActionProperty`, `regularRep`, `not_isTrivialAction_regularRep`,
  `not_mem_imageObjects_regularRep`, `not_isAlgebraic_bZ2ToSet`,
  `not_essSurj_bZ2ToSet_inverseImage`, `k_eq_one_failure_bZ2ToSet`: **unconditional `k = 1`
  failure theorem** showing that every object in the closure of `f^*(Set)` under ALL small colimits
  and ALL small limits carries the trivial `ℤ/2ℤ`-action, so the regular representation `ℤ/2ℤ` is
  never reached, and `bZ2ToSet` is neither an equivalence nor algebraic despite inducing an
  isomorphism on underlying locales.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.LocalicAlgebraicComparison

noncomputable section

/-! ### Part 1: Truncated restrictions and the `k > 2` algebraic comparison bridge -/

section InfinityToposComparison

/-- A simplicial map `F : Y ⟶ X` is *essentially surjective on `k`-truncated objects* if every
`k`-truncated object of `X` is equivalent in `X.HomotopyCategory` to `F(y)` for some `k`-truncated
object `y` of `Y`. -/
@[expose] def IsEssSurjOnTruncated {Y X : SSet.{v}} (k : ℤ) (F : Y ⟶ X) : Prop :=
  ∀ x : X _⦋0⦌, IsTruncatedObject k x →
    ∃ y : Y _⦋0⦌, IsTruncatedObject k y ∧
      Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x)

/-- A fully faithful functor between quasicategories reflects `k`-truncated objects. -/
theorem isTruncatedObject_of_isFullyFaithful {Z X : SSet.{v}} [Z.Quasicategory] [X.Quasicategory]
    {g : Z ⟶ X} (hg : SimplicialMap.IsFullyFaithful g) {k : ℤ} {z : Z _⦋0⦌}
    (hz : IsTruncatedObject k (g.app (op ⦋0⦌) z)) : IsTruncatedObject k z := by
  have hff :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap g).1
      hg
  intro w
  have h₁ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso w z).hom) k
  have h₂ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (hff w z)) k
  have h₃ := isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (rightMappingSpaceIso (g.app (op ⦋0⦌) w) (g.app (op ⦋0⦌) z)).hom) k
  exact (h₁.trans (h₂.trans h₃.symm)).2 (hz (g.app (op ⦋0⦌) w))

/-- Essential surjectivity on `k`-truncated objects is invariant under homotopy of functors. -/
theorem isEssSurjOnTruncated_of_areHomotopic {Y X : SSet.{v}} [X.Quasicategory]
    {F F' : Y ⟶ X} (h : AreHomotopic F F') {k : ℤ} (hF : IsEssSurjOnTruncated k F) :
    IsEssSurjOnTruncated k F' := by
  intro x hx
  obtain ⟨y, hy, ⟨i⟩⟩ := hF x hx
  obtain ⟨j⟩ := h.symm.nonempty_iso_app y
  exact ⟨y, hy, ⟨j ≪≫ i⟩⟩

/-- If `f ≈ h ≫ g` with `g` fully faithful and `f` essentially surjective on `k`-truncated objects,
then `g` is essentially surjective on `k`-truncated objects. -/
theorem isEssSurjOnTruncated_right_of_comp {Y Z X : SSet.{v}} [Y.Quasicategory]
    [Z.Quasicategory] [X.Quasicategory] {f : Y ⟶ X} {h : Y ⟶ Z} {g : Z ⟶ X}
    (hfac : AreHomotopic f (h ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) {k : ℤ}
    (hf : IsEssSurjOnTruncated k f) : IsEssSurjOnTruncated k g := by
  intro x hx
  obtain ⟨y, _, ⟨i⟩⟩ := isEssSurjOnTruncated_of_areHomotopic hfac hf x hx
  let z : Z _⦋0⦌ := h.app (op ⦋0⦌) y
  have hgz : IsTruncatedObject k (g.app (op ⦋0⦌) z) :=
    (isTruncatedObject_iff_of_iso i k).2 hx
  exact ⟨z, isTruncatedObject_of_isFullyFaithful hg hgz, ⟨i⟩⟩

/-- When `F` preserves `k`-truncated objects, `IsEssSurjOnTruncated k F` is equivalent to essential
surjectivity of the restricted functor `τ≤k Y ⟶ τ≤k X` on homotopy categories. -/
theorem isEssSurjOnTruncated_iff_essSurj_truncatedObjectsMap {Y X : SSet.{v}}
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (k : ℤ)
    (hF : ∀ y : Y _⦋0⦌, IsTruncatedObject k y → IsTruncatedObject k (F.app (op ⦋0⦌) y)) :
    IsEssSurjOnTruncated k F ↔ (mapHomotopyCategory (truncatedObjectsMap F k hF)).EssSurj := by
  let : (truncatedObjects k Y : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k X : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hffι : (mapHomotopyCategory (truncatedObjects k X).ι).Full ∧
      (mapHomotopyCategory (truncatedObjects k X).ι).Faithful := by
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k X)).ordinary
    exact ⟨ff.full, ff.faithful⟩
  have := hffι.1
  have := hffι.2
  have hι_obj (y' : (truncatedObjects k Y : SSet.{v}) _⦋0⦌) :
      (mapHomotopyCategory (truncatedObjects k X).ι).obj
        ((mapHomotopyCategory (truncatedObjectsMap F k hF)).obj (HomotopyCategory.mk y')) =
        HomotopyCategory.mk (F.app (op ⦋0⦌) y'.val) :=
    congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (congr_app (truncatedObjectsMap_ι F k hF) (op ⦋0⦌)) y')
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    induction x using HomotopyCategory.rec with | mk x => ?_
    obtain ⟨y, hy, ⟨i⟩⟩ := h x.val (isTruncatedObject_val x)
    let y' : (truncatedObjects k Y : SSet.{v}) _⦋0⦌ :=
      ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy⟩
    have hιx : (mapHomotopyCategory (truncatedObjects k X).ι).obj (HomotopyCategory.mk x) =
        HomotopyCategory.mk x.val := rfl
    let j : (mapHomotopyCategory (truncatedObjects k X).ι).obj
        ((mapHomotopyCategory (truncatedObjectsMap F k hF)).obj (HomotopyCategory.mk y')) ≅
        (mapHomotopyCategory (truncatedObjects k X).ι).obj (HomotopyCategory.mk x) :=
      eqToIso (hι_obj y') ≪≫ i ≪≫ eqToIso hιx.symm
    exact ⟨HomotopyCategory.mk y',
      ⟨Functor.preimageIso (mapHomotopyCategory (truncatedObjects k X).ι) j⟩⟩
  · intro h x hx
    let x' : (truncatedObjects k X : SSet.{v}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
    obtain ⟨y', ⟨i⟩⟩ := h.mem_essImage (HomotopyCategory.mk x')
    induction y' using HomotopyCategory.rec with | mk y' => ?_
    exact ⟨y'.val, isTruncatedObject_val y',
      ⟨eqToIso (hι_obj y').symm ≪≫ (mapHomotopyCategory (truncatedObjects k X).ι).mapIso i⟩⟩

/-- The inverse image of a geometric morphism of ∞-topoi preserves `k`-truncated objects. -/
theorem isTruncatedObject_inverseImage_map {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) (y : Y _⦋0⦌) (hy : IsTruncatedObject k y) :
    IsTruncatedObject k (f.inverseImage.app (op ⦋0⦌) y) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.leftExact.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      f.targetTopos.admitsFiniteColimits_op K p) k hy

/-- The pushforward of a geometric morphism of ∞-topoi is left exact. -/
theorem isLeftExact_pushforward {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) : IsLeftExact f.pushforward := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    f.sourceTopos.admitsFiniteColimits_op f.pushforward).2
    fun _ _ q hq ↦ f.adjunction.isLimitDiagram_comp q hq

/-- The pushforward of a geometric morphism of ∞-topoi preserves `k`-truncated objects. -/
theorem isTruncatedObject_pushforward_map {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) (x : X _⦋0⦌) (hx : IsTruncatedObject k x) :
    IsTruncatedObject k (f.pushforward.app (op ⦋0⦌) x) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact (isLeftExact_pushforward f).isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      f.sourceTopos.admitsFiniteColimits_op K p) k hx

/-- The restriction `τ≤k f^* : τ≤k Y ⟶ τ≤k X` of the inverse image of a geometric morphism to
`k`-truncated objects. -/
@[expose] def truncatedInverseImage {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) :
    (truncatedObjects k Y : SSet.{u + 1}) ⟶ (truncatedObjects k X : SSet.{u + 1}) :=
  truncatedObjectsMap f.inverseImage k (isTruncatedObject_inverseImage_map f k)

/-- The restriction `τ≤k f_* : τ≤k X ⟶ τ≤k Y` of the pushforward of a geometric morphism to
`k`-truncated objects. -/
@[expose] def truncatedPushforward {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) :
    (truncatedObjects k X : SSet.{u + 1}) ⟶ (truncatedObjects k Y : SSet.{u + 1}) :=
  truncatedObjectsMap f.pushforward k (isTruncatedObject_pushforward_map f k)

/-- For any geometric morphism `f : X ⟶ Y`, the restricted inverse image `τ≤k f^*` is left adjoint
to the restricted pushforward `τ≤k f_*`. -/
theorem isQuasicategoryLeftAdjoint_truncated {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) :
    IsQuasicategoryLeftAdjoint (truncatedInverseImage f k) (truncatedPushforward f k) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.adjunction.restrict_fullSubcategories
    (truncatedObjectsMap_ι _ _ _) (truncatedObjectsMap_ι _ _ _)

/-- The restricted inverse image `τ≤k f^*` is left exact. -/
theorem isLeftExact_truncatedInverseImage {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ) :
    IsLeftExact (truncatedInverseImage f k) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.leftExact.restrict_truncatedObjects f.targetTopos.admitsFiniteColimits_op k _

/-- A left adjoint to a categorical equivalence between quasicategories is a categorical
equivalence. -/
private theorem categoricalEquivalences_leftAdjoint_of_rightAdjoint {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : categoricalEquivalences R) :
    categoricalEquivalences L := by
  obtain ⟨S, hSR, hRS⟩ := (categoricalEquivalences_iff_exists_inverse R).1 hR
  have hS : categoricalEquivalences S :=
    (categoricalEquivalences_iff_exists_inverse S).2 ⟨R, hRS, hSR⟩
  have hSR' : AreHomotopic (R ≫ S) (𝟙 D) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hSR
  have hRS' : AreHomotopic (S ≫ R) (𝟙 C) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hRS
  have adjS : IsQuasicategoryLeftAdjoint S R :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hRS' hSR'
  have hLS : AreHomotopic L S := adj.areHomotopic_of_commonRightAdjoint adjS
  obtain ⟨R', hLR', hR'L⟩ := (categoricalEquivalences_iff_exists_inverse S).1 hS
  have hLR'' : AreHomotopic (L ≫ R') (𝟙 C) :=
    (hLS.comp_right R').trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hLR')
  have hR'L'' : AreHomotopic (R' ≫ L) (𝟙 D) :=
    (hLS.comp_left R').trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hR'L)
  exact (categoricalEquivalences_iff_exists_inverse L).2
    ⟨R', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hLR'',
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hR'L''⟩

/-- If `f_* : τ≤k X ⟶ τ≤k Y` is a categorical equivalence, then so is `f^* : τ≤k Y ⟶ τ≤k X`. -/
theorem categoricalEquivalences_truncatedInverseImage_of_truncatedPushforward
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ)
    (h : categoricalEquivalences (truncatedPushforward f k)) :
    categoricalEquivalences (truncatedInverseImage f k) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  have : (truncatedObjects k X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (truncatedObjects k Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact categoricalEquivalences_leftAdjoint_of_rightAdjoint
    (isQuasicategoryLeftAdjoint_truncated f k) h

/-- If `f_* : τ≤k X ⟶ τ≤k Y` is a categorical equivalence (as for the comparison map to the
`(k+1)`-localic ∞-topos associated to `τ≤k X`), then `f^*` is essentially surjective on
`k`-truncated objects. -/
theorem isEssSurjOnTruncated_of_truncatedPushforward_equiv {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) (k : ℤ)
    (h : categoricalEquivalences (truncatedPushforward f k)) :
    IsEssSurjOnTruncated k f.inverseImage := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  have hL := categoricalEquivalences_truncatedInverseImage_of_truncatedPushforward f k h
  have hEq : (mapHomotopyCategory (truncatedObjectsMap f.inverseImage k
      (isTruncatedObject_inverseImage_map f k))).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      hL).isEquivalence_mapHomotopyCategory
  exact (isEssSurjOnTruncated_iff_essSurj_truncatedObjectsMap k
    (isTruncatedObject_inverseImage_map f k)).2 hEq.essSurj

/-- **HTT Corollary 6.3.6.7 contract** for an ∞-topos `X`: every geometric morphism `g : X ⟶ Z`
whose inverse image `g^*` is fully faithful and essentially surjective on `1`-truncated objects
has `g^*` a categorical equivalence. By HTT Corollary 6.3.6.7, this holds for every `n`-localic
∞-topos `X`. -/
@[expose] def SatisfiesCorollary6367 (X : SSet.{u + 1}) : Prop :=
  ∀ ⦃Z : SSet.{u + 1}⦄ (g : GeometricMorphism.{u, u + 1} X Z),
    SimplicialMap.IsFullyFaithful g.inverseImage →
    IsEssSurjOnTruncated 1 g.inverseImage →
    categoricalEquivalences g.inverseImage

/-- **HTT Remark 6.3.6.9 (`k > 2` comparison, from an image factorization).**
Suppose `X` satisfies Corollary 6.3.6.7 and `f : X ⟶ Y` is a geometric morphism whose inverse image
is essentially surjective on `1`-truncated objects and which admits a factorization `f ≈ g ∘ h`
with `g^*` fully faithful and `h` algebraic. Then `g^*` is a categorical equivalence and `f` is
algebraic. -/
theorem isAlgebraic_of_satisfiesCorollary6367_of_factorization {X Y Z : SSet.{u + 1}}
    (hX : SatisfiesCorollary6367.{u} X) (f : GeometricMorphism.{u, u + 1} X Y)
    {g : GeometricMorphism.{u, u + 1} X Z} {h : GeometricMorphism.{u, u + 1} Z Y}
    (hfac : AreHomotopic f.inverseImage (g.comp h).inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) (hh : h.IsAlgebraic)
    (hf : IsEssSurjOnTruncated 1 f.inverseImage) :
    categoricalEquivalences g.inverseImage ∧ f.IsAlgebraic := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  have hgEss : IsEssSurjOnTruncated 1 g.inverseImage :=
    isEssSurjOnTruncated_right_of_comp hfac hg hf
  have hgEq : categoricalEquivalences g.inverseImage := hX g hg hgEss
  have hghAlg : (g.comp h).IsAlgebraic :=
    (GeometricMorphism.isAlgebraic_of_categoricalEquivalences hgEq).comp hh
  have hfAlg : f.IsAlgebraic := by
    rw [GeometricMorphism.isAlgebraic_iff] at hghAlg ⊢
    rw [GeometricMorphism.imageObjects_eq_of_areHomotopic hfac]
    exact hghAlg
  exact ⟨hgEq, hfAlg⟩

/-- **HTT Remark 6.3.6.9 (`k > 2` comparison, via Proposition 6.3.6.2 image factorization).**
Suppose `X` satisfies Corollary 6.3.6.7 and `f : X ⟶ Y` is a geometric morphism whose inverse image
is essentially surjective on `1`-truncated objects. Then `f` is algebraic. -/
theorem isAlgebraic_of_satisfiesCorollary6367 {X Y : SSet.{u + 1}}
    (hX : SatisfiesCorollary6367.{u} X) (f : GeometricMorphism.{u, u + 1} X Y)
    (hf : IsEssSurjOnTruncated 1 f.inverseImage) : f.IsAlgebraic := by
  obtain ⟨g, h, -, -, hgh, -, hgFF, hh⟩ := f.exists_factorization
  have hfac : AreHomotopic f.inverseImage (g.comp h).inverseImage := by
    rw [hgh]
    exact AreHomotopic.refl _
  exact (isAlgebraic_of_satisfiesCorollary6367_of_factorization hX f hfac hgFF hh hf).2

/-- **HTT Remark 6.3.6.9 (`k > 2` comparison, from equivalence on `τ≤1`).**
Let `f : X ⟶ Y` be a geometric morphism of ∞-topoi inducing a categorical equivalence
`τ≤1 f_* : τ≤1 X ⟶ τ≤1 Y` (in particular, when `Y` is the `2`-localic ∞-topos associated to the
`2`-topos `τ≤1 X`). Under Corollary 6.3.6.7 for `X`, `f` is algebraic. -/
theorem isAlgebraic_of_truncatedPushforward_one_equiv {X Y : SSet.{u + 1}}
    (hX : SatisfiesCorollary6367.{u} X) (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f 1)) : f.IsAlgebraic :=
  isAlgebraic_of_satisfiesCorollary6367 hX f
    (isEssSurjOnTruncated_of_truncatedPushforward_equiv f 1 hEq)

/-- Positive criterion with genuine mathematical content (suggested by `@windshower` in
`higher-topos-theory#1728#issuecomment-7996982529`): if the `1`-truncated objects of `X` generate
`X` under small colimits, then `X` satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_generatesUnderSmallColimits {X : SSet.{u + 1}}
    (h : GeneratesUnderSmallColimits.{u} {x : X _⦋0⦌ | IsTruncatedObject 1 x}) :
    SatisfiesCorollary6367.{u} X := by
  intro Z g hgFF hgEss
  refine (g.isAlgebraic_iff_categoricalEquivalences hgFF).1 ?_
  refine h g.imageObjects (fun x hx ↦ ?_) g.isStableUnderSmallColimits_imageObjects
  obtain ⟨z, _, ⟨i⟩⟩ := hgEss x hx
  exact g.essentialImageProperty_le_imageObjects _ ⟨HomotopyCategory.mk z, ⟨i⟩⟩

/-- Every presheaf ∞-topos `𝒫(C)` on a small quasicategory `C` with `1`-truncated mapping spaces
(i.e. a small `2`-category, in particular any small `1`-category or `Δ[0]`) unconditionally
satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_printedPresheaves {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ x y : C _⦋0⦌, IsHomotopyTruncated 1 (rightMappingSpace x y)) :
    SatisfiesCorollary6367.{u} (printedPresheaves C) := by
  refine satisfiesCorollary6367_of_generatesUnderSmallColimits ?_
  intro P hP hStab
  refine printedYonedaEmbedding_generatesUnderSmallColimits C P ?_ hStab
  rintro _ ⟨⟨y⟩, rfl⟩
  exact hP _ ((isTruncatedObject_printedPresheaves_iff (printedYonedaVertex y) 1).2
    fun x ↦ isTruncatedObject_value_printedYonedaVertex hC x y)

/-- The ∞-topos of spaces `𝒮` unconditionally satisfies `SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_spaces : SatisfiesCorollary6367.{u} spaces.{u} := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have hMap : ∀ x y : (Δ[0] : SSet.{u}) _⦋0⦌, IsHomotopyTruncated 1 (rightMappingSpace x y) := by
    intro x y
    have hFin : IsTruncatedObject (-2) y :=
      (isTruncatedObject_neg_two_iff_isFinal y).2 fun _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (hFin.mono (by omega)) x
  have hGen : MapGeneratesUnderSmallColimits.{u}
      (printedYonedaEmbedding (Δ[0] : SSet.{u}) ≫ presheaves.pointIso.{u}.hom) :=
    (printedYonedaEmbedding_generatesUnderSmallColimits
      (Δ[0] : SSet.{u})).comp_of_categoricalEquivalence
        (categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
  refine satisfiesCorollary6367_of_generatesUnderSmallColimits ?_
  intro P hP hStab
  refine hGen P ?_ hStab
  rintro _ ⟨⟨y⟩, rfl⟩
  have hy : IsTruncatedObject 1 (printedYonedaVertex y) :=
    (isTruncatedObject_printedPresheaves_iff (printedYonedaVertex y) 1).2
      fun x ↦ isTruncatedObject_value_printedYonedaVertex hMap x y
  have hFF : SimplicialMap.IsFullyFaithful presheaves.pointIso.{u}.inv :=
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso presheaves.pointIso.{u}.inv)).1
  have hInv : IsTruncatedObject 1 (presheaves.pointIso.{u}.inv.app (op ⦋0⦌)
      (presheaves.pointIso.{u}.hom.app (op ⦋0⦌) (printedYonedaVertex y))) := by
    have hEq : presheaves.pointIso.{u}.inv.app (op ⦋0⦌)
        (presheaves.pointIso.{u}.hom.app (op ⦋0⦌) (printedYonedaVertex y)) =
        printedYonedaVertex y :=
      congrFun (congrArg (fun f ↦ f.app (op ⦋0⦌)) presheaves.pointIso.{u}.hom_inv_id) _
    exact hEq.symm ▸ hy
  exact hP _ (isTruncatedObject_of_isFullyFaithful hFF hInv)

/-- Unconditional positive criterion: if every object of `X` is `1`-truncated, then `X` satisfies
`SatisfiesCorollary6367`. -/
theorem satisfiesCorollary6367_of_forall_isTruncatedObject_one {X : SSet.{u + 1}}
    (h : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x) : SatisfiesCorollary6367.{u} X := by
  intro Z g hgFF hgEss
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  refine categoricalEquivalences_of_isFullyFaithful hgFF ⟨fun x ↦ ?_⟩
  induction x using HomotopyCategory.rec with | mk x => ?_
  obtain ⟨z, _, ⟨i⟩⟩ := hgEss x (h x)
  exact ⟨HomotopyCategory.mk z, ⟨i⟩⟩

end InfinityToposComparison

/-! ### Part 2: Ordinary Grothendieck `1`-topoi, algebraic morphisms, and underlying locales -/

section OrdinaryToposFramework

/-- A full subcategory `P` of an ordinary category `C` is *stable under `u`-small colimits* if
every colimit cocone over a `u`-small diagram taking values in `P` has its cocone point in `P`. -/
@[expose] def IsStableUnderSmallColimitsOrdinary {C : Type*} [Category* C]
    (P : ObjectProperty C) : Prop :=
  ∀ ⦃J : Type u⦄ [SmallCategory J] (D : J ⥤ C) (c : Cocone D),
    IsColimit c → (∀ j : J, P (D.obj j)) → P c.pt

/-- A full subcategory `P` of an ordinary category `C` is *stable under `u`-small limits* if
every limit cone over a `u`-small diagram taking values in `P` has its cone point in `P`. -/
@[expose] def IsStableUnderSmallLimitsOrdinary {C : Type*} [Category* C]
    (P : ObjectProperty C) : Prop :=
  ∀ ⦃J : Type u⦄ [SmallCategory J] (D : J ⥤ C) (c : Cone D),
    IsLimit c → (∀ j : J, P (D.obj j)) → P c.pt

/-- A full subcategory `P` of an ordinary category `C` is *stable under finite limits* if every
limit cone over a finite diagram taking values in `P` has its cone point in `P`. -/
@[expose] def IsStableUnderFiniteLimitsOrdinary {C : Type*} [Category* C]
    (P : ObjectProperty C) : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] [FinCategory J] (D : J ⥤ C) (c : Cone D),
    IsLimit c → (∀ j : J, P (D.obj j)) → P c.pt

/-- Stability under all `u`-small limits implies stability under finite limits. -/
theorem IsStableUnderSmallLimitsOrdinary.isStableUnderFiniteLimits {C : Type*} [Category* C]
    {P : ObjectProperty C} (hP : IsStableUnderSmallLimitsOrdinary.{u} P) :
    IsStableUnderFiniteLimitsOrdinary P := by
  intro J _ _ D c hc hD
  let e : ULiftHom.{u} (ULift.{u} J) ≌ J := (ULiftHomULiftCategory.equiv.{u, u} J).symm
  exact hP (e.functor ⋙ D) (c.whisker e.functor) (hc.whiskerEquivalence e)
    fun j ↦ hD (e.functor.obj j)

/-- A full subcategory stable under `u`-small colimits is closed under isomorphisms. -/
theorem IsStableUnderSmallColimitsOrdinary.prop_of_iso {C : Type*} [Category* C]
    {P : ObjectProperty C} (hP : IsStableUnderSmallColimitsOrdinary.{u} P)
    {x y : C} (i : x ≅ y) (hx : P x) : P y := by
  let D : Discrete PUnit.{u + 1} ⥤ C := (Functor.const (Discrete PUnit.{u + 1})).obj x
  let c : Cocone D :=
    { pt := y
      ι := { app := fun _ ↦ i.hom, naturality := fun _ _ _ ↦ by simp [D] } }
  have hc : IsColimit c :=
    { desc := fun s ↦ i.inv ≫ s.ι.app ⟨PUnit.unit⟩
      fac := fun s j ↦ by
        rcases j with ⟨⟨⟩⟩
        simp [c]
      uniq := fun s m hm ↦ by
        rw [← Category.id_comp m, ← i.inv_hom_id, Category.assoc]
        congr 1
        simpa [c] using hm ⟨PUnit.unit⟩ }
  exact hP D c hc fun _ ↦ hx

/-- A geometric morphism `f : X → Y` between ordinary Grothendieck `1`-topoi (`IsOrdinaryTopos`),
consisting of a pushforward `f_* : X ⥤ Y` and a left exact left adjoint `f^* : Y ⥤ X`. -/
structure OrdinaryGeometricMorphism (X Y : Type (u + 1))
    [LargeCategory X] [LargeCategory Y] where
  /-- The source is an ordinary Grothendieck `1`-topos. -/
  sourceTopos : IsOrdinaryTopos.{u} X
  /-- The target is an ordinary Grothendieck `1`-topos. -/
  targetTopos : IsOrdinaryTopos.{u} Y
  /-- The pushforward (direct image) functor `f_* : X ⥤ Y`. -/
  pushforward : X ⥤ Y
  /-- The inverse image functor `f^* : Y ⥤ X`. -/
  inverseImage : Y ⥤ X
  /-- The adjunction `f^* ⊣ f_*`. -/
  adjunction : inverseImage ⊣ pushforward
  /-- The inverse image preserves finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits inverseImage

/-- The algebraic image of an ordinary geometric morphism `f : X → Y` (ordinary analogue of HTT
Definition 6.3.6.1): the smallest full subcategory of `X` containing `f^* y` for all `y : Y` and
stable under `u`-small colimits and finite limits. -/
@[expose] def OrdinaryGeometricMorphism.imageObjects {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) :
    ObjectProperty X := fun x ↦
  ∀ P : ObjectProperty X,
    (∀ y : Y, P (f.inverseImage.obj y)) →
    IsStableUnderSmallColimitsOrdinary.{u} P →
    IsStableUnderFiniteLimitsOrdinary P →
    P x

/-- An ordinary geometric morphism `f : X → Y` is *algebraic* if its image coincides with all of `X`. -/
@[expose] def OrdinaryGeometricMorphism.IsAlgebraic {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) : Prop :=
  ∀ x : X, f.imageObjects x

/-- The image contains every object `f^* y`. -/
theorem OrdinaryGeometricMorphism.imageObjects_inverseImage {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) (y : Y) :
    f.imageObjects (f.inverseImage.obj y) :=
  fun _ h _ _ ↦ h y

/-- The image is stable under `u`-small colimits. -/
theorem OrdinaryGeometricMorphism.isStableUnderSmallColimits_imageObjects {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) :
    IsStableUnderSmallColimitsOrdinary.{u} f.imageObjects :=
  fun _ _ D c hc hD P hP hCol hLim ↦ hCol D c hc fun j ↦ hD j P hP hCol hLim

/-- The image is stable under finite limits. -/
theorem OrdinaryGeometricMorphism.isStableUnderFiniteLimits_imageObjects {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) :
    IsStableUnderFiniteLimitsOrdinary f.imageObjects :=
  fun _ _ _ D c hc hD P hP hCol hLim ↦ hLim D c hc fun j ↦ hD j P hP hCol hLim

/-- The image is the least full subcategory containing `f^* Y` and stable under `u`-small colimits
and finite limits. -/
theorem OrdinaryGeometricMorphism.isLeast_imageObjects {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] (f : OrdinaryGeometricMorphism.{u} X Y) :
    IsLeast
      (Set.ofPred fun P : ObjectProperty X ↦
        (∀ y : Y, P (f.inverseImage.obj y)) ∧
        IsStableUnderSmallColimitsOrdinary.{u} P ∧
        IsStableUnderFiniteLimitsOrdinary P)
      f.imageObjects :=
  ⟨⟨f.imageObjects_inverseImage, f.isStableUnderSmallColimits_imageObjects,
    f.isStableUnderFiniteLimits_imageObjects⟩,
    fun _ h _ hx ↦ hx _ h.1 h.2.1 h.2.2⟩

/-- An ordinary geometric morphism with essentially surjective inverse image is algebraic. -/
theorem OrdinaryGeometricMorphism.isAlgebraic_of_essSurj {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] {f : OrdinaryGeometricMorphism.{u} X Y}
    (h : f.inverseImage.EssSurj) : f.IsAlgebraic := by
  intro x
  obtain ⟨y, ⟨i⟩⟩ := h.mem_essImage x
  exact f.isStableUnderSmallColimits_imageObjects.prop_of_iso i (f.imageObjects_inverseImage y)

/-- Non-algebraicity criterion: if a full subcategory `P` contains `f^* Y`, is stable under
`u`-small colimits and finite limits, and omits `x`, then `x ∉ f.imageObjects` and `¬ f.IsAlgebraic`. -/
theorem OrdinaryGeometricMorphism.not_isAlgebraic_of_stable_witness {X Y : Type (u + 1)}
    [LargeCategory X] [LargeCategory Y] {f : OrdinaryGeometricMorphism.{u} X Y}
    {P : ObjectProperty X} (hIm : ∀ y : Y, P (f.inverseImage.obj y))
    (hCol : IsStableUnderSmallColimitsOrdinary.{u} P)
    (hLim : IsStableUnderFiniteLimitsOrdinary P) {x : X} (hx : ¬ P x) :
    ¬ f.imageObjects x ∧ ¬ f.IsAlgebraic :=
  ⟨fun hmem ↦ hx (hmem P hIm hCol hLim), fun halg ↦ hx (halg x P hIm hCol hLim)⟩

/-- An object `X` of an ordinary category `C` is *subterminal* (`(-1)`-truncated) if every object
admits at most one morphism into `X`. -/
@[expose] def IsSubterminal {C : Type*} [Category* C] (X : C) : Prop :=
  ∀ ⦃A : C⦄ (f g : A ⟶ X), f = g

/-- The object property of subterminal (`(-1)`-truncated) objects in an ordinary category `C`. -/
abbrev SubterminalProperty (C : Type*) [Category* C] : ObjectProperty C :=
  IsSubterminal

/-- The unique morphism from a subterminal object to the terminal object is a monomorphism. -/
theorem mono_terminal_from_of_isSubterminal {C : Type*} [Category* C] [HasTerminal C]
    {A : C} (hA : IsSubterminal A) : Mono (terminal.from A) :=
  ⟨fun _ _ _ ↦ hA _ _⟩

end OrdinaryToposFramework

/-! ### Part 3: Unconditional `k = 1` counterexample `B(ℤ/2ℤ) → Set` -/

section BZ2Counterexample

/-- The cyclic group `ℤ/2ℤ` in universe `u`. -/
abbrev Z2 : Type u := ULift.{u} (Multiplicative (ZMod 2))

/-- The non-identity generator of `Z2`. -/
@[expose] def z2Gen : Z2.{u} := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))

/-- The generator `z2Gen` is not the identity element. -/
theorem z2Gen_ne_one : z2Gen.{u} ≠ 1 := by
  intro h
  have h' : (1 : ZMod 2) = 0 := congrArg (fun x : Z2.{u} ↦ Multiplicative.toAdd x.down) h
  exact (by decide : (1 : ZMod 2) ≠ 0) h'

/-- The generator `z2Gen` is an involution: `z2Gen * z2Gen = 1`. -/
theorem z2Gen_mul_self : z2Gen.{u} * z2Gen.{u} = 1 := by
  apply ULift.ext
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
  rfl

/-- Every element of `Z2` is either `1` or `z2Gen`. -/
theorem z2_eq_one_or_gen (g : Z2.{u}) : g = 1 ∨ g = z2Gen.{u} := by
  rcases g with ⟨g⟩
  have h : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
    match Multiplicative.toAdd g with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases h with h0 | h1
  · left
    exact ULift.ext h0
  · right
    exact ULift.ext h1

/-- The ordinary Grothendieck `1`-topos `B(ℤ/2ℤ)` of `u`-small sets with a `ℤ/2ℤ`-action, realized
as the presheaf category `(SingleObj Z2)ᵒᵖ ⥤ Type u`. -/
abbrev BZ2 : Type (u + 1) := (SingleObj Z2.{u})ᵒᵖ ⥤ Type u

/-- The unique object of `(SingleObj Z2)ᵒᵖ`. -/
abbrev bz2Star : (SingleObj Z2.{u})ᵒᵖ := op (SingleObj.star Z2.{u})

/-- The underlying set of an object `X : BZ2`. -/
abbrev bz2Carrier (X : BZ2.{u}) : Type u := X.obj bz2Star

/-- The group element `g : Z2` viewed as a morphism `bz2Star ⟶ bz2Star` in `(SingleObj Z2)ᵒᵖ`. -/
@[expose] def bz2Hom (g : Z2.{u}) : bz2Star.{u} ⟶ bz2Star.{u} :=
  Quiver.Hom.op (show SingleObj.star Z2.{u} ⟶ SingleObj.star Z2.{u} from g)

/-- The `MulAction Z2` on the underlying set of any object `X : BZ2` (using that `Z2` is abelian). -/
@[implicit_reducible, expose] def mulActionOfObj (X : BZ2.{u}) : MulAction Z2.{u} (bz2Carrier X) where
  smul g x := X.map (bz2Hom g) x
  one_smul x := by
    change X.map (𝟙 bz2Star) x = x
    rw [X.map_id]
    rfl
  mul_smul g h x := by
    change X.map (bz2Hom (g * h)) x = X.map (bz2Hom g) (X.map (bz2Hom h) x)
    have hcomp : bz2Hom (g * h) = bz2Hom h ≫ bz2Hom g := by
      rw [mul_comm g h]
      rfl
    rw [hcomp, X.map_comp]
    rfl

/-- Construct an object of `BZ2` from any `u`-small type equipped with a `MulAction Z2`. -/
@[expose] def ofMulAction (α : Type u) [MulAction Z2.{u} α] : BZ2.{u} where
  obj _ := α
  map {x y} f := TypeCat.ofHom fun a ↦ (f.unop : Z2.{u}) • a
  map_id x := by
    ext a
    exact one_smul Z2.{u} a
  map_comp {x y z} f g := by
    ext a
    rcases x with ⟨⟨⟩⟩
    rcases y with ⟨⟨⟩⟩
    rcases z with ⟨⟨⟩⟩
    let fg : Z2.{u} := f.unop
    let gg : Z2.{u} := g.unop
    change (fg * gg) • a = gg • (fg • a)
    rw [mul_comm fg gg, mul_smul]

/-- `BZ2` is an ordinary Grothendieck `1`-topos (HTT Definition 6.1.0.2). -/
theorem isOrdinaryTopos_bZ2 : IsOrdinaryTopos.{u} BZ2.{u} := by
  rw [isOrdinaryTopos_iff_isLeftExactPresheafLocalization]
  let C₀ := AsSmall.{u} (SingleObj Z2.{u})
  let e : (C₀ᵒᵖ ⥤ Type u) ≌ BZ2.{u} :=
    Equivalence.congrLeft (AsSmall.equiv.{u} (C := SingleObj Z2.{u})).symm.op
  exact ⟨C₀, inferInstance, e.functor, e.inverse, ⟨e.toAdjunction⟩,
    inferInstance, inferInstance, inferInstance⟩

/-- `Type u` (`Set`) is an ordinary Grothendieck `1`-topos (HTT Definition 6.1.0.2). -/
theorem isOrdinaryTopos_type : IsOrdinaryTopos.{u} (Type u) := by
  rw [isOrdinaryTopos_iff_isLeftExactPresheafLocalization]
  let e : ((Discrete PUnit.{u + 1})ᵒᵖ ⥤ Type u) ≌ Type u :=
    { functor := (evaluation (Discrete PUnit.{u + 1})ᵒᵖ (Type u)).obj (op ⟨PUnit.unit⟩)
      inverse := Functor.const (Discrete PUnit.{u + 1})ᵒᵖ
      unitIso := NatIso.ofComponents (fun F ↦ NatIso.ofComponents
        (fun x ↦ match x with | op ⟨PUnit.unit⟩ => Iso.refl _)
        (fun {x y} f ↦ by
          rcases x with ⟨⟨⟨⟩⟩⟩
          rcases y with ⟨⟨⟨⟩⟩⟩
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          simp))
        (fun {F G} η ↦ by
          ext x a
          rcases x with ⟨⟨⟨⟩⟩⟩
          rfl)
      counitIso := Iso.refl _
      functor_unitIso_comp := fun F ↦ rfl }
  exact ⟨Discrete PUnit.{u + 1}, inferInstance, e.functor, e.inverse, ⟨e.toAdjunction⟩,
    inferInstance, inferInstance, inferInstance⟩

/-- The inverse image functor `f^* : Set ⥤ B(ℤ/2ℤ)` equipping a set with the trivial `ℤ/2ℤ`-action. -/
@[expose] def trivialActionFunctor : Type u ⥤ BZ2.{u} :=
  Functor.const (SingleObj Z2.{u})ᵒᵖ

/-- The fixed points of a `ℤ/2ℤ`-set `X : BZ2`. -/
@[expose] def FixedPoints (X : BZ2.{u}) : Type u :=
  { x : bz2Carrier X // ∀ g : Z2.{u}, X.map (bz2Hom g) x = x }

/-- The pushforward functor `f_* : B(ℤ/2ℤ) ⥤ Set` taking fixed points. -/
@[expose] def fixedPointsFunctor : BZ2.{u} ⥤ Type u where
  obj X := FixedPoints X
  map {X Y} α := TypeCat.ofHom fun p ↦ ⟨α.app bz2Star p.1, fun g ↦ by
    have hnat := ConcreteCategory.congr_hom (α.naturality (bz2Hom g)) p.1
    change Y.map (bz2Hom g) (α.app bz2Star p.1) = α.app bz2Star p.1
    calc
      Y.map (bz2Hom g) (α.app bz2Star p.1) = α.app bz2Star (X.map (bz2Hom g) p.1) := hnat.symm
      _ = α.app bz2Star p.1 := congrArg (α.app bz2Star) (p.2 g)⟩
  map_id _ := by
    ext ⟨_, _⟩
    rfl
  map_comp _ _ := by
    ext ⟨_, _⟩
    rfl

/-- The adjunction `trivialActionFunctor ⊣ fixedPointsFunctor`. -/
@[expose] def bZ2Adjunction : trivialActionFunctor.{u} ⊣ fixedPointsFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S X ↦
        { toFun := fun α ↦ TypeCat.ofHom fun s ↦ show FixedPoints X from
            ⟨α.app bz2Star s, fun g ↦ by
              have hnat := ConcreteCategory.congr_hom (α.naturality (bz2Hom g)) s
              exact hnat.symm⟩
          invFun := fun φ ↦
            { app := fun x ↦
                match x with
                | op PUnit.unit => TypeCat.ofHom fun s ↦ (show FixedPoints X from φ s).1
              naturality := fun {x y} g ↦ by
                rcases x with ⟨⟨⟩⟩
                rcases y with ⟨⟨⟩⟩
                ext s
                exact ((show FixedPoints X from φ s).2 g.unop).symm }
          left_inv := fun α ↦ by
            ext x s
            rcases x with ⟨⟨⟩⟩
            rfl
          right_inv := fun φ ↦ by
            ext s
            rfl }
      homEquiv_naturality_left_symm := fun {S' S X} f φ ↦ by
        ext x s
        rcases x with ⟨⟨⟩⟩
        rfl
      homEquiv_naturality_right := fun {S X Y} α β ↦ by
        ext s
        rfl }

/-- `trivialActionFunctor` preserves all finite limits (since limits in functor categories are
computed pointwise). -/
theorem preservesFiniteLimits_trivialActionFunctor :
    PreservesFiniteLimits trivialActionFunctor.{u} := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  exact ⟨evaluationJointlyReflectsLimits (trivialActionFunctor.{u}.mapCone c) fun _ ↦ hc⟩

/-- The canonical geometric morphism `bZ2ToSet : B(ℤ/2ℤ) → Set` (`f^*` = trivial action,
`f_*` = fixed points). -/
@[expose] def bZ2ToSet : OrdinaryGeometricMorphism.{u} BZ2.{u} (Type u) where
  sourceTopos := isOrdinaryTopos_bZ2
  targetTopos := isOrdinaryTopos_type
  pushforward := fixedPointsFunctor
  inverseImage := trivialActionFunctor
  adjunction := bZ2Adjunction
  preservesFiniteLimits := preservesFiniteLimits_trivialActionFunctor

/-- `bZ2ToSet.inverseImage` (`trivialActionFunctor`) is fully faithful. -/
@[expose] def fullyFaithful_trivialActionFunctor :
    trivialActionFunctor.{u}.FullyFaithful where
  preimage {S T} α := α.app bz2Star
  map_preimage {S T} α := by
    ext x s
    rcases x with ⟨⟨⟩⟩
    rfl
  preimage_map {S T} f := rfl

theorem full_bZ2ToSet_inverseImage : bZ2ToSet.{u}.inverseImage.Full :=
  fullyFaithful_trivialActionFunctor.full

theorem faithful_bZ2ToSet_inverseImage : bZ2ToSet.{u}.inverseImage.Faithful :=
  fullyFaithful_trivialActionFunctor.faithful

/-- Predicate asserting that an object `X : BZ2` carries the trivial `ℤ/2ℤ`-action. -/
@[expose] def IsTrivialAction (X : BZ2.{u}) : Prop :=
  ∀ (g : Z2.{u}) (x : bz2Carrier X), X.map (bz2Hom g) x = x

/-- The full subcategory of `BZ2` spanned by sets with trivial `ℤ/2ℤ`-action. -/
abbrev trivialActionProperty : ObjectProperty BZ2.{u} :=
  IsTrivialAction

/-- Every object in the image of `trivialActionFunctor` has trivial action. -/
theorem isTrivialAction_trivialActionFunctor (S : Type u) :
    IsTrivialAction (trivialActionFunctor.{u}.obj S) :=
  fun _ _ ↦ rfl

/-- Conversely, every object `X : BZ2` with trivial action is canonically isomorphic to
`trivialActionFunctor.obj (bz2Carrier X)`. -/
@[expose] def isoTrivialActionOfIsTrivial {X : BZ2.{u}} (hX : IsTrivialAction X) :
    trivialActionFunctor.{u}.obj (bz2Carrier X) ≅ X :=
  NatIso.ofComponents
    (fun x ↦ match x with | op PUnit.unit => Iso.refl _)
    (fun {x y} g ↦ by
      rcases x with ⟨⟨⟩⟩
      rcases y with ⟨⟨⟩⟩
      ext a
      exact (hX g.unop a).symm)

/-- `trivialActionProperty` is stable under ALL `u`-small colimits in `BZ2`. -/
theorem isStableUnderSmallColimits_trivialActionProperty :
    IsStableUnderSmallColimitsOrdinary.{u} trivialActionProperty.{u} := by
  intro J _ D c hc hD g x
  have hEv : IsColimit (((evaluation (SingleObj Z2.{u})ᵒᵖ (Type u)).obj bz2Star).mapCocone c) :=
    isColimitOfPreserves ((evaluation (SingleObj Z2.{u})ᵒᵖ (Type u)).obj bz2Star) hc
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit hEv x
  have hnat := ConcreteCategory.congr_hom ((c.ι.app j).naturality (bz2Hom g)) y
  change c.pt.map (bz2Hom g) ((c.ι.app j).app bz2Star y) = (c.ι.app j).app bz2Star y
  calc
    c.pt.map (bz2Hom g) ((c.ι.app j).app bz2Star y)
      = (c.ι.app j).app bz2Star ((D.obj j).map (bz2Hom g) y) := hnat.symm
    _ = (c.ι.app j).app bz2Star y := congrArg ((c.ι.app j).app bz2Star) (hD j g y)

/-- `trivialActionProperty` is stable under ALL `u`-small limits in `BZ2`. -/
theorem isStableUnderSmallLimits_trivialActionProperty :
    IsStableUnderSmallLimitsOrdinary.{u} trivialActionProperty.{u} := by
  intro J _ D c hc hD g x
  have hEv : IsLimit (((evaluation (SingleObj Z2.{u})ᵒᵖ (Type u)).obj bz2Star).mapCone c) :=
    isLimitOfPreserves ((evaluation (SingleObj Z2.{u})ᵒᵖ (Type u)).obj bz2Star) hc
  let u₁ : PUnit.{u + 1} ⟶ c.pt.obj bz2Star := TypeCat.ofHom fun _ ↦ c.pt.map (bz2Hom g) x
  let u₂ : PUnit.{u + 1} ⟶ c.pt.obj bz2Star := TypeCat.ofHom fun _ ↦ x
  have heq : u₁ = u₂ := hEv.hom_ext fun j ↦ by
    ext _
    have hnat := ConcreteCategory.congr_hom ((c.π.app j).naturality (bz2Hom g)) x
    change (c.π.app j).app bz2Star (c.pt.map (bz2Hom g) x) = (c.π.app j).app bz2Star x
    exact hnat.trans (hD j g ((c.π.app j).app bz2Star x))
  exact ConcreteCategory.congr_hom heq PUnit.unit

/-- `trivialActionProperty` is stable under finite limits in `BZ2`. -/
theorem isStableUnderFiniteLimits_trivialActionProperty :
    IsStableUnderFiniteLimitsOrdinary trivialActionProperty.{u} :=
  isStableUnderSmallLimits_trivialActionProperty.isStableUnderFiniteLimits

/-- The algebraic image of `bZ2ToSet` coincides with `trivialActionProperty` (and hence with the
essential image of `trivialActionFunctor`). -/
theorem bZ2ToSet_imageObjects_eq_trivialActionProperty :
    bZ2ToSet.{u}.imageObjects = trivialActionProperty.{u} := by
  ext X
  constructor
  · intro hX
    exact hX trivialActionProperty isTrivialAction_trivialActionFunctor
      isStableUnderSmallColimits_trivialActionProperty
      isStableUnderFiniteLimits_trivialActionProperty
  · intro hX
    exact bZ2ToSet.isStableUnderSmallColimits_imageObjects.prop_of_iso
      (isoTrivialActionOfIsTrivial hX) (bZ2ToSet.imageObjects_inverseImage (bz2Carrier X))

/-! #### Underlying locales and `(-1)`-truncated (subterminal) objects -/

/-- The regular representation of `ℤ/2ℤ` (acting on itself by left multiplication), as an object
of `BZ2`. -/
@[expose] def regularRep : BZ2.{u} :=
  ofMulAction Z2.{u}

/-- The regular representation does NOT carry the trivial `ℤ/2ℤ`-action. -/
theorem not_isTrivialAction_regularRep : ¬ IsTrivialAction regularRep.{u} := by
  intro h
  have h1 := h z2Gen.{u} (1 : Z2.{u})
  change z2Gen.{u} * (1 : Z2.{u}) = 1 at h1
  rw [mul_one] at h1
  exact z2Gen_ne_one h1

/-- An object of `BZ2` is subterminal (`(-1)`-truncated) if and only if its underlying set is a
subsingleton. -/
theorem isSubterminal_bZ2_iff (X : BZ2.{u}) :
    IsSubterminal X ↔ Subsingleton (bz2Carrier X) := by
  constructor
  · intro hX
    refine ⟨fun x y ↦ ?_⟩
    let αx : yoneda.obj (SingleObj.star Z2.{u}) ⟶ X :=
      (yonedaEquiv (X := SingleObj.star Z2.{u}) (F := X)).symm x
    let αy : yoneda.obj (SingleObj.star Z2.{u}) ⟶ X :=
      (yonedaEquiv (X := SingleObj.star Z2.{u}) (F := X)).symm y
    have hα : αx = αy := hX αx αy
    exact (yonedaEquiv (X := SingleObj.star Z2.{u}) (F := X)).symm.injective hα
  · intro hSub A f g
    ext x a
    rcases x with ⟨⟨⟩⟩
    exact hSub.elim _ _

/-- An object of `Type u` is subterminal (`(-1)`-truncated) if and only if it is a subsingleton. -/
theorem isSubterminal_type_iff (S : Type u) : IsSubterminal S ↔ Subsingleton S := by
  constructor
  · intro hS
    refine ⟨fun x y ↦ ?_⟩
    exact ConcreteCategory.congr_hom
      (hS (A := PUnit.{u + 1}) (TypeCat.ofHom fun _ ↦ x) (TypeCat.ofHom fun _ ↦ y)) PUnit.unit
  · intro hSub A f g
    ext a
    exact hSub.elim _ _

/-- Every subterminal object of `BZ2` automatically carries the trivial `ℤ/2ℤ`-action. -/
theorem isTrivialAction_of_isSubterminal {X : BZ2.{u}} (hX : IsSubterminal X) :
    IsTrivialAction X := by
  have hSub := (isSubterminal_bZ2_iff X).1 hX
  intro g x
  exact hSub.elim _ _

/-- `bZ2ToSet.inverseImage` and `bZ2ToSet.pushforward` restrict to an equivalence of categories on
`(-1)`-truncated (subterminal) objects. -/
@[expose] def subterminalEquivalence_bZ2_type :
    (SubterminalProperty BZ2.{u}).FullSubcategory ≌
      (SubterminalProperty (Type u)).FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨bZ2ToSet.pushforward.obj X.obj, (isSubterminal_type_iff _).2
        ⟨fun (a b : FixedPoints X.obj) ↦
          Subtype.ext (((isSubterminal_bZ2_iff X.obj).1 X.property).elim a.1 b.1)⟩⟩
      map := fun {X Y} f ↦ ObjectProperty.homMk (bZ2ToSet.pushforward.map f.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun S ↦ ⟨bZ2ToSet.inverseImage.obj S.obj, (isSubterminal_bZ2_iff _).2
        ((isSubterminal_type_iff S.obj).1 S.property)⟩
      map := fun {S T} f ↦ ObjectProperty.homMk (bZ2ToSet.inverseImage.map f.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun X ↦
    ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun x ↦ match x with
        | op PUnit.unit =>
          { hom := TypeCat.ofHom fun a ↦ show FixedPoints X.obj from
              ⟨a, fun g ↦ isTrivialAction_of_isSubterminal X.property g a⟩
            inv := TypeCat.ofHom fun (p : FixedPoints X.obj) ↦ p.1
            hom_inv_id := rfl
            inv_hom_id := by ext ⟨_, _⟩; rfl })
      (fun {x y} g ↦ by
        rcases x with ⟨⟨⟩⟩
        rcases y with ⟨⟨⟩⟩
        ext a
        apply Subtype.ext
        exact isTrivialAction_of_isSubterminal X.property g.unop a)))
    (fun {X Y} f ↦ by
      ext1
      ext x a
      rcases x with ⟨⟨⟩⟩
      rfl)
  counitIso := NatIso.ofComponents (fun S ↦
    ObjectProperty.isoMk _
      { hom := TypeCat.ofHom fun (p : FixedPoints (trivialActionFunctor.obj S.obj)) ↦ p.1
        inv := TypeCat.ofHom fun s ↦ show FixedPoints (trivialActionFunctor.obj S.obj) from
          ⟨s, fun _ ↦ rfl⟩
        hom_inv_id := by ext ⟨_, _⟩; rfl
        inv_hom_id := rfl })
    (fun {S T} f ↦ by
      ext1
      ext ⟨_, _⟩
      rfl)
  functor_unitIso_comp := fun X ↦ rfl

/-- Helper: the trivial `ℤ/2ℤ`-set associated to a proposition `p : Prop` is subterminal. -/
theorem isSubterminal_trivialAction_prop (p : Prop) :
    IsSubterminal (trivialActionFunctor.{u}.obj (ULift.{u} (PLift p))) :=
  (isSubterminal_bZ2_iff _).2 (show Subsingleton (ULift.{u} (PLift p)) from inferInstance)

/-- The underlying locale `Subobject (⊤_ BZ2)` of `B(ℤ/2ℤ)` is order-isomorphic to the trivial
2-element locale `ULift Prop`. -/
@[expose] def subobjectTerminalOrderIso_bZ2_prop :
    Subobject (⊤_ BZ2.{u}) ≃o ULift.{u + 1} Prop where
  toFun s := ULift.up (Nonempty (bz2Carrier (s : BZ2.{u})))
  invFun p :=
    let A : BZ2.{u} := trivialActionFunctor.{u}.obj (ULift.{u} (PLift p.down))
    haveI : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal (isSubterminal_trivialAction_prop p.down)
    Subobject.mk (terminal.from A)
  left_inv s := by
    let P := Nonempty (bz2Carrier (s : BZ2.{u}))
    let A : BZ2.{u} := trivialActionFunctor.{u}.obj (ULift.{u} (PLift P))
    have : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal (isSubterminal_trivialAction_prop P)
    have hSub : Subsingleton (bz2Carrier (s : BZ2.{u})) :=
      (isSubterminal_bZ2_iff (s : BZ2.{u})).1 fun B f g ↦
        (cancel_mono s.arrow).1 (terminal.hom_ext _ _)
    let f₁ : (s : BZ2.{u}) ⟶ A :=
      { app := fun x ↦ match x with
          | op PUnit.unit => TypeCat.ofHom fun a ↦ ULift.up (PLift.up ⟨a⟩)
        naturality := fun {x y} g ↦ by rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; ext a; rfl }
    let f₂ : A ⟶ (s : BZ2.{u}) :=
      { app := fun x ↦ match x with
          | op PUnit.unit => TypeCat.ofHom fun p ↦ Classical.choice p.down.down
        naturality := fun {x y} g ↦ by
          rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; ext p
          exact hSub.elim _ _ }
    change Subobject.mk (terminal.from A) = s
    apply le_antisymm
    · conv_rhs => rw [← Subobject.mk_arrow s]
      exact Subobject.mk_le_mk_of_comm f₂ (terminal.hom_ext _ _)
    · conv_lhs => rw [← Subobject.mk_arrow s]
      exact Subobject.mk_le_mk_of_comm f₁ (terminal.hom_ext _ _)
  right_inv p := by
    let A : BZ2.{u} := trivialActionFunctor.{u}.obj (ULift.{u} (PLift p.down))
    have : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal (isSubterminal_trivialAction_prop p.down)
    apply ULift.ext
    apply propext
    change Nonempty (bz2Carrier (Subobject.mk (terminal.from A) : BZ2.{u})) ↔ p.down
    let i := Subobject.underlyingIso (terminal.from A)
    constructor
    · rintro ⟨a⟩
      exact (i.hom.app bz2Star a).down.down
    · intro hp
      exact ⟨i.inv.app bz2Star (ULift.up (PLift.up hp))⟩
  map_rel_iff' := by
    intro s t
    change (Nonempty (bz2Carrier (s : BZ2.{u})) → Nonempty (bz2Carrier (t : BZ2.{u}))) ↔ s ≤ t
    constructor
    · intro h
      have hSub : Subsingleton (bz2Carrier (t : BZ2.{u})) :=
        (isSubterminal_bZ2_iff (t : BZ2.{u})).1 fun B f g ↦
          (cancel_mono t.arrow).1 (terminal.hom_ext _ _)
      refine Subobject.le_of_comm
        { app := fun x ↦ match x with
            | op PUnit.unit => TypeCat.ofHom fun a ↦ Classical.choice (h ⟨a⟩)
          naturality := fun {x y} g ↦ by
            rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; ext a
            exact hSub.elim _ _ }
        (terminal.hom_ext _ _)
    · rintro h ⟨a⟩
      exact ⟨(Subobject.ofLE s t h).app bz2Star a⟩

/-- The underlying locale `Subobject (⊤_ (Type u))` of `Set` is order-isomorphic to the trivial
2-element locale `ULift Prop`. -/
@[expose] def subobjectTerminalOrderIso_type_prop :
    Subobject (⊤_ (Type u)) ≃o ULift.{u + 1} Prop where
  toFun s := ULift.up (Nonempty (s : Type u))
  invFun p :=
    let A : Type u := ULift.{u} (PLift p.down)
    haveI : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal ((isSubterminal_type_iff A).2 inferInstance)
    Subobject.mk (terminal.from A)
  left_inv s := by
    let P := Nonempty (s : Type u)
    let A : Type u := ULift.{u} (PLift P)
    have : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal ((isSubterminal_type_iff A).2 inferInstance)
    let f₁ : (s : Type u) ⟶ A := TypeCat.ofHom fun a ↦ ULift.up (PLift.up ⟨a⟩)
    let f₂ : A ⟶ (s : Type u) := TypeCat.ofHom fun p ↦ Classical.choice p.down.down
    change Subobject.mk (terminal.from A) = s
    apply le_antisymm
    · conv_rhs => rw [← Subobject.mk_arrow s]
      exact Subobject.mk_le_mk_of_comm f₂ (terminal.hom_ext _ _)
    · conv_lhs => rw [← Subobject.mk_arrow s]
      exact Subobject.mk_le_mk_of_comm f₁ (terminal.hom_ext _ _)
  right_inv p := by
    let A : Type u := ULift.{u} (PLift p.down)
    have : Mono (terminal.from A) :=
      mono_terminal_from_of_isSubterminal ((isSubterminal_type_iff A).2 inferInstance)
    apply ULift.ext
    apply propext
    change Nonempty (Subobject.mk (terminal.from A) : Type u) ↔ p.down
    let i := Subobject.underlyingIso (terminal.from A)
    constructor
    · rintro ⟨a⟩
      exact (i.hom a).down.down
    · intro hp
      exact ⟨i.inv (ULift.up (PLift.up hp))⟩
  map_rel_iff' := by
    intro s t
    change (Nonempty (s : Type u) → Nonempty (t : Type u)) ↔ s ≤ t
    constructor
    · intro h
      refine Subobject.le_of_comm
        (TypeCat.ofHom fun a ↦ Classical.choice (h ⟨a⟩))
        (terminal.hom_ext _ _)
    · rintro h ⟨a⟩
      exact ⟨Subobject.ofLE s t h a⟩

/-- The underlying locales of `B(ℤ/2ℤ)` and `Set` are order-isomorphic. -/
@[expose] def subobjectTerminalOrderIso_bZ2_type :
    Subobject (⊤_ BZ2.{u}) ≃o Subobject (⊤_ (Type u)) :=
  subobjectTerminalOrderIso_bZ2_prop.trans subobjectTerminalOrderIso_type_prop.symm

/-- `ULift Prop` is a locale in any universe (HTT Definition 6.4.2.3). -/
theorem isLocale_ulift_prop : IsLocale (ULift.{u} Prop) := by
  refine ⟨fun s ↦ ⟨ULift.up (∃ x ∈ s, x.down), ?_, ?_⟩, ?_⟩
  · rintro ⟨p⟩ hp hp'
    exact ⟨⟨p⟩, hp, hp'⟩
  · rintro ⟨q⟩ hq ⟨⟨p⟩, hp, hp'⟩
    exact hq hp hp'
  · intro s ⟨v⟩ ⟨u⟩ ⟨m⟩ hu hm
    have hu_iff : u ↔ ∃ x ∈ s, x.down := by
      constructor
      · intro hu'
        have hle : ULift.up u ≤ ULift.up (∃ x ∈ s, x.down) :=
          hu.2 fun ⟨p⟩ hp hp' ↦ ⟨⟨p⟩, hp, hp'⟩
        exact hle hu'
      · rintro ⟨⟨p⟩, hp, hp'⟩
        exact hu.1 hp hp'
    have hm_iff : m ↔ u ∧ v := by
      constructor
      · intro hm'
        exact ⟨hm.1 (by simp) hm', hm.1 (by simp) hm'⟩
      · rintro ⟨hu', hv'⟩
        have hle : ULift.up (u ∧ v) ≤ ULift.up m :=
          hm.2 fun ⟨w⟩ hw hw' ↦ by
            rcases Set.mem_insert_iff.1 hw with hwu | hwv
            · exact (congrArg ULift.down hwu).symm ▸ hw'.1
            · exact (congrArg ULift.down (Set.mem_singleton_iff.1 hwv)).symm ▸ hw'.2
        exact hle ⟨hu', hv'⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨w⟩ ⟨⟨x⟩, hx, hglb⟩ hw'
      exact hm_iff.2 ⟨hu_iff.2 ⟨⟨x⟩, hx, hglb.1 (by simp) hw'⟩, hglb.1 (by simp) hw'⟩
    · rintro ⟨q⟩ hq hm'
      obtain ⟨hu', hv'⟩ := hm_iff.1 hm'
      obtain ⟨⟨x⟩, hx, hx'⟩ := hu_iff.1 hu'
      have hglb : IsGLB ({ULift.up x, ULift.up v} : Set (ULift.{u} Prop)) (ULift.up (x ∧ v)) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨w⟩ hw hxv
          rcases Set.mem_insert_iff.1 hw with hwx | hwv
          · exact (congrArg ULift.down hwx).symm ▸ hxv.1
          · exact (congrArg ULift.down (Set.mem_singleton_iff.1 hwv)).symm ▸ hxv.2
        · rintro ⟨w⟩ hw hw'
          exact ⟨hw (by simp) hw', hw (by simp) hw'⟩
      exact hq ⟨⟨x⟩, hx, hglb⟩ ⟨hx', hv'⟩

/-- The underlying locale of `B(ℤ/2ℤ)` is a locale (HTT Definition 6.4.2.3). -/
theorem isLocale_subobjectTerminal_bZ2 : IsLocale (Subobject (⊤_ BZ2.{u})) :=
  IsLocale.of_orderIso subobjectTerminalOrderIso_bZ2_prop.symm isLocale_ulift_prop

/-- The underlying locale of `Set` is a locale (HTT Definition 6.4.2.3). -/
theorem isLocale_subobjectTerminal_type : IsLocale (Subobject (⊤_ (Type u))) :=
  IsLocale.of_orderIso subobjectTerminalOrderIso_type_prop.symm isLocale_ulift_prop

/-- At the ∞-categorical presheaf level as well, the sieve locale `InfinitySieve (nerve (SingleObj Z2))`
of the ∞-topos `𝒫(B(ℤ/2ℤ))` is order-isomorphic to the trivial 2-element locale `Prop`. -/
@[expose] def infinitySieveBZ2OrderIsoProp :
    InfinitySieve (nerve (SingleObj Z2.{u})) ≃o Prop where
  toFun S := S.obj (HomotopyCategory.mk (nerveEquiv.symm (SingleObj.star Z2.{u})))
  invFun p :=
    { obj := fun _ ↦ p
      closed := fun {_ _} _ hp ↦ hp }
  left_inv S := by
    apply InfinitySieve.ext
    intro x
    have hx : x = HomotopyCategory.mk (nerveEquiv.symm (SingleObj.star Z2.{u})) := by
      induction x using HomotopyCategory.rec with | mk v => ?_
      congr 1
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    subst hx
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro S T
    constructor
    · intro h x hx
      have hx' : x = HomotopyCategory.mk (nerveEquiv.symm (SingleObj.star Z2.{u})) := by
        induction x using HomotopyCategory.rec with | mk v => ?_
        congr 1
        apply nerveEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      subst hx'
      exact h hx
    · intro h
      exact h _

/-! #### Non-algebraicity and failure of equivalence for `bZ2ToSet` -/

/-- The regular representation `ℤ/2ℤ` does NOT belong to the algebraic image of `bZ2ToSet`. -/
theorem not_mem_imageObjects_regularRep :
    ¬ bZ2ToSet.{u}.imageObjects regularRep.{u} :=
  (OrdinaryGeometricMorphism.not_isAlgebraic_of_stable_witness
    isTrivialAction_trivialActionFunctor
    isStableUnderSmallColimits_trivialActionProperty
    isStableUnderFiniteLimits_trivialActionProperty
    not_isTrivialAction_regularRep).1

/-- The canonical geometric morphism `bZ2ToSet : B(ℤ/2ℤ) → Set` is NOT algebraic. -/
theorem not_isAlgebraic_bZ2ToSet : ¬ bZ2ToSet.{u}.IsAlgebraic :=
  (OrdinaryGeometricMorphism.not_isAlgebraic_of_stable_witness
    isTrivialAction_trivialActionFunctor
    isStableUnderSmallColimits_trivialActionProperty
    isStableUnderFiniteLimits_trivialActionProperty
    not_isTrivialAction_regularRep).2

/-- Even closing `bZ2ToSet.inverseImage` under ALL `u`-small colimits AND ALL `u`-small limits
never reaches `regularRep`. -/
theorem not_mem_allSmallLimitsColimitsClosure_regularRep :
    ¬ (∀ P : ObjectProperty BZ2.{u},
        (∀ S : Type u, P (bZ2ToSet.{u}.inverseImage.obj S)) →
        IsStableUnderSmallColimitsOrdinary.{u} P →
        IsStableUnderSmallLimitsOrdinary.{u} P →
        P regularRep.{u}) :=
  fun h ↦ not_isTrivialAction_regularRep
    (h trivialActionProperty isTrivialAction_trivialActionFunctor
      isStableUnderSmallColimits_trivialActionProperty
      isStableUnderSmallLimits_trivialActionProperty)

/-- `bZ2ToSet.inverseImage` is NOT essentially surjective. -/
theorem not_essSurj_bZ2ToSet_inverseImage : ¬ bZ2ToSet.{u}.inverseImage.EssSurj :=
  fun h ↦ not_isAlgebraic_bZ2ToSet (OrdinaryGeometricMorphism.isAlgebraic_of_essSurj h)

/-- `bZ2ToSet.inverseImage` is NOT an equivalence of categories. -/
theorem not_isEquivalence_bZ2ToSet_inverseImage :
    ¬ bZ2ToSet.{u}.inverseImage.IsEquivalence :=
  fun h ↦ not_essSurj_bZ2ToSet_inverseImage h.essSurj

/-- `bZ2ToSet.pushforward` is NOT an equivalence of categories. -/
theorem not_isEquivalence_bZ2ToSet_pushforward :
    ¬ bZ2ToSet.{u}.pushforward.IsEquivalence := by
  intro h
  have hIso : bZ2ToSet.{u}.inverseImage ≅ bZ2ToSet.{u}.pushforward.inv :=
    bZ2ToSet.{u}.adjunction.leftAdjointUniq bZ2ToSet.{u}.pushforward.asEquivalence.symm.toAdjunction
  have : bZ2ToSet.{u}.inverseImage.IsEquivalence :=
    Functor.isEquivalence_of_iso hIso.symm
  exact not_isEquivalence_bZ2ToSet_inverseImage this

/-- **Unconditional `k = 1` failure theorem (HTT Remark 6.3.6.9).**
The canonical geometric morphism `bZ2ToSet : B(ℤ/2ℤ) → Set` between ordinary Grothendieck `1`-topoi
has fully faithful inverse image and induces an equivalence on `(-1)`-truncated (subterminal)
objects as well as an order isomorphism on underlying locales (both isomorphic to the trivial
2-element locale `ULift Prop`), yet is neither an equivalence nor algebraic (witnessed by the
regular representation `regularRep`). -/
theorem k_eq_one_failure_bZ2ToSet :
    bZ2ToSet.{u}.inverseImage.Full ∧
    bZ2ToSet.{u}.inverseImage.Faithful ∧
    Nonempty ((SubterminalProperty BZ2.{u}).FullSubcategory ≌
      (SubterminalProperty (Type u)).FullSubcategory) ∧
    Nonempty (Subobject (⊤_ BZ2.{u}) ≃o Subobject (⊤_ (Type u))) ∧
    ¬ bZ2ToSet.{u}.IsAlgebraic ∧
    ¬ bZ2ToSet.{u}.inverseImage.EssSurj :=
  ⟨full_bZ2ToSet_inverseImage,
   faithful_bZ2ToSet_inverseImage,
   ⟨subterminalEquivalence_bZ2_type⟩,
   ⟨subobjectTerminalOrderIso_bZ2_type⟩,
   not_isAlgebraic_bZ2ToSet,
   not_essSurj_bZ2ToSet_inverseImage⟩

end BZ2Counterexample

end

end HigherToposTheory.LocalicAlgebraicComparison
