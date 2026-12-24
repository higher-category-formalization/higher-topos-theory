module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.SliceMappingSpaces
public import HigherToposTheory.Chapter6.SpacesDescent
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Representable sheaves on `LTop^op` and universal colimit legs

This module formalizes core quasicategorical content for
[HTT Example 6.3.5.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646) and
[HTT Remark 6.3.5.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 628 and 630), scoped cleanly inside
`HigherToposTheory.RepresentableToposSheaves` without modifying shared foundations.

Because the global ∞-category `LTop`, the sheaf ∞-topos `Shv̂(LTop^op)`, Proposition 6.3.5.14,
and Theorem 6.1.3.9 are not yet mounted globally on `origin/main`, both results are formalized
directly on the Book's simplicial-set models (`SSet`, `spaces`, `printedYonedaMap`,
`IsLimitDiagram`, `IsColimitDiagram`, `IsCartesianTransformation`, `IsInfinityTopos`,
`inverseImageCore`) over explicit site and base-change interfaces, together with unconditional
specializations on `origin/main` (including unconditional pushout descent in `spaces.{u}` from
`htt61314_original`).

## Main declarations

### Part 1: Small limit preservation, opposite duality, and representable sheaves (HTT 6.3.5.19–6.3.5.20)
- `PreservesSmallLimits`: preservation of `u`-small limit diagrams (`IsLimitDiagram`).
- `preservesSmallLimits_oppositeFunctor_iff`: a functor `χ : A ⟶ B.op` preserves `u`-small
  colimits if and only if its opposite `oppositeFunctor χ : A.op ⟶ B` preserves `u`-small limits.
- `corepresentableFunctor`: the functor `e_x : L↑ ⟶ spaces.{v}` corepresented by an object `x`
  of a quasicategory `L : SSet.{v}`, built directly from the Book's `printedYonedaMap L`.
- `isLimitDiagram_corepresentableFunctor`, `preservesSmallLimits_corepresentableFunctor`:
  `corepresentableFunctor L x` preserves all limit diagrams (via `isLimitDiagram_printedYoneda_evaluation`).
- `corepresentableFunctor_areHomotopic_of_isIso`: equivalent objects of `L` corepresent homotopic
  functors `L↑ ⟶ spaces.{v}`.
- `nonempty_corepresentableFunctor_self`: the value `e_x(x)` is always nonempty (contains the
  identity morphism of `x`), yielding an obstruction to representability of empty-valued functors.
- `ToposSliceSite`, `ToposSliceSite.IsSheaf`, `ToposSliceSite.sheafSubcomplex`,
  `ToposSliceSite.IsRepresentableSheaf`: the sheaf condition of Notation 6.3.5.19 and
  representability of Example 6.3.5.20 on an abstract `LTop` / slice-functor site.
- `ToposSliceSite.isSheaf_corepresentableFunctor`, `ToposSliceSite.isRepresentableSheaf_corepresentableFunctor`:
  **HTT Example 6.3.5.20** — whenever the slice functors `χ_Y : Y ⟶ L↑.op` preserve `u`-small
  colimits (Proposition 6.3.5.14), every corepresentable functor `e_x` is a sheaf and hence a
  representable sheaf; representability is invariant under equivalence (`AreHomotopic`).
- `isInverseImageFunctor_id`, `inverseImageCoreId`,
  `inverseImageCoreRestriction_categoricalEquivalences_of_equivalence`: direct bridge to the
  Book's `IsInfinityTopos` / `inverseImageCore` mapping-space model for `e_X(Y)`.

### Part 2: Universal morphisms and colimit legs via colimit descent (HTT 6.3.5.22–6.3.5.24)
- `rightConeLegEdge`, `colimitLeg`: the canonical edge `p(v) ⟶ colim p` in a right cone `K▷`.
- `HasColimitDescentOfShape`, `HasSmallColimitDescent`: the colimit-descent property of
  HTT Theorem 6.1.3.9(4), together with its biconditional equivalence under universal colimits
  (`hasColimitDescentOfShape_iff_biconditional`).
- `hasColimitDescentOfShape_horn20_spaces`: **unconditional** pushout descent
  `HasColimitDescentOfShape Λ[2, 0] spaces.{u}`, proved directly from HTT Lemma 6.1.3.14
  (`htt61314_original`).
- `BaseChangeTransformation`, `IsUniversalAt`, `IsUniversal`: universality of a morphism
  `α : Δ[1] ⟶ E` with respect to base-change comparison transformations `θ : E ⟶ Fun(Δ¹, D)`
  (Definition 6.3.5.22), plus equivalence and composition stability (Remark 6.3.5.23).
- `isCartesianTransformation_comp_iff_forall_isUniversalAt`: a diagram `p : K ⟶ E` has universal
  transition edges if and only if `p ≫ θ.comparison` is a Cartesian transformation.
- `isCartesianTransformation_cone_of_universalEdges`, `isUniversalAt_colimitLeg`,
  `isUniversal_colimitLeg`: **HTT Remark 6.3.5.24** — if every edge of `K` maps to a universal
  morphism under a colimit diagram `p : K▷ ⟶ E`, then the cone transformation is Cartesian and
  every colimit leg `colimitLeg p v` is universal.
- `isUniversalAt_colimitLeg_horn20_spaces`: unconditional pushout specialization in `spaces.{u}`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    quasicategory_ulift_iff
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.RepresentableToposSheaves

noncomputable section

/-! ### Part 1: Small limit preservation and opposite duality -/

/-- Preservation of limit diagrams indexed by simplicial sets with `u`-small sets of simplices. -/
@[expose] def PreservesSmallLimits {B C : SSet.{v}} (F : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ F)

theorem PreservesSmallLimits.id (B : SSet.{v}) :
    PreservesSmallLimits.{u} (𝟙 B) := by
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.comp_id q)).mpr hq

theorem PreservesSmallLimits.comp {A B C : SSet.{v}} {F : A ⟶ B} {G : B ⟶ C}
    (hF : PreservesSmallLimits.{u} F) (hG : PreservesSmallLimits.{u} G) :
    PreservesSmallLimits.{u} (F ≫ G) := by
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.assoc q F G)).mp (hG (q ≫ F) (hF q hq))

theorem PreservesSmallLimits.iff_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {F G : B ⟶ C} (h : AreHomotopic F G) :
    PreservesSmallLimits.{u} F ↔ PreservesSmallLimits.{u} G := by
  constructor
  · intro hF K _ q hq
    exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hF q hq)
  · intro hG K _ q hq
    exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 (hG q hq)

theorem PreservesSmallLimits.of_categoricalEquivalences {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {F : B ⟶ C} (hF : SSet.categoricalEquivalences F) :
    PreservesSmallLimits.{u} F := by
  intro K _ q hq
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq

/-- Taking the simplicial opposite preserves `u`-smallness of each simplex set. -/
theorem small_op_of_small {K : SSet.{v}} [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun d ↦
  small_of_injective (f := fun x : K.op.obj d ↦ SSet.opObjEquiv x)
    (fun _ _ h ↦ SSet.opObjEquiv.injective h)

/-- The opposite functor `A.op ⟶ B` induced by a functor `χ : A ⟶ B.op`. -/
@[expose] def oppositeFunctor {A B : SSet.{v}} (χ : A ⟶ B.op) : A.op ⟶ B :=
  SSet.opFunctor.map χ ≫ (SSet.opFunctorCompOpFunctorIso.app B).hom

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_comp_iso_iff {K X Y : SSet.{v}}
    (e : X ≅ Y) (q : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram (q ≫ e.hom) ↔ IsLimitDiagram q := by
  let p : K ⟶ X := simplicialLeftConeDiagram.app K ≫ q
  let p' : K ⟶ Y := simplicialLeftConeDiagram.app K ≫ (q ≫ e.hom)
  have hp' : p ≫ e.hom = p' := Category.assoc _ _ _
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let c' := (simplicialOvercategoryVertexEquiv p').symm ⟨q ≫ e.hom, rfl⟩
  let uIso : Under.mk p ≅ Under.mk p' := Under.isoMk e hp'
  let mid : LeanFormalizations.Quasicategories.leftJoinExtensions p ≅
      LeanFormalizations.Quasicategories.leftJoinExtensions p' :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).mapIso uIso
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    simplicialOvercategoryIsoShared p ≪≫ mid ≪≫ (simplicialOvercategoryIsoShared p').symm
  have hApp : iso.hom.app (op ⦋0⦌) c = c' := by
    have hInj : Function.Injective ((simplicialOvercategoryIsoShared p').hom.app (op ⦋0⦌)) := by
      intro x y hxy
      have h := congrArg ((simplicialOvercategoryIsoShared p').inv.app (op ⦋0⦌)) hxy
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id,
        NatTrans.id_app, ConcreteCategory.id_apply] using h
    apply hInj
    change (simplicialOvercategoryIsoShared p').hom.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared p').inv.app (op ⦋0⦌) _) = _
    have hid := ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryIsoShared p').inv_hom_id (op ⦋0⦌))
      (mid.hom.app (op ⦋0⦌) ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c))
    change (simplicialOvercategoryIsoShared p').hom.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared p').inv.app (op ⦋0⦌) _) = _ at hid
    refine hid.trans ?_
    apply Under.UnderMorphism.ext
    change ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c).right ≫ e.hom =
      ((simplicialOvercategoryIsoShared p').hom.app (op ⦋0⦌) c').right
    have hshare {A : SSet.{v}} (a : K ⟶ A) (x : (simplicialOvercategory a) _⦋0⦌) :
        ((simplicialOvercategoryIsoShared a).hom.app (op ⦋0⦌) x).right =
          (simplicialOvercategoryVertexEquiv a x).val := by
      let P := (Δ[0] : SSet.{v})
      let f : P ⟶ simplicialOvercategory a := SSet.yonedaEquiv.symm x
      let eqv := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
        P (Under.mk a)
      let g := f ≫ (simplicialOvercategoryIsoShared a).hom
      have h := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right
        (eqv.symm g) (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
      change ((eqv (eqv.symm g)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))).right = _ at h
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp] at h
      have hx : f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)) = x := SSet.yonedaEquiv.apply_symm_apply x
      change ((simplicialOvercategoryIsoShared a).hom.app (op ⦋0⦌)
        (f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)))).right = _ at h
      rw [hx] at h
      rw [simplicialOvercategoryVertexEquiv_apply_val]
      exact h.trans (simplicialOvercategoryIsoShared_homEquiv a f)
    rw [hshare p c, hshare p' c']
    dsimp only [c, c']
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory p') c' ↔
    LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory p) c
  rw [← hApp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso iso⟩
  have h' := h.map_iso iso.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) c
  change iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) c) = c at he
  rwa [Iso.symm_hom, he] at h'

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_iff_isLimitDiagram_oppositeCocone {K X : SSet.{v}}
    (q : simplicialRightCone K ⟶ X) :
    IsColimitDiagram q ↔ IsLimitDiagram (oppositeCoconeDiagram q) := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have h1 : IsColimitDiagram q ↔ IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  rw [h1, isInfinityColimit_iff_isInfinityLimit_opposite p c,
    isInfinityLimit_iff_isLimitDiagram, simplicialUndercategoryOpIso_coneDiagram]
  dsimp only [c]
  rw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_comp_iso_iff {K X Y : SSet.{v}}
    (e : X ≅ Y) (q : simplicialRightCone K ⟶ X) :
    IsColimitDiagram (q ≫ e.hom) ↔ IsColimitDiagram q := by
  rw [isColimitDiagram_iff_isLimitDiagram_oppositeCocone,
    isColimitDiagram_iff_isLimitDiagram_oppositeCocone,
    oppositeCoconeDiagram_postcomp]
  exact isLimitDiagram_comp_iso_iff (SSet.opFunctor.mapIso e) (oppositeCoconeDiagram q)

set_option backward.isDefEq.respectTransparency false in
/-- **Opposite duality for small limits and colimits.**
A functor `χ : A ⟶ B.op` preserves `u`-small colimits if and only if its opposite
`oppositeFunctor χ : A.op ⟶ B` preserves `u`-small limits. -/
theorem preservesSmallLimits_oppositeFunctor_iff {A B : SSet.{v}} (χ : A ⟶ B.op) :
    PreservesSmallLimits.{u} (oppositeFunctor χ) ↔
      PresheafAmbient.PreservesSmallColimits.{u} χ := by
  constructor
  · intro hLim K _ q hq
    let : FunctorToTypes.Small.{u} K.op := small_op_of_small (K := K)
    have hOpp : IsLimitDiagram (oppositeCoconeDiagram q) :=
      (isColimitDiagram_iff_isLimitDiagram_oppositeCocone q).1 hq
    have hImage : IsLimitDiagram (oppositeCoconeDiagram q ≫ oppositeFunctor χ) :=
      hLim (K := K.op) (oppositeCoconeDiagram q) hOpp
    have hEq : oppositeCoconeDiagram q ≫ oppositeFunctor χ =
        oppositeCoconeDiagram (q ≫ χ) ≫ (SSet.opFunctorCompOpFunctorIso.app B).hom := by
      rw [oppositeFunctor, ← Category.assoc, oppositeCoconeDiagram_postcomp]
    rw [hEq, isLimitDiagram_comp_iso_iff] at hImage
    exact (isColimitDiagram_iff_isLimitDiagram_oppositeCocone (q ≫ χ)).2 hImage
  · intro hColim K _ q hq
    let : FunctorToTypes.Small.{u} K.op := small_op_of_small (K := K)
    have hOpp : IsColimitDiagram (oppositeLimitConeDiagram q) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
    have hInA : IsColimitDiagram (oppositeLimitConeDiagram q ≫
        (SSet.opFunctorCompOpFunctorIso.app A).hom) :=
      (isColimitDiagram_comp_iso_iff (SSet.opFunctorCompOpFunctorIso.app A) _).2 hOpp
    have hImage : IsColimitDiagram ((oppositeLimitConeDiagram q ≫
        (SSet.opFunctorCompOpFunctorIso.app A).hom) ≫ χ) :=
      hColim (K := K.op) _ hInA
    have hNat : SSet.opFunctor.map (SSet.opFunctor.map χ) ≫
        (SSet.opFunctorCompOpFunctorIso.app B.op).hom =
        (SSet.opFunctorCompOpFunctorIso.app A).hom ≫ χ :=
      (SSet.opFunctorCompOpFunctorIso.hom.naturality χ).symm
    have hEq : oppositeLimitConeDiagram (q ≫ oppositeFunctor χ) =
        ((oppositeLimitConeDiagram q ≫ (SSet.opFunctorCompOpFunctorIso.app A).hom) ≫ χ) ≫
          ((SSet.opFunctorCompOpFunctorIso.app B.op).inv ≫
          SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app B).hom) := by
      unfold oppositeLimitConeDiagram oppositeFunctor
      rw [Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (SSet.opFunctorCompOpFunctorIso.app A).hom χ _,
        ← hNat, Category.assoc, Iso.hom_inv_id_assoc]
    have hIso : IsIso ((SSet.opFunctorCompOpFunctorIso.app B.op).inv ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app B).hom) := inferInstance
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, hEq]
    exact (isColimitDiagram_comp_iso_iff (asIso _) _).2 hImage

/-! ### Part 2: Corepresentable functors and representable sheaves (HTT 6.3.5.19–6.3.5.20) -/

/-- The corepresentable functor `e_x : L↑ ⟶ spaces.{v}` represented by an object `x` of `L`
(i.e. `Map_L(x, -)`), built directly from the Book's two-variable Yoneda map `printedYonedaMap L`. -/
@[expose] def corepresentableFunctor (L : SSet.{v}) (x : L _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).obj L ⟶ spaces.{v} :=
  curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} L.op L ≫ printedYonedaMap L) ≫
    evalAtVertex (ULift.up (opObjEquiv.symm x)) spaces.{v}

/-- A corepresentable functor preserves every limit diagram in `L↑`
(direct consequence of HTT Proposition 5.1.3.2 via `isLimitDiagram_printedYoneda_evaluation`). -/
theorem isLimitDiagram_corepresentableFunctor {L : SSet.{v}} [L.Quasicategory]
    (x : L _⦋0⦌) {K : SSet.{v + 1}}
    (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{v + 1, v}).obj L)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ corepresentableFunctor L x) := by
  have h := isLimitDiagram_printedYoneda_evaluation q hq (ULift.up (opObjEquiv.symm x))
  exact (congrArg IsLimitDiagram (Category.assoc q _ _)).mp h

/-- Every corepresentable functor `e_x : L↑ ⟶ spaces.{v}` preserves `u`-small limits. -/
theorem preservesSmallLimits_corepresentableFunctor {L : SSet.{v}} [L.Quasicategory]
    (x : L _⦋0⦌) :
    PreservesSmallLimits.{u} (corepresentableFunctor L x) :=
  fun q hq ↦ isLimitDiagram_corepresentableFunctor x q hq

/-- The contravariant Yoneda embedding `L↑.op ⟶ Fun(L↑, spaces.{v})` sending `x` to `e_x`. -/
@[expose] def corepresentableEmbedding (L : SSet.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj L.op ⟶
      (ihom ((SSet.uliftFunctor.{v + 1, v}).obj L)).obj spaces.{v} :=
  curry ((β_ ((SSet.uliftFunctor.{v + 1, v}).obj L)
      ((SSet.uliftFunctor.{v + 1, v}).obj L.op)).hom ≫
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} L.op L ≫ printedYonedaMap L)

set_option backward.isDefEq.respectTransparency false in
theorem corepresentableEmbedding_app_vertex (L : SSet.{v}) (x : L _⦋0⦌) :
    (corepresentableEmbedding L).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x)) =
      functionSpaceVertexEquiv ((SSet.uliftFunctor.{v + 1, v}).obj L) spaces.{v}
        (corepresentableFunctor L x) := by
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  let L' := (SSet.uliftFunctor.{v + 1, v}).obj L
  let Lop := (SSet.uliftFunctor.{v + 1, v}).obj L.op
  let M : Lop ⊗ L' ⟶ spaces.{v} :=
    Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} L.op L ≫ printedYonedaMap L
  let pt : Lop _⦋0⦌ := ULift.up (opObjEquiv.symm x)
  have h1 : (functionSpaceVertexEquiv L' spaces.{v}).symm
      ((corepresentableEmbedding L).app (op ⦋0⦌) pt) =
      lift (𝟙 L') (SSet.const pt) ≫ uncurry (corepresentableEmbedding L) := by
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv L' spaces.{v}).surjective
      ((corepresentableEmbedding L).app (op ⦋0⦌) pt)
    rw [← hF, Equiv.symm_apply_apply]
    have hv : SSet.yonedaEquiv.symm pt ≫ corepresentableEmbedding L =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv L' spaces.{v} F) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
    have hs : lift (𝟙 L') (SSet.const pt) =
        lift (𝟙 L') (stdSimplex.isTerminalObj₀.from L') ≫ L' ◁ SSet.yonedaEquiv.symm pt := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro s
        have hpt : (stdSimplex.isTerminalObj₀.from L').app d s =
            (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v + 1}))) : L' ⟶ Δ[0]).app d s :=
          congrArg (fun m : L' ⟶ Δ[0] ↦ m.app d s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        change (SSet.const pt : L' ⟶ Lop).app d s =
          (SSet.yonedaEquiv.symm pt).app d ((stdSimplex.isTerminalObj₀.from L').app d s)
        rw [hpt]
        have hc : (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v + 1}))) : L' ⟶ Δ[0]) ≫
            SSet.yonedaEquiv.symm pt = SSet.const pt := by
          rw [SSet.const_comp]
          congr 1
          exact SSet.yonedaEquiv.apply_symm_apply pt
        exact (congrArg (fun m : L' ⟶ Lop ↦ m.app d s) hc).symm
    rw [hs, Category.assoc, ← uncurry_natural_left, hv,
      uncurry_functionSpaceVertex, lift_fst_assoc, Category.id_comp]
  rw [h1, corepresentableEmbedding, uncurry_curry]
  change lift (𝟙 L') (SSet.const pt) ≫ (β_ L' Lop).hom ≫ M =
    curry M ≫ evalAtVertex pt spaces.{v}
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  have hbraid : lift (𝟙 L') (SSet.const pt) ≫ (β_ L' Lop).hom = lift (SSet.const pt) (𝟙 L') := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hbraid]

private def uliftEdge {A : SSet.{v}} {a b : A _⦋0⦌} (e : A.Edge a b) :
    ((SSet.uliftFunctor.{v + 1, v}).obj A).Edge (ULift.up a) (ULift.up b) :=
  SSet.Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

private def uliftCompStruct {A : SSet.{v}} {a b c : A _⦋0⦌}
    {f : A.Edge a b} {g : A.Edge b c} {h : A.Edge a c}
    (t : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (uliftEdge f) (uliftEdge g) (uliftEdge h) :=
  SSet.Edge.CompStruct.mk (ULift.up t.simplex)
    (congrArg ULift.up t.d₂) (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁)

private def uliftInvStruct {A : SSet.{v}} {a b : A _⦋0⦌} {e : A.Edge a b}
    (inv : e.InvStruct) : (uliftEdge e).InvStruct where
  inv := uliftEdge inv.inv
  homInvId := uliftCompStruct inv.homInvId
  invHomId := uliftCompStruct inv.invHomId

private def opInvStruct {A : SSet.{v}} {a b : A _⦋0⦌} {e : A.Edge a b}
    (inv : e.InvStruct) : (opEdge e).InvStruct where
  inv := opEdge inv.inv
  homInvId := by simpa only [opEdge_id] using opTriangle inv.invHomId
  invHomId := by simpa only [opEdge_id] using opTriangle inv.homInvId

/-- Equivalent objects in a quasicategory `L` corepresent homotopic functors `L↑ ⟶ spaces.{v}`. -/
theorem corepresentableFunctor_areHomotopic_of_isIso {L : SSet.{v}} [L.Quasicategory]
    {x y : L _⦋0⦌} (e : L.Edge x y) (he : IsIso (homMk e)) :
    AreHomotopic (corepresentableFunctor L x) (corepresentableFunctor L y) := by
  let L' := (SSet.uliftFunctor.{v + 1, v}).obj L
  let Lop := (SSet.uliftFunctor.{v + 1, v}).obj L.op
  let : L.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Lop.Quasicategory := (quasicategory_ulift_iff L.op).2 inferInstance
  let : ((ihom L').obj spaces.{v}).Quasicategory := functorSimplicialSet_quasicategory L' spaces.{v}
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  let eLift : Lop.Edge (ULift.up (opObjEquiv.symm y)) (ULift.up (opObjEquiv.symm x)) :=
    uliftEdge (opEdge e)
  let invLift : eLift.InvStruct := uliftInvStruct (opInvStruct inv)
  let eImg := eLift.map (corepresentableEmbedding L)
  have heImg : IsIso (homMk eImg) :=
    (isIso_homMk_iff_nonempty_invStruct eImg).2 ⟨invLift.map (corepresentableEmbedding L)⟩
  have hIso : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv L' spaces.{v}
      (corepresentableFunctor L y)) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv L' spaces.{v}
        (corepresentableFunctor L x)) := by
    rw [← corepresentableEmbedding_app_vertex L y, ← corepresentableEmbedding_app_vertex L x]
    exact asIso (homMk eImg)
  exact (areHomotopic_iff_nonempty_iso _ _).2 ⟨hIso.symm⟩

private theorem const_app_zero {X Y : SSet.{v}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [h, op_id, CategoryTheory.Functor.map_id]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value `e_x(x)` of a corepresentable functor at its representing object `x` is always
nonempty, witnessed by the enriched identity morphism of `x`. -/
theorem nonempty_corepresentableFunctor_self (L : SSet.{v}) (x : L _⦋0⦌) :
    Nonempty ((spaces.vertexEquiv
      ((corepresentableFunctor L x).app (op ⦋0⦌) (ULift.up x))).obj _⦋0⦌) := by
  let L' := (SSet.uliftFunctor.{v + 1, v}).obj L
  let Lop := (SSet.uliftFunctor.{v + 1, v}).obj L.op
  let pt : Lop _⦋0⦌ := ULift.up (opObjEquiv.symm x)
  have hcomp : corepresentableFunctor L x =
      lift (SSet.const pt) (𝟙 L') ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} L.op L ≫ printedYonedaMap L := by
    unfold corepresentableFunctor
    rw [comp_evalAtVertex, uncurry_curry]
  have hval : (corepresentableFunctor L x).app (op ⦋0⦌) (ULift.up x) =
      (printedYonedaMap L).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x, x)) := by
    rw [hcomp]
    have hpt : (lift (SSet.const pt) (𝟙 L')).app (op ⦋0⦌) (ULift.up x) = (pt, ULift.up x) := by
      apply Prod.ext
      · change ((lift (SSet.const pt) (𝟙 L') ≫ fst Lop L').app (op ⦋0⦌)) (ULift.up x) = pt
        rw [lift_fst]
        exact const_app_zero (X := L') pt (ULift.up x)
      · change ((lift (SSet.const pt) (𝟙 L') ≫ snd Lop L').app (op ⦋0⦌)) (ULift.up x) = ULift.up x
        rw [lift_snd]
        rfl
    change (printedYonedaMap L).app (op ⦋0⦌)
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} L.op L).app (op ⦋0⦌)
        ((lift (SSet.const pt) (𝟙 L')).app (op ⦋0⦌) (ULift.up x))) = _
    rw [hpt]
    congr 1
    apply ULift.ext
    apply Prod.ext
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} L.op L) (op ⦋0⦌))
        ⟨pt, ULift.up x⟩)
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} L.op L) (op ⦋0⦌))
        ⟨pt, ULift.up x⟩)
  rw [hval]
  let pair0 : (L.op ⊗ L) _⦋0⦌ := (opObjEquiv.symm x, x)
  rw [printedYonedaMap_simplex L (op ⦋0⦌) pair0]
  let b : realizationSingularCategory L :=
    ((topologicalCoherentRealizationAdjunction.unit.app L).app (op ⦋0⦌) x).obj ⟨ULift.up 0⟩
  exact ⟨(eId SSet.{v} b).app (op ⦋0⦌) PUnit.unit⟩

/-- Homotopic functors into `spaces.{v}` have pointwise equivalent existence of vertices. -/
theorem nonempty_app_iff_of_areHomotopic {A : SSet.{v + 1}} {F G : A ⟶ spaces.{v}}
    (h : AreHomotopic F G) (a : A _⦋0⦌) :
    Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) a)).obj _⦋0⦌) ↔
      Nonempty ((spaces.vertexEquiv (G.app (op ⦋0⦌) a)).obj _⦋0⦌) := by
  have hIso : Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅
      SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) a)) := by
    have hEval : AreHomotopic (SSet.const a ≫ F) (SSet.const a ≫ G) :=
      h.comp_left (SSet.const a : (Δ[0] : SSet.{v + 1}) ⟶ A)
    obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hEval
    let ev := evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{v + 1}) _⦋0⦌) spaces.{v}
    have hF : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[0] spaces.{v} (SSet.const a ≫ F)) =
        F.app (op ⦋0⦌) a := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      change F.app (op ⦋0⦌) ((SSet.const a : (Δ[0] : SSet.{v + 1}) ⟶ A).app (op ⦋0⦌) _) = _
      exact congrArg (F.app (op ⦋0⦌)) (const_app_zero a _)
    have hG : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv Δ[0] spaces.{v} (SSet.const a ≫ G)) =
        G.app (op ⦋0⦌) a := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      change G.app (op ⦋0⦌) ((SSet.const a : (Δ[0] : SSet.{v + 1}) ⟶ A).app (op ⦋0⦌) _) = _
      exact congrArg (G.app (op ⦋0⦌)) (const_app_zero a _)
    have j := (mapHomotopyCategory ev).mapIso i
    rw [show (mapHomotopyCategory ev).obj (SSet.HomotopyCategory.mk
        (functionSpaceVertexEquiv Δ[0] spaces.{v} (SSet.const a ≫ F))) =
        SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) a) from congrArg SSet.HomotopyCategory.mk hF,
      show (mapHomotopyCategory ev).obj (SSet.HomotopyCategory.mk
        (functionSpaceVertexEquiv Δ[0] spaces.{v} (SSet.const a ≫ G))) =
        SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) a) from congrArg SSet.HomotopyCategory.mk hG] at j
    exact ⟨j⟩
  obtain ⟨i⟩ := hIso
  have fwd : ∀ {X Y : spaces.{v} _⦋0⦌},
      (SSet.HomotopyCategory.mk X ⟶ SSet.HomotopyCategory.mk Y) →
      Nonempty ((spaces.vertexEquiv X).obj _⦋0⦌) →
      Nonempty ((spaces.vertexEquiv Y).obj _⦋0⦌) := by
    intro X Y φ ⟨pt⟩
    obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    let E : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) KanCat.{v} := e.edge
    have h0 : E.obj ⟨ULift.up 0⟩ = spaces.vertexEquiv X := by
      have hsrc := e.src_eq
      change (spaces.{v}.δ 1 e.edge) = X at hsrc
      rw [← hsrc]
      rfl
    have h1 : E.obj ⟨ULift.up 1⟩ = spaces.vertexEquiv Y := by
      have htgt := e.tgt_eq
      change (spaces.{v}.δ 0 e.edge) = Y at htgt
      rw [← htgt]
      rfl
    let path : (⟨ULift.up (0 : Fin 2)⟩ ⟶[SSet.{v}]
        (⟨ULift.up (1 : Fin 2)⟩ : SimplicialThickening (ULift.{v} (Fin 2)))) _⦋0⦌ :=
      nerveEquiv.symm (SimplicialThickening.Path.Icc (ULift.up_le.2 (by decide)))
    let u0 : (𝟙_ SSet.{v}) ⟶ (Δ[0] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{v})
    let f : (E.obj ⟨ULift.up 0⟩).obj ⟶ (E.obj ⟨ULift.up 1⟩).obj :=
      (eHomEquiv SSet.{v}).symm
        (u0 ≫ SSet.yonedaEquiv.symm ((E.map ⟨ULift.up 0⟩ ⟨ULift.up 1⟩).app (op ⦋0⦌) path))
    have pt' : (E.obj ⟨ULift.up 0⟩).obj _⦋0⦌ := by rw [h0]; exact pt
    exact ⟨by rw [← h1]; exact f.app (op ⦋0⦌) pt'⟩
  exact ⟨fwd i.hom, fwd i.inv⟩

/-- **Abstract `LTop` / slice-functor site (HTT Notation 6.3.5.19).**
Packages a quasicategory `ambient` (modeling `LTop` in a larger universe `v`) together with an
indexed family of quasicategories `topos i` (modeling ∞-topoi `Y`) and slice-comparison functors
`sliceFunctor i : topos i ⟶ ambient↑.op` (modeling `χ_Y : Y ⟶ LTop^op_{/Y} ⟶ LTop^op`). -/
structure ToposSliceSite where
  /-- The ambient quasicategory (modeling `LTop` in universe `v`). -/
  ambient : SSet.{v}
  /-- `ambient` is a quasicategory. -/
  quasicategory : ambient.Quasicategory
  /-- Index type for the ∞-topoi `Y` tested by the sheaf condition. -/
  Index : Type w
  /-- The ∞-topos `Y` associated to each index `i`, lifted to universe `v + 1`. -/
  topos : Index → SSet.{v + 1}
  /-- The slice functor `χ_Y : Y ⟶ ambient↑.op` (Remark 6.3.5.10 / Proposition 6.3.5.14). -/
  sliceFunctor : ∀ i : Index, topos i ⟶ ((SSet.uliftFunctor.{v + 1, v}).obj ambient).op

namespace ToposSliceSite

variable (S : ToposSliceSite.{v, w})

/-- The restriction `F_Y : Y^op ⟶ spaces.{v}` of a functor `F : LTop↑ ⟶ spaces.{v}` along the
opposite of `χ_Y` (HTT Notation 6.3.5.19). -/
@[expose] def restrict (i : S.Index)
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}) :
    (S.topos i).op ⟶ spaces.{v} :=
  oppositeFunctor (S.sliceFunctor i) ≫ F

/-- **HTT Notation 6.3.5.19.** A functor `F : LTop↑ ⟶ spaces.{v}` is a *sheaf* on `S` if for
every index `i`, its restriction `F_Y : Y^op ⟶ spaces.{v}` preserves `u`-small limits. -/
@[expose] def IsSheaf (F : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}) : Prop :=
  ∀ i : S.Index, PreservesSmallLimits.{u} (S.restrict i F)

/-- The full subcategory `Shv̂(LTop^op) ⊆ Fun(LTop↑, spaces.{v})` spanned by the sheaves. -/
@[expose] def sheafSubcomplex :
    ((ihom ((SSet.uliftFunctor.{v + 1, v}).obj S.ambient)).obj spaces.{v}).Subcomplex :=
  fullSubcategory _ fun x ↦
    S.IsSheaf.{u} ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x))

theorem quasicategory_sheafSubcomplex :
    (S.sheafSubcomplex.{u} : SSet.{v + 1}).Quasicategory := by
  have := functorSimplicialSet_quasicategory ((SSet.uliftFunctor.{v + 1, v}).obj S.ambient) spaces.{v}
  exact fullSubcategory_quasicategory _

/-- Being a sheaf is invariant under equivalence (`AreHomotopic`). -/
theorem isSheaf_iff_of_areHomotopic
    {F G : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}}
    (h : AreHomotopic F G) :
    S.IsSheaf.{u} F ↔ S.IsSheaf.{u} G :=
  forall_congr' fun i ↦
    PreservesSmallLimits.iff_of_areHomotopic (h.comp_left (oppositeFunctor (S.sliceFunctor i)))

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise limit of sheaves on `S` is again a sheaf on `S`. -/
theorem isSheaf_of_pointwise_limitDiagram {K : SSet.{v + 1}}
    (q : simplicialLeftCone K ⟶
      (ihom ((SSet.uliftFunctor.{v + 1, v}).obj S.ambient)).obj spaces.{v})
    (hq : ∀ a : ((SSet.uliftFunctor.{v + 1, v}).obj S.ambient) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex a spaces.{v}))
    (hs : ∀ k : K _⦋0⦌, S.IsSheaf.{u} ((functionSpaceVertexEquiv _ _).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex k)))) :
    S.IsSheaf.{u} ((functionSpaceVertexEquiv _ _).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro i L _ c hc
  rw [restrict, ← Category.assoc]
  exact isLimitDiagram_comp_of_pointwise (c ≫ oppositeFunctor (S.sliceFunctor i)) q
    (fun x ↦ hq _)
    (fun k ↦ by
      rw [Category.assoc]
      exact hs k i c hc)

/-- The hypothesis of **HTT Proposition 6.3.5.14** for the site `S`: each slice functor
`χ_Y : Y ⟶ LTop↑.op` preserves `u`-small colimits. -/
@[expose] def SliceColimitPreservation : Prop :=
  ∀ i : S.Index, PresheafAmbient.PreservesSmallColimits.{u} (S.sliceFunctor i)

/-- **HTT Example 6.3.5.20 (Sheaf property of `e_X`).**
If every slice functor `χ_Y : Y ⟶ LTop↑.op` preserves `u`-small colimits (Proposition 6.3.5.14),
then for every object `x` of `S.ambient`, the corepresentable functor `e_x = corepresentableFunctor S.ambient x`
is a sheaf on `S`. -/
theorem isSheaf_corepresentableFunctor (hS : S.SliceColimitPreservation.{u})
    (x : S.ambient _⦋0⦌) :
    S.IsSheaf.{u} (corepresentableFunctor S.ambient x) := by
  let : S.ambient.Quasicategory := S.quasicategory
  intro i
  have hχ : PreservesSmallLimits.{u} (oppositeFunctor (S.sliceFunctor i)) :=
    (preservesSmallLimits_oppositeFunctor_iff (S.sliceFunctor i)).2 (hS i)
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.assoc q _ _)).mp
    (isLimitDiagram_corepresentableFunctor x _ (hχ q hq))

/-- The vertex of `S.sheafSubcomplex` representing the corepresentable sheaf `e_x`. -/
@[expose] def representableSheafVertex (hS : S.SliceColimitPreservation.{u})
    (x : S.ambient _⦋0⦌) : (S.sheafSubcomplex.{u} : SSet.{v + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ (corepresentableFunctor S.ambient x), by
    rw [sheafSubcomplex, mem_fullSubcategory_obj_zero]
    have hEq : (functionSpaceVertexEquiv _ _).symm
        (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk
          (functionSpaceVertexEquiv _ _ (corepresentableFunctor S.ambient x)))) =
        corepresentableFunctor S.ambient x :=
      (functionSpaceVertexEquiv _ _).symm_apply_apply _
    rw [hEq]
    exact S.isSheaf_corepresentableFunctor hS x⟩

/-- **HTT Example 6.3.5.20 (Representable sheaves).**
A functor `F : LTop↑ ⟶ spaces.{v}` is a *representable sheaf* on `S` if it is a sheaf and is
equivalent (`AreHomotopic`) to `e_x` for some object `x` of `S.ambient`. -/
@[expose] def IsRepresentableSheaf
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}) : Prop :=
  S.IsSheaf.{u} F ∧ ∃ x : S.ambient _⦋0⦌, AreHomotopic F (corepresentableFunctor S.ambient x)

/-- Under Proposition 6.3.5.14 (`S.SliceColimitPreservation`), every `e_x` is a representable sheaf. -/
theorem isRepresentableSheaf_corepresentableFunctor (hS : S.SliceColimitPreservation.{u})
    (x : S.ambient _⦋0⦌) :
    S.IsRepresentableSheaf.{u} (corepresentableFunctor S.ambient x) :=
  ⟨S.isSheaf_corepresentableFunctor hS x, x, .refl _⟩

/-- Representability of sheaves is invariant under equivalence (`AreHomotopic`). -/
theorem isRepresentableSheaf_iff_of_areHomotopic
    {F G : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}}
    (h : AreHomotopic F G) :
    S.IsRepresentableSheaf.{u} F ↔ S.IsRepresentableSheaf.{u} G := by
  constructor
  · rintro ⟨hF, x, hx⟩
    exact ⟨(S.isSheaf_iff_of_areHomotopic h).1 hF, x, h.symm.trans hx⟩
  · rintro ⟨hG, x, hx⟩
    exact ⟨(S.isSheaf_iff_of_areHomotopic h).2 hG, x, h.trans hx⟩

/-- Equivalent representing objects in `S.ambient` witness representability of the same sheaves. -/
theorem areHomotopic_corepresentable_of_isIso
    {F : (SSet.uliftFunctor.{v + 1, v}).obj S.ambient ⟶ spaces.{v}}
    {x y : S.ambient _⦋0⦌} (hF : AreHomotopic F (corepresentableFunctor S.ambient x))
    (e : S.ambient.Edge x y) (he : IsIso (homMk e)) :
    AreHomotopic F (corepresentableFunctor S.ambient y) := by
  let : S.ambient.Quasicategory := S.quasicategory
  exact hF.trans (corepresentableFunctor_areHomotopic_of_isIso e he)

end ToposSliceSite

/-! ### Direct bridge to `IsInfinityTopos` and `inverseImageCore` on `origin/main` -/

/-- The identity functor on any quasicategory is an inverse image functor (preserves small colimits
and finite limits). -/
theorem isInverseImageFunctor_id (X : SSet.{u + 1}) [X.Quasicategory] :
    IsInverseImageFunctor.{u} (𝟙 X) := by
  refine ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq, ?_⟩
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact (isKappaLeftExact_iff_op (𝟙 X) _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map (𝟙 X)))

/-- The identity inverse image functor as a canonical vertex of `inverseImageCore X X`
(the concrete model of `e_X(X) = Map_LTop(X, X)`). -/
@[expose] def inverseImageCoreId (X : SSet.{u + 1}) [X.Quasicategory] :
    (inverseImageCore X X) _⦋0⦌ :=
  inverseImageCoreVertex (isInverseImageFunctor_id X)

private theorem exists_iso_in_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (F : C.Subcomplex) (hF : ∃ P, F = fullSubcategory C P)
    (a b : (F : SSet.{u}) _⦋0⦌)
    (i : SSet.HomotopyCategory.mk a.val ≅ SSet.HomotopyCategory.mk b.val) :
    Nonempty (SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b) := by
  rcases hF with ⟨P, rfl⟩
  let F := fullSubcategory C P
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
  have heIso : IsIso (homMk e) := by rw [he]; exact Iso.isIso_hom i
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 heIso
  have liftMap {K : SSet.{u}} (m : K ⟶ C)
      (hm : ∀ k : K _⦋0⦌, m.app (op ⦋0⦌) k = a.val ∨ m.app (op ⦋0⦌) k = b.val) :
      Subcomplex.range m ≤ F := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    rcases hm k with hk | hk <;> rw [hk]
    · exact (mem_fullSubcategory_obj_zero P _).1 a.property
    · exact (mem_fullSubcategory_obj_zero P _).1 b.property
  have hEdgeMem {x y : (F : SSet.{u}) _⦋0⦌} (ed : C.Edge x.val y.val)
      (hxy : (x = a ∨ x = b) ∧ (y = a ∨ y = b)) :
      Subcomplex.range (SSet.yonedaEquiv.symm ed.edge) ≤ F := by
    apply liftMap
    intro t
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases k
    · have h0 : (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x.val := by
        have := edge_δ_one (SSet.yonedaEquiv.symm ed.edge)
        rw [Equiv.apply_symm_apply, ed.src_eq] at this
        exact this.symm
      change (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a.val ∨
        (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b.val
      rw [h0]
      rcases hxy.1 with rfl | rfl <;> simp
    · have h1 : (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y.val := by
        have := edge_δ_zero (SSet.yonedaEquiv.symm ed.edge)
        rw [Equiv.apply_symm_apply, ed.tgt_eq] at this
        exact this.symm
      change (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = a.val ∨
        (SSet.yonedaEquiv.symm ed.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b.val
      rw [h1]
      rcases hxy.2 with rfl | rfl <;> simp
  have hTriMem {x y z : (F : SSet.{u}) _⦋0⦌}
      {f : C.Edge x.val y.val} {g : C.Edge y.val z.val} {h : C.Edge x.val z.val}
      (t : SSet.Edge.CompStruct f g h)
      (hxyz : (x = a ∨ x = b) ∧ (y = a ∨ y = b) ∧ (z = a ∨ z = b)) :
      Subcomplex.range (SSet.yonedaEquiv.symm t.simplex) ≤ F := by
    apply liftMap
    intro v
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases k
    · have hv : (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x.val := by
        have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
            SSet.yonedaEquiv.symm f.edge := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, t.d₂]
        have h0 := edge_δ_one (SSet.yonedaEquiv.symm f.edge)
        rw [Equiv.apply_symm_apply, f.src_eq, ← h2] at h0
        exact h0.symm
      change (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a.val ∨
        (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b.val
      rw [hv]; rcases hxyz.1 with rfl | rfl <;> simp
    · have hv : (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y.val := by
        have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
            SSet.yonedaEquiv.symm f.edge := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, t.d₂]
        have h1 := edge_δ_zero (SSet.yonedaEquiv.symm f.edge)
        rw [Equiv.apply_symm_apply, f.tgt_eq, ← h2] at h1
        exact h1.symm
      change (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = a.val ∨
        (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b.val
      rw [hv]; rcases hxyz.2.1 with rfl | rfl <;> simp
    · have hv : (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = z.val := by
        have h0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
            SSet.yonedaEquiv.symm g.edge := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, t.d₀]
        have h1 := edge_δ_zero (SSet.yonedaEquiv.symm g.edge)
        rw [Equiv.apply_symm_apply, g.tgt_eq, ← h0] at h1
        exact h1.symm
      change (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = a.val ∨
        (SSet.yonedaEquiv.symm t.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = b.val
      rw [hv]; rcases hxyz.2.2 with rfl | rfl <;> simp
  let mkEdge {x y : (F : SSet.{u}) _⦋0⦌} (ed : C.Edge x.val y.val)
      (h : Subcomplex.range (SSet.yonedaEquiv.symm ed.edge) ≤ F) : (F : SSet.{u}).Edge x y :=
    SSet.Edge.mk (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm ed.edge) h))
      (Subtype.ext (by
        have h1 : (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm ed.edge) h)).val =
            ed.edge := by
          change (F.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv (Subcomplex.lift _ h)) = ed.edge
          rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
        change C.δ 1 (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm ed.edge) h)).val = x.val
        rw [h1, ed.src_eq]))
      (Subtype.ext (by
        have h1 : (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm ed.edge) h)).val =
            ed.edge := by
          change (F.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv (Subcomplex.lift _ h)) = ed.edge
          rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
        change C.δ 0 (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm ed.edge) h)).val = y.val
        rw [h1, ed.tgt_eq]))
  have mkEdge_val {x y : (F : SSet.{u}) _⦋0⦌} (ed : C.Edge x.val y.val)
      (h : Subcomplex.range (SSet.yonedaEquiv.symm ed.edge) ≤ F) :
      (mkEdge ed h).edge.val = ed.edge := by
    change (F.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv (Subcomplex.lift _ h)) = ed.edge
    rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
  let mkTri {x y z : (F : SSet.{u}) _⦋0⦌}
      {f : (F : SSet.{u}).Edge x y} {g : (F : SSet.{u}).Edge y z} {h : (F : SSet.{u}).Edge x z}
      {f' : C.Edge x.val y.val} {g' : C.Edge y.val z.val} {h' : C.Edge x.val z.val}
      (hf : f.edge.val = f'.edge) (hg : g.edge.val = g'.edge) (hh : h.edge.val = h'.edge)
      (t : SSet.Edge.CompStruct f' g' h')
      (ht : Subcomplex.range (SSet.yonedaEquiv.symm t.simplex) ≤ F) :
      SSet.Edge.CompStruct f g h := by
    have hval : (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm t.simplex) ht)).val =
        t.simplex := by
      change (F.ι.app (op ⦋2⦌)) (SSet.yonedaEquiv (Subcomplex.lift _ ht)) = t.simplex
      rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
    exact SSet.Edge.CompStruct.mk
      (SSet.yonedaEquiv (Subcomplex.lift (SSet.yonedaEquiv.symm t.simplex) ht))
      (Subtype.ext (by change C.δ 2 _ = f.edge.val; rw [hval, t.d₂, hf]))
      (Subtype.ext (by change C.δ 0 _ = g.edge.val; rw [hval, t.d₀, hg]))
      (Subtype.ext (by change C.δ 1 _ = h.edge.val; rw [hval, t.d₁, hh]))
  let eF := mkEdge e (hEdgeMem e ⟨Or.inl rfl, Or.inr rfl⟩)
  let invF := mkEdge inv.inv (hEdgeMem inv.inv ⟨Or.inr rfl, Or.inl rfl⟩)
  have hInvStruct : eF.InvStruct :=
    { inv := invF
      homInvId := mkTri (mkEdge_val _ _) (mkEdge_val _ _) rfl inv.homInvId
        (hTriMem inv.homInvId ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩)
      invHomId := mkTri (mkEdge_val _ _) (mkEdge_val _ _) rfl inv.invHomId
        (hTriMem inv.invHomId ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl⟩) }
  have : IsIso (homMk eF) := (isIso_homMk_iff_nonempty_invStruct eF).2 ⟨hInvStruct⟩
  exact ⟨asIso (homMk eF)⟩

/-- If `e : X ⟶ Y` is a categorical equivalence between ∞-topoi, precomposition induces a
categorical equivalence `inverseImageCore Y Z ⟶ inverseImageCore X Z` on the Kan-complex models
of `e_Y(Z)` and `e_X(Z)`. -/
theorem inverseImageCoreRestriction_categoricalEquivalences_of_equivalence
    {X Y Z : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y) (hZ : IsInfinityTopos.{u, u + 1} Z)
    {e : X ⟶ Y} (he : SSet.categoricalEquivalences e) :
    ∃ (φ : GeometricMorphism.{u, u + 1} Y X),
      φ.inverseImage = e ∧
      SSet.categoricalEquivalences
        (inverseImageCoreRestriction (.of_geometricMorphism φ) Z) := by
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨ψ, hψ_push, hψ1, hψ2⟩ := exists_geometricMorphism_of_equivalence hX hY he
  have hInvCat : SSet.categoricalEquivalences ψ.inverseImage :=
    SSet.categoricalEquivalences.of_postcomp ψ.inverseImage e he
      ((SSet.categoricalEquivalences_iff_exists_inverse (ψ.inverseImage ≫ e)).2
        ⟨𝟙 Y, by
          simpa only [Category.comp_id] using (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hψ2,
          by
          simpa only [Category.id_comp] using (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hψ2⟩)
  obtain ⟨φ, hφ_push, -, -⟩ := exists_geometricMorphism_of_equivalence hY hX hInvCat
  have hAdj : IsQuasicategoryLeftAdjoint e ψ.inverseImage :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hψ1 hψ2
  let φ' : GeometricMorphism.{u, u + 1} Y X :=
    (φ.replacePushforward ψ.inverseImage
      (by
        have hEq : φ.pushforward = ψ.inverseImage := hφ_push
        rw [← hEq]
        exact φ.adjunction)).replaceInverseImage e hAdj
  refine ⟨φ', rfl, ?_⟩
  let FX : SSet.{u + 1} := (inverseImageFunctors X Z : SSet.{u + 1})
  let FY : SSet.{u + 1} := (inverseImageFunctors Y Z : SSet.{u + 1})
  let : FX.Quasicategory := quasicategory_inverseImageFunctors X Z
  let : FY.Quasicategory := quasicategory_inverseImageFunctors Y Z
  let : ((ihom X).obj Z).Quasicategory := functorSimplicialSet_quasicategory X Z
  let : ((ihom Y).obj Z).Quasicategory := functorSimplicialSet_quasicategory Y Z
  have : (inverseImageCore X Z).KanComplex := kanComplex_inverseImageCore X Z
  have : (inverseImageCore Y Z).KanComplex := kanComplex_inverseImageCore Y Z
  let g : FY ⟶ FX := inverseImageRestriction (.of_geometricMorphism φ') Z
  have hPre : SSet.categoricalEquivalences ((pre e).app Z) :=
    (SSet.categoricalEquivalences_iff_pre e).1 he Z
  obtain ⟨PX, hPX⟩ := exists_inverseImageFunctors_eq X Z
  obtain ⟨PY, hPY⟩ := exists_inverseImageFunctors_eq Y Z
  have hRestr : SSet.categoricalEquivalences g := by
    refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).2 ⟨?_, ?_⟩
    · constructor
      intro obj
      let v : FX _⦋0⦌ := SSet.HomotopyCategory.objEquiv obj
      let F : X ⟶ Z := (functionSpaceVertexEquiv X Z).symm v.val
      have hF : IsInverseImageFunctor F := mem_inverseImageFunctors.1 v.property
      have hG : IsInverseImageFunctor (ψ.inverseImage ≫ F) :=
        (IsInverseImageFunctor.of_geometricMorphism ψ).comp hF
      let w : FY _⦋0⦌ := inverseImageVertex hG
      refine ⟨SSet.HomotopyCategory.mk w, ?_⟩
      have hHom : AreHomotopic (e ≫ ψ.inverseImage ≫ F) F := by
        have h1 : AreHomotopic ((e ≫ ψ.inverseImage) ≫ F) (𝟙 X ≫ F) := hψ1.comp_right F
        simpa only [Category.assoc, Category.id_comp] using h1
      obtain ⟨isoAmb⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom
      have hgw : (g.app (op ⦋0⦌) w).val =
          functionSpaceVertexEquiv X Z (e ≫ ψ.inverseImage ≫ F) := by
        change ((g ≫ (inverseImageFunctors X Z).ι).app (op ⦋0⦌) w) = _
        have hι : g ≫ (inverseImageFunctors X Z).ι =
            (inverseImageFunctors Y Z).ι ≫ (pre e).app Z :=
          inverseImageRestriction_ι (.of_geometricMorphism φ') Z
        rw [hι]
        change (((pre e).app Z).app (op ⦋0⦌)) w.val = _
        rw [inverseImageVertex_val hG]
        exact (functionSpaceVertexEquiv_pre e (ψ.inverseImage ≫ F)).symm
      have hv_eq : v.val = functionSpaceVertexEquiv X Z F :=
        ((functionSpaceVertexEquiv X Z).apply_symm_apply v.val).symm
      have hIsoInAmb : SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) w).val ≅
          SSet.HomotopyCategory.mk v.val := by
        rw [hgw, hv_eq]
        exact isoAmb
      have hObjEq : obj = SSet.HomotopyCategory.mk v :=
        (SSet.HomotopyCategory.objEquiv.symm_apply_apply obj).symm
      rw [hObjEq]
      exact exists_iso_in_fullSubcategory (inverseImageFunctors X Z) ⟨PX, hPX⟩
        (g.app (op ⦋0⦌) w) v hIsoInAmb
    · intro a b
      have hFF_X : SimplicialMap.IsFullyFaithful (inverseImageFunctors X Z).ι := by
        rw [hPX]; exact isFullyFaithful_fullSubcategory_ι PX
      have hFF_Y : SimplicialMap.IsFullyFaithful (inverseImageFunctors Y Z).ι := by
        rw [hPY]; exact isFullyFaithful_fullSubcategory_ι PY
      have hι : g ≫ (inverseImageFunctors X Z).ι =
          (inverseImageFunctors Y Z).ι ≫ (pre e).app Z :=
        inverseImageRestriction_ι (.of_geometricMorphism φ') Z
      have hFF_pre : SimplicialMap.IsFullyFaithful ((pre e).app Z) :=
        ((SimplicialFunctor.isGeometricEquivalence_iff
          (coherentRealization.map ((pre e).app Z))).1
            ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hPre)).1
      have hFF_g : SimplicialMap.IsFullyFaithful g := by
        intro x y
        have hcomp : SimplicialMap.IsFullyFaithful (g ≫ (inverseImageFunctors X Z).ι) := by
          rw [hι]
          intro u v
          have : IsIso (simplicialGeometricWeakEquivalences.Q.map
              ((coherentRealization.map (inverseImageFunctors Y Z).ι).map u v)) := hFF_Y u v
          have : IsIso (simplicialGeometricWeakEquivalences.Q.map
              ((coherentRealization.map ((pre e).app Z)).map
                ((coherentRealization.map (inverseImageFunctors Y Z).ι).obj u)
                ((coherentRealization.map (inverseImageFunctors Y Z).ι).obj v))) := hFF_pre _ _
          change IsIso (simplicialGeometricWeakEquivalences.Q.map
            ((coherentRealization.map ((inverseImageFunctors Y Z).ι ≫ (pre e).app Z)).map u v))
          rw [coherentRealization.map_comp]
          change IsIso (simplicialGeometricWeakEquivalences.Q.map
            ((coherentRealization.map (inverseImageFunctors Y Z).ι).map u v ≫
              (coherentRealization.map ((pre e).app Z)).map _ _))
          rw [Functor.map_comp]
          infer_instance
        have h1 : IsIso (simplicialGeometricWeakEquivalences.Q.map
            ((coherentRealization.map (g ≫ (inverseImageFunctors X Z).ι)).map x y)) :=
          hcomp x y
        have h2 : IsIso (simplicialGeometricWeakEquivalences.Q.map
            ((coherentRealization.map (inverseImageFunctors X Z).ι).map
              ((coherentRealization.map g).obj x) ((coherentRealization.map g).obj y))) :=
          hFF_X _ _
        rw [coherentRealization.map_comp] at h1
        change IsIso (simplicialGeometricWeakEquivalences.Q.map
          ((coherentRealization.map g).map x y ≫
            (coherentRealization.map (inverseImageFunctors X Z).ι).map _ _)) at h1
        rw [Functor.map_comp] at h1
        exact IsIso.of_isIso_comp_right _
          (simplicialGeometricWeakEquivalences.Q.map
            ((coherentRealization.map (inverseImageFunctors X Z).ι).map _ _))
      exact ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap g).1
        hFF_g) a b
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hRestr)

/-! ### Part 3: Colimit legs, colimit descent (HTT 6.1.3.9), and universal morphisms (HTT 6.3.5.22–6.3.5.24) -/

/-- The canonical edge `v ⟶ ∞` inside the right cone `K▷ = K ⋆ Δ⁰` from a base vertex `v` to
the cone point. -/
@[expose] def rightConeLegEdge (K : SSet.{v}) (v : K _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const v ×ₘ 𝟙 (Δ[0] : SSet.{v}))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem rightConeLegEdge_source (K : SSet.{v}) (v : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeLegEdge K v =
      SSet.const v ≫ simplicialRightConeDiagram.app K := by
  unfold rightConeLegEdge
  rw [← Category.assoc]
  have h : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{v} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{v}.map) (show SimplexCategory.δ (1 : Fin 2) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)
  rw [h, simplicialJoinInl_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem rightConeLegEdge_target (K : SSet.{v}) (v : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeLegEdge K v =
      simplicialRightConePoint.app K := by
  unfold rightConeLegEdge
  rw [← Category.assoc]
  have h : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{v} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg (stdSimplex.{v}.map) (show SimplexCategory.δ (0 : Fin 2) =
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)
  rw [h, simplicialJoinInr_naturality, Category.id_comp]
  rfl

/-- The colimit leg `p(v) ⟶ colim p` associated to a vertex `v` of `K` in a right cone `p : K▷ ⟶ E`. -/
abbrev colimitLeg {K E : SSet.{v}} (p : simplicialRightCone K ⟶ E) (v : K _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ E :=
  rightConeLegEdge K v ≫ p

/-- **Colimit descent for a fixed shape `K` (HTT Theorem 6.1.3.9(4), forward direction).**
If `α : K▷ ⟶ Fun(Δ¹, D)` is a natural transformation between two colimit diagrams whose
restriction to `K` is Cartesian, then `α` is Cartesian on the entire cone `K▷`. -/
@[expose] def HasColimitDescentOfShape (K D : SSet.{v}) : Prop :=
  ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj D,
    IsColimitDiagram (α ≫ arrowEndpoint D 0) →
    IsColimitDiagram (α ≫ arrowEndpoint D 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    IsCartesianTransformation α

/-- **Small colimit descent (HTT Theorem 6.1.3.9(4)).** -/
@[expose] def HasSmallColimitDescent (D : SSet.{v}) : Prop :=
  ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K], HasColimitDescentOfShape K D

/-- Under pullbacks, `K`-shaped colimits, and universal colimits of shape `K`,
`HasColimitDescentOfShape K D` is equivalent to the full biconditional of HTT Theorem 6.1.3.9(4). -/
theorem hasColimitDescentOfShape_iff_biconditional {K D : SSet.{v}} [D.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint D 1))
    (hColim : ∀ d : K ⟶ D, ∃ c, IsInfinityColimit d c)
    (hUniv : HasUniversalColimitsOfShape K D) :
    HasColimitDescentOfShape K D ↔
      ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj D,
        IsColimitDiagram (α ≫ arrowEndpoint D 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint D 0) ↔ IsCartesianTransformation α) := by
  have h5 := ((universalColimitsOfShape_tfae hp hColim).out 1 5).1 hUniv
  constructor
  · intro hDesc α h1 hBase
    exact ⟨fun h0 ↦ hDesc α h0 h1 hBase, fun hCart ↦ h5 α hCart h1⟩
  · intro hB α h0 h1 hBase
    exact (hB α h1 hBase).1 h0

/-- Every edge of `Δ[1] ⊗ Δ[1]` is either constant, one of the four boundary sides, or the
diagonal composite of `horizontal 0` and `vertical 1`. -/
private theorem isCartesianEdge_square_of_sides {D : SSet.{v}} [D.Quasicategory]
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{v})).obj D)
    (hH0 : IsCartesianEdge (arrowEndpoint D 1)
      (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s))
    (hH1 : IsCartesianEdge (arrowEndpoint D 1)
      (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s))
    (hV0 : IsCartesianEdge (arrowEndpoint D 1)
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ s))
    (hV1 : IsCartesianEdge (arrowEndpoint D 1)
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ s))
    (e : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1]) :
    IsCartesianEdge (arrowEndpoint D 1) (e ≫ s) := by
  let : InnerFibration (arrowEndpoint D 1) := arrowTarget_innerFibration
  let a : Fin 2 → Fin 2 := fun i ↦
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ fst _ _))).toOrderHom i
  let b : Fin 2 → Fin 2 := fun i ↦
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ snd _ _))).toOrderHom i
  have ha : a 0 ≤ a 1 :=
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ fst _ _))).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)
  have hb : b 0 ≤ b 1 :=
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ snd _ _))).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)
  have edge_eq (f : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1])
      (h01 : a 0 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom 0)
      (h02 : a 1 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ fst _ _))).toOrderHom 1)
      (h11 : b 0 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom 0)
      (h12 : b 1 = (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ snd _ _))).toOrderHom 1) :
      e = f := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i
      · exact congrArg Fin.val h01
      · exact congrArg Fin.val h02
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i
      · exact congrArg Fin.val h11
      · exact congrArg Fin.val h12
  have hConst (u w : Fin 2) :
      IsCartesianEdge (arrowEndpoint D 1)
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
          (SSet.const (stdSimplex.obj₀Equiv.symm w)) ≫ s) := by
    have hEq : lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
        (SSet.const (stdSimplex.obj₀Equiv.symm w)) ≫ s =
        SSet.yonedaEquiv.symm (SSet.Edge.id (s.app (op ⦋0⦌) (squareShapeVertex u w))).edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm u))
          (SSet.const (stdSimplex.obj₀Equiv.symm w)) =
          (SSet.const (squareShapeVertex u w) : (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> rfl
      rw [hconst, SSet.const_comp]
      change ((ihom Δ[1]).obj D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
        ((ihom Δ[1]).obj D).map (SimplexCategory.σ 0).op _
      have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
        ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [hMap]
    rw [hEq]
    exact isPCartesianEdge_id (arrowEndpoint D 1) _
  have hDiag : IsCartesianEdge (arrowEndpoint D 1)
      (lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ s) := by
    let σ : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj D := squareTriangle 1 ≫ s
    have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
        lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s := by
      rw [← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro j; fin_cases j <;> rfl
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ s := by
      rw [← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro j; fin_cases j <;> rfl
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
        lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 (Δ[1] : SSet.{v})) ≫ s := by
      rw [← Category.assoc, triangle_diagonal 1]
    have hComp := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint D 1) σ (hd₀.symm ▸ hV1)
    rw [hd₂, hd₁] at hComp
    exact hComp.1 hH0
  generalize ha0 : a 0 = x0
  generalize ha1 : a 1 = x1
  generalize hb0 : b 0 = y0
  generalize hb1 : b 1 = y1
  rw [ha0, ha1] at ha
  rw [hb0, hb1] at hb
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ha0 ha1 hb0 hb1]; exact hConst 0 0
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ha0 ha1 hb0 hb1]; exact hV0
  · exact absurd hb (by decide)
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ha0 ha1 hb0 hb1]; exact hConst 0 1
  · rw [edge_eq (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ha0 ha1 hb0 hb1]; exact hH0
  · rw [edge_eq (lift (𝟙 _) (𝟙 _)) ha0 ha1 hb0 hb1]; exact hDiag
  · exact absurd hb (by decide)
  · rw [edge_eq (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ha0 ha1 hb0 hb1]; exact hH1
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ha0 ha1 hb0 hb1]; exact hConst 1 0
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) ha0 ha1 hb0 hb1]; exact hV1
  · exact absurd hb (by decide)
  · rw [edge_eq (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ha0 ha1 hb0 hb1]; exact hConst 1 1

set_option backward.isDefEq.respectTransparency false in
/-- **Unconditional pushout descent in `spaces.{u}` (from HTT Lemma 6.1.3.14).**
Any transformation `α : (Λ²₀)▷ ⟶ Fun(Δ¹, spaces.{u})` between two pushout diagrams whose
restriction to the span `Λ²₀` is Cartesian is Cartesian on the entire pushout square `(Λ²₀)▷`. -/
theorem hasColimitDescentOfShape_horn20_spaces :
    HasColimitDescentOfShape (Λ[2, 0] : SSet.{u + 1}) spaces.{u} := by
  intro α h0 h1 hBase
  let s : SpaceArrowSquare.{u} := horn20RightConeIsoSquare.inv ≫ α
  have hs_push : IsPushoutSquare s := by
    refine (isPushoutSquare_spaceArrows_iff s).2 ⟨?_, ?_⟩
    · change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫
        (horn20RightConeIsoSquare.inv ≫ α) ≫ arrowEndpoint spaces.{u} 0)
      have hEq : horn20RightConeIsoSquare.hom ≫
          (horn20RightConeIsoSquare.inv ≫ α) ≫ arrowEndpoint spaces.{u} 0 =
          α ≫ arrowEndpoint spaces.{u} 0 := by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [hEq]
      exact h0
    · change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫
        (horn20RightConeIsoSquare.inv ≫ α) ≫ arrowEndpoint spaces.{u} 1)
      have hEq : horn20RightConeIsoSquare.hom ≫
          (horn20RightConeIsoSquare.inv ≫ α) ≫ arrowEndpoint spaces.{u} 1 =
          α ≫ arrowEndpoint spaces.{u} 1 := by
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [hEq]
      exact h1
  have hSubH0 : Subcomplex.range (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≤
      horn 2 (0 : Fin 3) := by
    rintro d _ ⟨x, rfl⟩
    rw [horn_obj]
    intro huniv
    have h2 : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ (2 : Fin 3)).app d x)) ∪ {0} := by
      rw [huniv]; trivial
    rcases h2 with ⟨k, hk⟩ | h20
    · exact (Fin.succAbove_ne (2 : Fin 3) (stdSimplex.asOrderHom x k)) hk
    · exact absurd h20 (by decide)
  have hSubV0 : Subcomplex.range (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≤
      horn 2 (0 : Fin 3) := by
    rintro d _ ⟨x, rfl⟩
    rw [horn_obj]
    intro huniv
    have h1 : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 3)).app d x)) ∪ {0} := by
      rw [huniv]; trivial
    rcases h1 with ⟨k, hk⟩ | h10
    · exact (Fin.succAbove_ne (1 : Fin 3) (stdSimplex.asOrderHom x k)) hk
    · exact absurd h10 (by decide)
  let eH0 : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 0] : SSet.{u + 1}) :=
    Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) hSubH0
  let eV0 : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 0] : SSet.{u + 1}) :=
    Subcomplex.lift (stdSimplex.δ (1 : Fin 3)) hSubV0
  have hEdgeEq (e : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 0] : SSet.{u + 1}))
      (t : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (h : e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom = t) :
      t ≫ s = e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ α := by
    rw [← h, Category.assoc, Category.assoc]
    dsimp only [s]
    rw [Iso.hom_inv_id_assoc]
  have hH0_eq : eH0 ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
      horn20RightConeIsoSquare.hom = OriginalArrowSquare.horizontal 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc]
    change eH0 ≫ (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) = _
    rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hV0_eq : eV0 ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
      horn20RightConeIsoSquare.hom = OriginalArrowSquare.vertical 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc]
    change eV0 ≫ (simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) = _
    rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hNorth : OriginalArrowSquare.Cartesian (OriginalArrowSquare.horizontal 0 ≫ s) := by
    rw [hEdgeEq eH0 _ hH0_eq]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hBase eH0)
  have hWest : OriginalArrowSquare.Cartesian (OriginalArrowSquare.vertical 0 ≫ s) := by
    rw [hEdgeEq eV0 _ hV0_eq]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hBase eV0)
  obtain ⟨hSouth, hEast⟩ := htt61314_original.2 s hs_push hNorth hWest
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  have hEq : e ≫ α = (e ≫ horn20RightConeIsoSquare.hom) ≫ s := by
    dsimp only [s]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hEq]
  exact isCartesianEdge_square_of_sides s hNorth hSouth hWest hEast _

/-- **Base-change comparison transformation (HTT Definition 6.3.5.22).**
Models the natural comparison transformation `θ : E ⟶ Fun(Δ¹, D)` sending a sheaf `F ∈ E` to
the canonical base-change morphism `f̂^* F_X ⟶ F_Y` in `D = Shv_{Ŝ}(Y)` associated to a
geometric morphism `f^* : X ⟶ Y`. -/
structure BaseChangeTransformation (E : SSet.{v}) where
  /-- The target ∞-category (e.g., `Shv_{Ŝ}(Y)`). -/
  target : SSet.{v}
  /-- The target is a quasicategory. -/
  quasicategory : target.Quasicategory
  /-- The natural transformation `θ : E ⟶ Fun(Δ¹, target)`. -/
  comparison : E ⟶ (ihom (Δ[1] : SSet.{v})).obj target

namespace BaseChangeTransformation

/-- The source functor `F ↦ f̂^* F_X : E ⟶ target`. -/
abbrev sourceFunctor {E : SSet.{v}} (θ : BaseChangeTransformation E) : E ⟶ θ.target :=
  θ.comparison ≫ arrowEndpoint θ.target 0

/-- The target functor `F ↦ F_Y : E ⟶ target`. -/
abbrev targetFunctor {E : SSet.{v}} (θ : BaseChangeTransformation E) : E ⟶ θ.target :=
  θ.comparison ≫ arrowEndpoint θ.target 1

end BaseChangeTransformation

/-- **Universality at a single base-change transformation (HTT Definition 6.3.5.22).**
An edge `α : Δ[1] ⟶ E` is universal at `θ` if the induced square
`f̂^* F_X ⟶ f̂^* G_X` over `F_Y ⟶ G_Y` is a pullback square in `θ.target`. -/
@[expose] def IsUniversalAt {E : SSet.{v}} (θ : BaseChangeTransformation E)
    (α : (Δ[1] : SSet.{v}) ⟶ E) : Prop :=
  IsLimitDiagram (arrowCoherentSquare (α ≫ θ.comparison))

theorem isUniversalAt_iff_isCartesianEdge {E : SSet.{v}} (θ : BaseChangeTransformation E)
    (α : (Δ[1] : SSet.{v}) ⟶ E) :
    IsUniversalAt θ α ↔ IsCartesianEdge (arrowEndpoint θ.target 1) (α ≫ θ.comparison) := by
  let : θ.target.Quasicategory := θ.quasicategory
  exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram (α ≫ θ.comparison)).symm

theorem isUniversalAt_iff_isPullbackSquare {E : SSet.{v}} (θ : BaseChangeTransformation E)
    (α : (Δ[1] : SSet.{v}) ⟶ E) :
    IsUniversalAt θ α ↔ IsPullbackSquare (uncurry (α ≫ θ.comparison)) := by
  let : θ.target.Quasicategory := θ.quasicategory
  rw [isUniversalAt_iff_isCartesianEdge]
  exact isCartesianEdge_arrowTarget_iff_isPullbackSquare (α ≫ θ.comparison)

/-- **HTT Definition 6.3.5.22 (Universal morphisms across a family of base-change functors).** -/
@[expose] def IsUniversal {E : SSet.{v}} {I : Type w}
    (Θ : I → BaseChangeTransformation E) (α : (Δ[1] : SSet.{v}) ⟶ E) : Prop :=
  ∀ i : I, IsUniversalAt (Θ i) α

/-- **HTT Remark 6.3.5.23 (Equivalences are universal).**
Every equivalence edge `α` in a quasicategory `E` is universal at every base-change
transformation `θ`. -/
theorem isUniversalAt_of_isIso {E : SSet.{v}} [E.Quasicategory]
    (θ : BaseChangeTransformation E) {α : (Δ[1] : SSet.{v}) ⟶ E}
    (hα : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv α)))) :
    IsUniversalAt θ α := by
  let : θ.target.Quasicategory := θ.quasicategory
  let : ((ihom (Δ[1] : SSet.{v})).obj θ.target).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : InnerFibration (arrowEndpoint θ.target 1) := arrowTarget_innerFibration
  rw [isUniversalAt_iff_isCartesianEdge]
  let e := SSet.Edge.mk' (SSet.yonedaEquiv α)
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 hα
  have hImgIso : IsIso (homMk (e.map θ.comparison)) :=
    (isIso_homMk_iff_nonempty_invStruct (e.map θ.comparison)).2 ⟨inv.map θ.comparison⟩
  have hCart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map
    (arrowEndpoint θ.target 1) (e.map θ.comparison)).1 hImgIso).1
  have hEq : SSet.yonedaEquiv.symm (e.map θ.comparison).edge = α ≫ θ.comparison := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rwa [hEq] at hCart

/-- **HTT Remark 6.3.5.23 (Composition stability of universal morphisms).**
For any 2-simplex `σ : Δ[2] ⟶ E`, if its first edge (`d₂`) and second edge (`d₀`) are universal
at `θ`, then their composite edge (`d₁`) is universal at `θ`. -/
theorem isUniversalAt_of_comp {E : SSet.{v}} (θ : BaseChangeTransformation E)
    (σ : (Δ[2] : SSet.{v}) ⟶ E)
    (h0 : IsUniversalAt θ (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h1 : IsUniversalAt θ (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversalAt θ (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let : θ.target.Quasicategory := θ.quasicategory
  let : InnerFibration (arrowEndpoint θ.target 1) := arrowTarget_innerFibration
  rw [isUniversalAt_iff_isCartesianEdge] at h0 h1 ⊢
  have hComp := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
    (arrowEndpoint θ.target 1) (σ ≫ θ.comparison) (by simpa only [Category.assoc] using h1)
  exact hComp.1 (by simpa only [Category.assoc] using h0)

/-- Equivalences are universal across any family of base-change transformations. -/
theorem isUniversal_of_isIso {E : SSet.{v}} [E.Quasicategory] {I : Type w}
    (Θ : I → BaseChangeTransformation E) {α : (Δ[1] : SSet.{v}) ⟶ E}
    (hα : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv α)))) :
    IsUniversal Θ α :=
  fun i ↦ isUniversalAt_of_isIso (Θ i) hα

/-- Universal morphisms are closed under composition across any family of base-change
transformations. -/
theorem isUniversal_of_comp {E : SSet.{v}} {I : Type w}
    (Θ : I → BaseChangeTransformation E) (σ : (Δ[2] : SSet.{v}) ⟶ E)
    (h0 : IsUniversal Θ (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h1 : IsUniversal Θ (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsUniversal Θ (stdSimplex.δ (1 : Fin 3) ≫ σ) :=
  fun i ↦ isUniversalAt_of_comp (Θ i) σ (h0 i) (h1 i)

/-- A diagram `p : K ⟶ E` sends every edge of `K` to a universal morphism at `θ` if and only if
the induced transformation `p ≫ θ.comparison : K ⟶ Fun(Δ¹, θ.target)` is Cartesian. -/
theorem isCartesianTransformation_comp_iff_forall_isUniversalAt {K E : SSet.{v}}
    (θ : BaseChangeTransformation E) (p : K ⟶ E) :
    IsCartesianTransformation (p ≫ θ.comparison) ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ K, IsUniversalAt θ (e ≫ p) := by
  simp only [IsCartesianTransformation, IsUniversalAt, Category.assoc]

/-- **HTT Remark 6.3.5.24 (Cone-level Cartesian transformation).**
Given a diagram cone `p : K▷ ⟶ E` whose source and target images under `θ` are colimit diagrams
in `θ.target`, if `θ.target` has colimit descent of shape `K` and every edge of `K` maps to a
universal morphism at `θ`, then the entire cone transformation `p ≫ θ.comparison` is Cartesian. -/
theorem isCartesianTransformation_cone_of_universalEdges {K E : SSet.{v}}
    (θ : BaseChangeTransformation E) (p : simplicialRightCone K ⟶ E)
    (hDesc : HasColimitDescentOfShape K θ.target)
    (h0 : IsColimitDiagram (p ≫ θ.sourceFunctor))
    (h1 : IsColimitDiagram (p ≫ θ.targetFunctor))
    (hEdges : ∀ e : (Δ[1] : SSet.{v}) ⟶ K,
      IsUniversalAt θ (e ≫ simplicialRightConeDiagram.app K ≫ p)) :
    IsCartesianTransformation (p ≫ θ.comparison) := by
  apply hDesc (p ≫ θ.comparison)
  · exact (congrArg IsColimitDiagram (Category.assoc p θ.comparison _)).mpr h0
  · exact (congrArg IsColimitDiagram (Category.assoc p θ.comparison _)).mpr h1
  · rw [← Category.assoc]
    exact (isCartesianTransformation_comp_iff_forall_isUniversalAt θ _).2 hEdges

/-- **HTT Remark 6.3.5.24 (Single base-change transformation).**
Under the hypotheses of `isCartesianTransformation_cone_of_universalEdges`, every colimit leg
`colimitLeg p v : p(v) ⟶ colim p` is universal at `θ`. -/
theorem isUniversalAt_colimitLeg {K E : SSet.{v}}
    (θ : BaseChangeTransformation E) (p : simplicialRightCone K ⟶ E)
    (hDesc : HasColimitDescentOfShape K θ.target)
    (h0 : IsColimitDiagram (p ≫ θ.sourceFunctor))
    (h1 : IsColimitDiagram (p ≫ θ.targetFunctor))
    (hEdges : ∀ e : (Δ[1] : SSet.{v}) ⟶ K,
      IsUniversalAt θ (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalAt θ (colimitLeg p v) := by
  have hCart := isCartesianTransformation_cone_of_universalEdges θ p hDesc h0 h1 hEdges
  simpa only [IsUniversalAt, colimitLeg, Category.assoc] using hCart (rightConeLegEdge K v)

/-- **HTT Remark 6.3.5.24 (Full family statement).**
Let `p : K▷ ⟶ E` be a `u`-small colimit diagram (`IsColimitDiagram p`), and let `Θ` be a family
of base-change transformations whose targets satisfy `u`-small colimit descent (Theorem 6.1.3.9)
and whose source and target functors preserve `u`-small colimits (Remark 6.3.5.18 and
Lemma 6.3.5.21). If for every edge `e : Δ[1] ⟶ K` the induced morphism `p(v) ⟶ p(v')` is
universal, then every colimit leg `colimitLeg p v : p(v) ⟶ colim p` is universal. -/
theorem isUniversal_colimitLeg {K E : SSet.{v}} [FunctorToTypes.Small.{u} K]
    {I : Type w} (Θ : I → BaseChangeTransformation E)
    (hDesc : ∀ i : I, HasSmallColimitDescent.{u} (Θ i).target)
    (hSrc : ∀ i : I, PresheafAmbient.PreservesSmallColimits.{u} (Θ i).sourceFunctor)
    (hTgt : ∀ i : I, PresheafAmbient.PreservesSmallColimits.{u} (Θ i).targetFunctor)
    (p : simplicialRightCone K ⟶ E) (hp : IsColimitDiagram p)
    (hEdges : ∀ e : (Δ[1] : SSet.{v}) ⟶ K,
      IsUniversal Θ (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversal Θ (colimitLeg p v) :=
  fun i ↦ isUniversalAt_colimitLeg (Θ i) p (hDesc i K) (hSrc i p hp) (hTgt i p hp)
    (fun e ↦ hEdges e i) v

/-- **Unconditional pushout specialization of HTT Remark 6.3.5.24 in `spaces.{u}`.**
Using unconditional pushout descent in `spaces.{u}` (`hasColimitDescentOfShape_horn20_spaces`,
from HTT Lemma 6.1.3.14), any pushout cone `p : (Λ²₀)▷ ⟶ E` whose source and target images in
`spaces.{u}` are pushout cones and whose span edges are universal has universal colimit legs at
every vertex of `Λ²₀`. -/
theorem isUniversalAt_colimitLeg_horn20_spaces {E : SSet.{u + 1}}
    (θ : BaseChangeTransformation E) (hTgt : θ.target = spaces.{u})
    (p : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ E)
    (h0 : IsColimitDiagram (p ≫ θ.sourceFunctor))
    (h1 : IsColimitDiagram (p ≫ θ.targetFunctor))
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 0] : SSet.{u + 1}),
      IsUniversalAt θ (e ≫ simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ p))
    (v : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌) :
    IsUniversalAt θ (colimitLeg p v) := by
  have hDesc : HasColimitDescentOfShape (Λ[2, 0] : SSet.{u + 1}) θ.target :=
    hTgt ▸ hasColimitDescentOfShape_horn20_spaces
  exact isUniversalAt_colimitLeg θ p hDesc h0 h1 hEdges v

end

end HigherToposTheory.RepresentableToposSheaves
