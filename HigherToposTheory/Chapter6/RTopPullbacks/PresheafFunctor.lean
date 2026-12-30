module

public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import HigherToposTheory.Chapter3.CatInfinityOpposite
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
public import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
public import HigherToposTheory.Chapter6.SheafPushforwardCriterion

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.RealizationSingularYoneda
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.LiteralPresentability
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.ToposFilteredColimits
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Enriched presheaf restriction functor and strict exponential swap for `RTop`

This module constructs the contravariant presheaf functor and strict exponential swap used for
[HTT Proposition 6.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=631):

1. `catInfinityRex.{u}`: the subcategory of `catInfinity.{u}` of small quasicategories admitting
   finite colimits and right exact functors, together with the equivalence
   `catInfinityLex.{u} ≃ catInfinityRex.{u}` induced by `catInfinityOpposite`.
2. `covPresheaves A := Fun(A↑, 𝒮)` (equal definitionally to `printedPresheaves C` when `A = Cᵒᵖ`)
   and the strict enriched functor
   `covPresheafEnrichedFunctor : O(coherentYonedaLift catInfinityRexSimplicial) ⟶ rTopSimplicial`,
   whose coherent nerve `covPresheafNerveFunctor` sends right exact functors `f : A ⟶ B` to
   geometric morphisms `covPresheafRestriction f : covPresheaves B ⟶ covPresheaves A`.
3. For every ∞-topos `T`, the strict exponential swap `expSwap T A` identifies
   `Hom_{rTopSimplicial}(T, covPresheaves A)` strictly and naturally in `A` with
   `ulift (Core(Fun^{rex}(A↑, corepTopos hT)))`, where `corepTopos hT ≃ Tᵒᵖ` is the essential image
   of the locally small co-Yoneda embedding `Tᵒᵖ ⟶ Fun(T, 𝒮)`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

universe u v

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-- Small-to-large universe lift functor on simplicial sets. -/
abbrev U1 := SSet.uliftFunctor.{u + 1, u}

/-- Large-to-extra-large universe lift functor on simplicial sets. -/
abbrev U2 := SSet.uliftFunctor.{u + 2, u + 1}

/-- Double-opposite isomorphism `A.op.op ≅ A` with explicit endpoints. -/
def opOpIso (A : SSet.{v}) : A.op.op ≅ A :=
  opFunctorCompOpFunctorIso.app A

/-! ### Section 1: `catInfinityRex` and equivalence with `catInfinityLex` -/

theorem isRightExact_id (C : SSet.{v}) [C.Quasicategory] : IsRightExact (𝟙 C) :=
  isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (𝟙 C)

theorem isRightExact_iff_op {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    IsRightExact f ↔ IsLeftExact (opFunctor.map f) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : A.op.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  rw [show IsLeftExact (opFunctor.map f) ↔ IsRightExact (opFunctor.map (opFunctor.map f)) from
    isKappaLeftExact_iff_op (opFunctor.map f) Cardinal.aleph0.{v}]
  have hNat : opFunctor.map (opFunctor.map f) =
      (opOpIso A).hom ≫ f ≫ (opOpIso B).inv :=
    (Iso.eq_comp_inv _).2 (opFunctorCompOpFunctorIso.hom.naturality f)
  constructor
  · intro hf
    rw [hNat]
    exact (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (opOpIso A).hom).comp
      (hf.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (opOpIso B).inv))
  · intro h
    have h' : f = (opOpIso A).inv ≫
        opFunctor.map (opFunctor.map f) ≫ (opOpIso B).hom := by
      rw [hNat, ← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [h']
    exact (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (opOpIso A).inv).comp
      (h.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (opOpIso B).hom))

theorem isRightExact_iff_of_areHomotopic {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) : IsRightExact f ↔ IsRightExact g :=
  isKappaRightExact_iff_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)

theorem isRightExact_of_categoricalEquivalences {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) : IsRightExact f :=
  isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0 hf

theorem admitsFiniteColimits_iff_admitsFiniteLimits_op (A : SSet.{v}) [A.Quasicategory] :
    AdmitsFiniteColimits A ↔ AdmitsFiniteLimits A.op := by
  let : A.op.Quasicategory := quasicategory_op
  let : A.op.op.Quasicategory := quasicategory_op
  change AdmitsFiniteColimits A ↔ AdmitsFiniteColimits A.op.op
  let e : A.op.op ≅ A := opFunctorCompOpFunctorIso.app A
  constructor
  · intro h K _ d
    obtain ⟨q, hq, hlim⟩ := h K (d ≫ e.hom)
    refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) q).2 hlim⟩
    rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h K _ d
    obtain ⟨q, hq, hlim⟩ := h K (d ≫ e.inv)
    refine ⟨q ≫ e.hom, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) q).2 hlim⟩
    rw [← Category.assoc, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem admitsFiniteColimits_iff_of_categoricalEquivalences {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : categoricalEquivalences f) :
    AdmitsFiniteColimits A ↔ AdmitsFiniteColimits B := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  have hfop : categoricalEquivalences (opFunctor.map f) := (categoricalEquivalences_op_iff f).2 hf
  rw [admitsFiniteColimits_iff_admitsFiniteLimits_op A,
    admitsFiniteColimits_iff_admitsFiniteLimits_op B]
  exact admitsFiniteLimits_iff_of_categoricalEquivalences hfop

/-- The subcategory `Cat_∞^{rex} ⊆ Cat_∞` of small quasicategories admitting finite colimits and
right exact functors. -/
def catInfinityRex : (catInfinity.{u}).Subcomplex :=
  catInfinitySubcategory (fun C : SmallQuasicategory.{u} ↦ AdmitsFiniteColimits C.1)
    (fun _ _ f ↦ IsRightExact f)

theorem catInfinityRex_isSimplicialSubcategoryData :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u})
      (fun C : SmallQuasicategory.{u} ↦ AdmitsFiniteColimits C.1)
      (catInfinity.vertexPredicate (fun _ _ f ↦ IsRightExact f)) :=
  catInfinity.isSimplicialSubcategoryData
    (fun C _ ↦ by let := C.2; exact isRightExact_id C.1)
    (fun _ _ _ _ _ hf hg ↦ hf.comp hg)

/-- The simplicial category of small quasicategories with finite colimits and right exact functors. -/
abbrev catInfinityRexSimplicial : SmallSimplicialCategory.{u + 1} :=
  catInfinityRex_isSimplicialSubcategoryData.{u}.simplicialSubcategory

/-- Canonical isomorphism `N(catInfinityRexSimplicial) ≅ catInfinityRex`. -/
def catInfinityRexNerveIso :
    simplicialNerveFunctor.obj catInfinityRexSimplicial.{u} ≅
      (catInfinityRex.{u} : SSet.{u + 1}) :=
  catInfinityRex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryNerveIso

theorem catInfinityRexNerveIso_hom_ι :
    catInfinityRexNerveIso.{u}.hom ≫ catInfinityRex.{u}.ι =
      simplicialNerveFunctor.map
        catInfinityRex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryInclusion :=
  catInfinityRex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryNerveIso_hom_ι

/-- The full subcomplex of right exact functors `Fun^{rex}(A, B) ⊆ Fun(A, B)`. -/
def rexFunctors (A B : SSet.{v}) : ((ihom A).obj B).Subcomplex :=
  fullSubcategory ((ihom A).obj B) fun v ↦
    IsRightExact ((SSet.functionSpaceVertexEquiv A B).symm (HomotopyCategory.objEquiv v))

/-- The largest Kan complex inside `Fun^{rex}(A, B)`. -/
abbrev rexFunctorCore (A B : SSet.{v}) : SSet.{v} :=
  (equivalenceCore (rexFunctors A B : SSet.{v}) : SSet.{v})

theorem kanComplex_rexFunctorCore (A B : SSet.{v}) [B.Quasicategory] :
    (rexFunctorCore A B).KanComplex := by
  let : ((ihom A).obj B).Quasicategory := quasicategory_ihom A B
  let : (rexFunctors A B : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  exact equivalenceCore_kanComplex _

private theorem isIso_homMk_mk'_iff' {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) : IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact Iff.rfl

private theorem mem_rexFunctors_zero {A B : SSet.{v}} (v : ((ihom A).obj B) _⦋0⦌) :
    v ∈ (rexFunctors A B).obj (op ⦋0⦌) ↔
      IsRightExact ((SSet.functionSpaceVertexEquiv A B).symm v) := by
  rw [rexFunctors, mem_fullSubcategory_obj_zero]
  rfl

/-- Inclusion of `U1(Core(Fun^{rex}(A, B)))` into `U1(Core(Fun(A, B)))`. -/
def rexCoreInclusion (A B : SSet.{u}) :
    U1.obj (rexFunctorCore A B) ⟶ U1.obj (equivalenceCore ((ihom A).obj B) : SSet.{u}) :=
  U1.map (equivalenceCoreMap (rexFunctors A B).ι)

private theorem mono_rexCoreInclusion (A B : SSet.{u}) : Mono (rexCoreInclusion A B) := by
  have h1 : Mono (equivalenceCoreMap (rexFunctors A B).ι) := by
    have h := equivalenceCoreMap_ι (rexFunctors A B).ι
    have hm : Mono ((equivalenceCore (rexFunctors A B : SSet.{u})).ι ≫ (rexFunctors A B).ι) :=
      mono_comp _ _
    rw [← h] at hm
    exact mono_of_mono (equivalenceCoreMap (rexFunctors A B).ι)
      (equivalenceCore ((ihom A).obj B)).ι
  exact U1.map_mono _

private theorem mem_range_rexCoreInclusion_iff (A B : SSet.{u}) [B.Quasicategory]
    {n : SimplexCategoryᵒᵖ} (x : (U1.obj (equivalenceCore ((ihom A).obj B) : SSet.{u})).obj n) :
    x ∈ (Subcomplex.range (rexCoreInclusion A B)).obj n ↔
      x.down.val ∈ (rexFunctors A B).obj n := by
  let : ((ihom A).obj B).Quasicategory := quasicategory_ihom A B
  let : (rexFunctors A B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro hx
    refine ⟨ULift.up ⟨⟨x.down.val, hx⟩, fun θ ↦ ?_⟩, rfl⟩
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨_, rfl⟩ _ ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)

private theorem exists_rexHomIso (X Y : catInfinityRexSimplicial.{u}) :
    ∃ e : (X ⟶[SSet.{u + 1}] Y) ≅ U1.obj (rexFunctorCore X.1.1 Y.1.1),
      e.hom ≫ rexCoreInclusion X.1.1 Y.1.1 =
        (vertexSpannedSubcomplex (catInfinity.vertexPredicate (fun _ _ g ↦ IsRightExact g)
          X.1 Y.1)).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom := by
  let : Y.1.1.Quasicategory := Y.1.2
  let V := vertexSpannedSubcomplex (catInfinity.vertexPredicate (fun _ _ g ↦ IsRightExact g) X.1 Y.1)
  let f : (V : SSet.{u + 1}) ⟶ U1.obj (equivalenceCore ((ihom X.1.1).obj Y.1.1) : SSet.{u}) :=
    V.ι ≫ (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom
  have hfMono : Mono f := by
    have : Mono (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom := IsIso.mono_of_iso _
    have : Mono V.ι := inferInstance
    exact @mono_comp _ _ _ _ _ _ this _ ‹_›
  have hRange : Subcomplex.range f = Subcomplex.range (rexCoreInclusion X.1.1 Y.1.1) := by
    have key : ∀ v : (X.1 ⟶[SSet.{u + 1}] Y.1) _⦋0⦌,
        IsRightExact (catInfinity.homVertexEquiv X.1 Y.1 v) ↔
        ((catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom.app (op ⦋0⦌) v).down.val ∈
          (rexFunctors X.1.1 Y.1.1).obj (op ⦋0⦌) := by
      intro v
      rw [homIsoULift_app_vertex, mem_rexFunctors_zero]
      exact (iff_of_eq (congrArg IsRightExact (Equiv.symm_apply_apply _ _))).symm
    obtain ⟨P, hP⟩ : ∃ P : ObjectProperty ((ihom X.1.1).obj Y.1.1).HomotopyCategory,
        rexFunctors X.1.1 Y.1.1 = fullSubcategory ((ihom X.1.1).obj Y.1.1) P := ⟨_, rfl⟩
    have key' : ∀ {n : SimplexCategoryᵒᵖ} (y : (X.1 ⟶[SSet.{u + 1}] Y.1).obj n),
        y ∈ V.obj n ↔
          ((catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom.app n y).down.val ∈
            (rexFunctors X.1.1 Y.1.1).obj n := by
      intro n y
      rw [hP]
      refine forall_congr' fun i ↦ (key _).trans ?_
      rw [hP]
      refine Iff.trans (iff_of_eq ?_) (mem_fullSubcategory_obj_zero P _)
      exact congrArg (fun t ↦ t.down.val ∈ (fullSubcategory _ P).obj (op ⦋0⦌))
        (NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom i.op y)
    ext n x
    refine Iff.trans ?_ (mem_range_rexCoreInclusion_iff X.1.1 Y.1.1 x).symm
    constructor
    · rintro ⟨y, rfl⟩
      exact (key' y.val).1 y.property
    · intro hx
      let y : (X.1 ⟶[SSet.{u + 1}] Y.1).obj n :=
        (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).inv.app n x
      have hyx : (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom.app n y = x := by
        change ((catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).inv.app n ≫
          (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom.app n) x = x
        rw [← NatTrans.comp_app, Iso.inv_hom_id]; rfl
      rw [← hyx] at hx
      exact ⟨⟨y, (key' y).2 hx⟩, hyx⟩
  have := mono_rexCoreInclusion X.1.1 Y.1.1
  let e : (V : SSet.{u + 1}) ≅ U1.obj (rexFunctorCore X.1.1 Y.1.1) :=
    asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso hRange ≪≫
      (asIso (Subcomplex.toRange (rexCoreInclusion X.1.1 Y.1.1))).symm
  refine ⟨e, ?_⟩
  change Subcomplex.toRange f ≫ (Subcomplex.eqToIso hRange).hom ≫
    (asIso (Subcomplex.toRange (rexCoreInclusion X.1.1 Y.1.1))).inv ≫
      rexCoreInclusion X.1.1 Y.1.1 = f
  have h1 : (asIso (Subcomplex.toRange (rexCoreInclusion X.1.1 Y.1.1))).inv ≫
      rexCoreInclusion X.1.1 Y.1.1 = (Subcomplex.range (rexCoreInclusion X.1.1 Y.1.1)).ι := by
    rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι _).symm
  rw [h1, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

/-- Mapping-space identification for `catInfinityRexSimplicial`. -/
@[no_expose] def catInfinityRexHomIso (X Y : catInfinityRexSimplicial.{u}) :
    (X ⟶[SSet.{u + 1}] Y) ≅ U1.obj (rexFunctorCore X.1.1 Y.1.1) :=
  (exists_rexHomIso X Y).choose

theorem catInfinityRexHomIso_hom_comp (X Y : catInfinityRexSimplicial.{u}) :
    (catInfinityRexHomIso X Y).hom ≫ rexCoreInclusion X.1.1 Y.1.1 ≫
        U1.map (equivalenceCore ((ihom X.1.1).obj Y.1.1)).ι ≫
        simplicialULiftExpComparison.{u, u + 1} X.1.1 Y.1.1 =
      (vertexSpannedSubcomplex (catInfinity.vertexPredicate (fun _ _ g ↦ IsRightExact g)
        X.1 Y.1)).ι ≫ catInfinity.homInclusion X.1 Y.1 := by
  have h : (catInfinityRexHomIso X Y).hom ≫ rexCoreInclusion X.1.1 Y.1.1 =
      (vertexSpannedSubcomplex (catInfinity.vertexPredicate (fun _ _ g ↦ IsRightExact g)
        X.1 Y.1)).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X.1 Y.1).hom :=
    (exists_rexHomIso X Y).choose_spec
  rw [reassoc_of% h]
  exact congrArg ((vertexSpannedSubcomplex _).ι ≫ ·)
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp X.1 Y.1)

theorem kanComplex_catInfinityRexSimplicial_hom (X Y : catInfinityRexSimplicial.{u}) :
    (X ⟶[SSet.{u + 1}] Y).KanComplex := by
  let : Y.1.1.Quasicategory := Y.1.2
  let : (rexFunctorCore X.1.1 Y.1.1).KanComplex := kanComplex_rexFunctorCore X.1.1 Y.1.1
  let : (U1.obj (rexFunctorCore X.1.1 Y.1.1)).KanComplex := inferInstance
  exact kanComplex_of_iso (catInfinityRexHomIso X Y).symm

theorem quasicategory_catInfinityRex : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := by
  let : (simplicialNerveFunctor.obj catInfinityRexSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})
      _ _ kanComplex_catInfinityRexSimplicial_hom
  exact quasicategory_of_iso catInfinityRexNerveIso.{u}

private theorem isIso_homMk_of_kanComplex {Z : SSet.{v}} [Z.KanComplex] (e : Z _⦋1⦌) :
    IsIso (homMk (Edge.mk' e)) := by
  obtain ⟨g, hg⟩ := (bijective_comp_equivalenceCore_ι Z Z).2 (𝟙 Z)
  have hmem : e ∈ (SSet.equivalenceCore Z).obj (op ⦋1⦌) := by
    have h1 := congrArg (fun f ↦ f.app (op ⦋1⦌) e) hg
    change (g.app (op ⦋1⦌) e).1 = e at h1
    rw [← h1]
    exact (g.app (op ⦋1⦌) e).2
  exact (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' e)).mp hmem

private theorem quasicategory_tensor (S T : SSet.{v}) [S.Quasicategory] [T.Quasicategory] :
    (S ⊗ T).Quasicategory :=
  quasicategory_of_innerFibration (snd S T)

theorem quasicategory_catInfinityLex : (catInfinityLex.{u} : SSet.{u + 1}).Quasicategory := by
  have : InnerFibration catInfinityLex.{u}.ι := innerFibration_catInfinityLex_ι
  exact quasicategory_of_innerFibration catInfinityLex.{u}.ι

private theorem areHomotopic_op {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  let : (coherentIso.{v}).KanComplex := coherentIso_kanComplex
  let : (coherentIso.{v}.op).KanComplex := inferInstance
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  have hwc : IsWeaklyContractible coherentIso.{v}.op :=
    (isWeaklyContractible_op_iff coherentIso.{v}).2 coherentIso_isWeaklyContractible
  have hne : opObjEquiv.symm coherentIso.x₀ ≠ opObjEquiv.symm coherentIso.x₁ :=
    fun heq ↦ coherentIso_x₀_ne_x₁ (opObjEquiv.symm.injective heq)
  let p : A.op ⊗ coherentIso.{v}.op ⟶ (A ⊗ coherentIso.{v}).op :=
    { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom hwc hne _ _).2
    ⟨p ≫ opFunctor.map H, ?_, ?_⟩
  · rw [← h0, CategoryTheory.Functor.map_comp, ← Category.assoc]
    refine congrArg (· ≫ opFunctor.map H) ?_
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
  · rw [← h1, CategoryTheory.Functor.map_comp, ← Category.assoc]
    refine congrArg (· ≫ opFunctor.map H) ?_
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl

private theorem areHomotopic_op_iff {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B} :
    AreHomotopic (opFunctor.map f) (opFunctor.map g) ↔ AreHomotopic f g := by
  let : B.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  refine ⟨fun h ↦ ?_, areHomotopic_op⟩
  have h2 := areHomotopic_op h
  have hf : f = (opOpIso A).inv ≫ opFunctor.map (opFunctor.map f) ≫ (opOpIso B).hom := by
    have hn := opFunctorCompOpFunctorIso.hom.naturality f
    change opFunctor.map (opFunctor.map f) ≫ (opOpIso B).hom = (opOpIso A).hom ≫ f at hn
    rw [hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hg : g = (opOpIso A).inv ≫ opFunctor.map (opFunctor.map g) ≫ (opOpIso B).hom := by
    have hn := opFunctorCompOpFunctorIso.hom.naturality g
    change opFunctor.map (opFunctor.map g) ≫ (opOpIso B).hom = (opOpIso A).hom ≫ g at hn
    rw [hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hf, hg]
  exact (h2.comp_right (opOpIso B).hom).comp_left (opOpIso A).inv

private theorem isLeftExact_iff_of_areHomotopic' {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) :
    IsLeftExact f ↔ IsLeftExact g := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact f Cardinal.aleph0 ↔ IsKappaLeftExact g Cardinal.aleph0
  rw [isKappaLeftExact_iff_op f _, isKappaLeftExact_iff_op g _]
  exact isRightExact_iff_of_areHomotopic (areHomotopic_op h)

private theorem areHomotopic_coherentIso {K : SSet.{v}} (f g : K ⟶ coherentIso.{v}) :
    AreHomotopic f g := by
  classical
  let : (coherentIso.{v}).KanComplex := coherentIso_kanComplex
  let endpoints : (coherentIso.{v}).Subcomplex :=
    Subcomplex.ofSimplex coherentIso.x₀ ⊔ Subcomplex.ofSimplex coherentIso.x₁
  let i : K ⊗ (endpoints : SSet.{v}) ⟶ K ⊗ coherentIso.{v} := K ◁ endpoints.ι
  have hiMono : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨a₁, ⟨b₁, hb₁⟩⟩ ⟨a₂, ⟨b₂, hb₂⟩⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  let u : K ⊗ (endpoints : SSet.{v}) ⟶ coherentIso.{v} :=
    { app := fun d ↦ TypeCat.ofHom fun (x : (K ⊗ (endpoints : SSet.{v})).obj d) ↦
        if x.2.1 ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj d then f.app d x.1 else g.app d x.1
      naturality := by
        intro d e θ
        apply ConcreteCategory.hom_ext
        rintro ⟨a, ⟨b, hb⟩⟩
        change (if (coherentIso.{v}.map θ b) ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj e
            then f.app e (K.map θ a) else g.app e (K.map θ a)) =
          coherentIso.{v}.map θ
            (if b ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj d then f.app d a else g.app d a)
        have hIff : coherentIso.{v}.map θ b ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj e ↔
            b ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj d := by
          constructor
          · intro hθ
            rcases hb with h0 | h1
            · exact h0
            · exfalso
              obtain ⟨φ, hφ⟩ := hθ
              obtain ⟨ψ, hψ⟩ := h1
              have hEq : coherentIso.x₀ = coherentIso.x₁ := by
                have hA' : coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ e.unop 0).op
                    (coherentIso.{v}.map θ b) = coherentIso.x₀ := by
                  rw [← hφ]
                  change (coherentIso.{v}.map φ ≫
                    coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ e.unop 0).op) coherentIso.x₀ = _
                  rw [← CategoryTheory.Functor.map_comp,
                    Subsingleton.elim (φ ≫ (SimplexCategory.const ⦋0⦌ e.unop 0).op) (𝟙 (op ⦋0⦌)),
                    CategoryTheory.Functor.map_id]; rfl
                have hB' : coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ e.unop 0).op
                    (coherentIso.{v}.map θ b) = coherentIso.x₁ := by
                  rw [← hψ]
                  change (coherentIso.{v}.map ψ ≫ coherentIso.{v}.map θ ≫
                    coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ e.unop 0).op) coherentIso.x₁ = _
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
                    Subsingleton.elim (ψ ≫ θ ≫ (SimplexCategory.const ⦋0⦌ e.unop 0).op) (𝟙 (op ⦋0⦌)),
                    CategoryTheory.Functor.map_id]; rfl
                exact hA'.symm.trans hB'
              exact coherentIso_x₀_ne_x₁ hEq
          · intro h0
            exact (Subcomplex.ofSimplex coherentIso.x₀).map θ h0
        by_cases h0 : b ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj d
        · have h0' : coherentIso.{v}.map θ b ∈ (Subcomplex.ofSimplex coherentIso.x₀).obj e := hIff.2 h0
          rw [ite_eq_left_iff.2 fun h ↦ (h h0').elim, ite_eq_left_iff.2 fun h ↦ (h h0).elim]
          exact ConcreteCategory.congr_hom (NatTrans.naturality f θ) a
        · have h0' : coherentIso.{v}.map θ b ∉ (Subcomplex.ofSimplex coherentIso.x₀).obj e :=
            fun h ↦ h0 (hIff.1 h)
          rw [ite_eq_right_iff.2 fun h ↦ (h0' h).elim, ite_eq_right_iff.2 fun h ↦ (h0 h).elim]
          exact ConcreteCategory.congr_hom (NatTrans.naturality g θ) a }
  have hrlp := SSet.coherentIso.rlp_terminal_from i (MorphismProperty.monomorphisms.infer_property i)
  have hsq : CommSq u i (terminal.from (coherentIso.{v})) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let H : K ⊗ coherentIso.{v} ⟶ coherentIso.{v} := hsq.lift
  have hH : i ≫ H = u := hsq.fac_left
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).2 ⟨H, ?_, ?_⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    have h0mem : (SSet.const coherentIso.x₀ : K ⟶ coherentIso.{v}).app d a ∈
        (Subcomplex.ofSimplex coherentIso.x₀).obj d :=
      ⟨(SimplexCategory.const d.unop ⦋0⦌ 0).op, rfl⟩
    have hpt : (lift (𝟙 K) (SSet.const coherentIso.x₀)).app d a =
        i.app d (a, ⟨_, Or.inl h0mem⟩) := rfl
    change H.app d ((lift (𝟙 K) (SSet.const coherentIso.x₀)).app d a) = f.app d a
    rw [hpt, show H.app d (i.app d (a, ⟨_, Or.inl h0mem⟩)) = u.app d (a, ⟨_, Or.inl h0mem⟩) from
      ConcreteCategory.congr_hom (NatTrans.congr_app hH d) _]
    change (if (SSet.const coherentIso.x₀ : K ⟶ coherentIso.{v}).app d a ∈
      (Subcomplex.ofSimplex coherentIso.x₀).obj d then f.app d a else g.app d a) = f.app d a
    exact ite_eq_left_iff.2 fun h ↦ (h h0mem).elim
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    have h1mem : (SSet.const coherentIso.x₁ : K ⟶ coherentIso.{v}).app d a ∈
        (Subcomplex.ofSimplex coherentIso.x₁).obj d :=
      ⟨(SimplexCategory.const d.unop ⦋0⦌ 0).op, rfl⟩
    have hnot0 : (SSet.const coherentIso.x₁ : K ⟶ coherentIso.{v}).app d a ∉
        (Subcomplex.ofSimplex coherentIso.x₀).obj d := by
      rintro ⟨φ, hφ⟩
      have hA : coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
          ((SSet.const coherentIso.x₁ : K ⟶ coherentIso.{v}).app d a) = coherentIso.x₀ := by
        rw [← hφ]
        change (coherentIso.{v}.map φ ≫
          coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) coherentIso.x₀ = _
        rw [← CategoryTheory.Functor.map_comp,
          Subsingleton.elim (φ ≫ (SimplexCategory.const ⦋0⦌ d.unop 0).op) (𝟙 (op ⦋0⦌)),
          CategoryTheory.Functor.map_id]; rfl
      have hB : coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
          ((SSet.const coherentIso.x₁ : K ⟶ coherentIso.{v}).app d a) = coherentIso.x₁ := by
        change (coherentIso.{v}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫
          coherentIso.{v}.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) coherentIso.x₁ = _
        rw [← CategoryTheory.Functor.map_comp,
          Subsingleton.elim ((SimplexCategory.const d.unop ⦋0⦌ 0).op ≫
            (SimplexCategory.const ⦋0⦌ d.unop 0).op) (𝟙 (op ⦋0⦌)),
          CategoryTheory.Functor.map_id]; rfl
      exact coherentIso_x₀_ne_x₁ (hA.symm.trans hB)
    have hpt : (lift (𝟙 K) (SSet.const coherentIso.x₁)).app d a =
        i.app d (a, ⟨_, Or.inr h1mem⟩) := rfl
    change H.app d ((lift (𝟙 K) (SSet.const coherentIso.x₁)).app d a) = g.app d a
    rw [hpt, show H.app d (i.app d (a, ⟨_, Or.inr h1mem⟩)) = u.app d (a, ⟨_, Or.inr h1mem⟩) from
      ConcreteCategory.congr_hom (NatTrans.congr_app hH d) _]
    change (if (SSet.const coherentIso.x₁ : K ⟶ coherentIso.{v}).app d a ∈
      (Subcomplex.ofSimplex coherentIso.x₀).obj d then f.app d a else g.app d a) = g.app d a
    exact ite_eq_right_iff.2 fun h ↦ (hnot0 h).elim

/-- Transport properties of an edge of `catInfinity.{u}` along a homotopy. -/
private theorem categoricalEquivalences_edgeFunctor_of_isIso {x y : catInfinity.{u} _⦋0⦌}
    (e : Edge x y) (he : IsIso (homMk e)) :
    categoricalEquivalences (LeftExactInfinityCategories.edgeFunctor e) := by
  let : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  let : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
  obtain ⟨eInv, heInv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk e))
  have h1 : homMk e ≫ homMk eInv = homMk (Edge.id x) := by
    rw [heInv, IsIso.hom_inv_id]; exact (HomotopyCategory.homMk_id x).symm
  have h2 : homMk eInv ≫ homMk e = homMk (Edge.id y) := by
    rw [heInv, IsIso.inv_hom_id]; exact (HomotopyCategory.homMk_id y).symm
  obtain ⟨cs1⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h1
  obtain ⟨cs2⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h2
  have ha1 := (areHomotopic_edgeFunctor_of_compStruct cs1).symm.trans
    (by rw [edgeFunctor_id x]; exact AreHomotopic.refl _)
  have ha2 := (areHomotopic_edgeFunctor_of_compStruct cs2).symm.trans
    (by rw [edgeFunctor_id y]; exact AreHomotopic.refl _)
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨LeftExactInfinityCategories.edgeFunctor eInv,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha2⟩

private theorem areHomotopic_edge_square {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (h : AreHomotopic e₁ e₂) :
    ∃ (α : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₁))).1 ⟶
        (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₂))).1)
      (β : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₁))).1 ⟶
        (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₂))).1),
      categoricalEquivalences α ∧ categoricalEquivalences β ∧
      AreHomotopic
        (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₁)) ≫ β)
        (α ≫ LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₂))) := by
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ e₁ e₂).1 h
  let sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u} :=
    (𝟙 Δ[1] ⊗ₘ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H
  have hsqTop : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq = e₁ := by
    rw [← hH0]; dsimp only [sq]; rw [← Category.assoc]
    congr 1
  have hsqBot : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq = e₂ := by
    rw [← hH1]; dsimp only [sq]; rw [← Category.assoc]
    congr 1
  let lEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq
  let rEdge : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq
  let a := (catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₁)
  let b := (catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₁)
  let c := (catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₂)
  let d := (catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₂)
  have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hla : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv lEdge) = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [a]; rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsqTop]
    have hk : stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hδ1]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq)
    rw [← Category.assoc _ _ sq, ← Category.assoc _ _ sq, hk]
  have hlc : (catInfinity.{u}).δ 0 (SSet.yonedaEquiv lEdge) = c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [c]; rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsqBot]
    have hk : stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hδ0, hδ1]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sq) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq)
    rw [← Category.assoc _ _ sq, ← Category.assoc _ _ sq, hk]
  have hrb : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv rEdge) = b := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [b]; rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsqTop]
    have hk : stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (0 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hδ0, hδ1]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq)
    rw [← Category.assoc _ _ sq, ← Category.assoc _ _ sq, hk]
  have hrd : (catInfinity.{u}).δ 0 (SSet.yonedaEquiv rEdge) = d := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [d]; rw [← stdSimplex.yonedaEquiv_δ_comp, ← hsqBot]
    have hk : stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) =
        stdSimplex.δ (0 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hδ0]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sq) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq)
    rw [← Category.assoc _ _ sq, ← Category.assoc _ _ sq, hk]
  let E₁ : Edge a b := Edge.mk' (SSet.yonedaEquiv e₁)
  let E₂ : Edge c d := Edge.mk' (SSet.yonedaEquiv e₂)
  let L : Edge a c := Edge.mk (SSet.yonedaEquiv lEdge) hla hlc
  let R : Edge b d := Edge.mk (SSet.yonedaEquiv rEdge) hrb hrd
  have hMapCohIso : ∀ (F : coherentIso.{u + 1} ⟶ catInfinity.{u}),
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ F)))) := by
    intro F
    have h0 : IsIso (homMk (Edge.mk' coherentIso.hom.edge)) :=
      isIso_homMk_of_kanComplex coherentIso.hom.edge
    have h1 := Functor.map_isIso (mapHomotopyCategory F) (homMk (Edge.mk' coherentIso.hom.edge))
    have hEq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ F) =
        ((Edge.mk' coherentIso.hom.edge).map F).edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hEq, isIso_homMk_mk'_iff']
    exact h1
  have hlIso : IsIso (homMk L) := by
    rw [← isIso_homMk_mk'_iff']
    have hfac : lEdge = SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) := by
      dsimp only [lEdge, sq]; rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro _; rfl)
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv lEdge)))
    rw [hfac]
    exact hMapCohIso _
  have hrIso : IsIso (homMk R) := by
    rw [← isIso_homMk_mk'_iff']
    have hfac : rEdge = SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H) := by
      dsimp only [rEdge, sq]; rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) ?_
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro _; rfl)
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv rEdge)))
    rw [hfac]
    exact hMapCohIso _
  have hlCat : categoricalEquivalences (LeftExactInfinityCategories.edgeFunctor L) :=
    categoricalEquivalences_edgeFunctor_of_isIso L hlIso
  have hrCat : categoricalEquivalences (LeftExactInfinityCategories.edgeFunctor R) :=
    categoricalEquivalences_edgeFunctor_of_isIso R hrIso
  have hS : IsSquareWithSides sq E₁ L R E₂ :=
    ⟨(Equiv.symm_apply_apply _ _).trans hsqTop.symm, Equiv.symm_apply_apply _ _,
     Equiv.symm_apply_apply _ _, (Equiv.symm_apply_apply _ _).trans hsqBot.symm⟩
  have hComp := hS.homMk_comp_eq
  obtain ⟨diag, hdiag⟩ := exists_edge_of_homotopyCategory_hom (homMk E₁ ≫ homMk R)
  obtain ⟨cs1⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hdiag.symm
  obtain ⟨cs2⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hComp.symm.trans hdiag.symm)
  exact ⟨LeftExactInfinityCategories.edgeFunctor L, LeftExactInfinityCategories.edgeFunctor R,
    hlCat, hrCat,
    (areHomotopic_edgeFunctor_of_compStruct cs1).symm.trans
      (areHomotopic_edgeFunctor_of_compStruct cs2)⟩

private theorem areHomotopic_edge_props {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}}
    (h : AreHomotopic e₁ e₂) :
    (∃ α : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₁))).1 ⟶
        (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₂))).1,
      categoricalEquivalences α) ∧
    (∃ β : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₁))).1 ⟶
        (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₂))).1,
      categoricalEquivalences β) ∧
    (IsRightExact (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₁))) ↔
      IsRightExact (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₂)))) ∧
    (IsLeftExact (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₁))) ↔
      IsLeftExact (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₂)))) := by
  obtain ⟨α, β, hα, hβ, hComm⟩ := areHomotopic_edge_square h
  let a := (catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₁)
  let b := (catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₁)
  let c := (catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₂)
  let d := (catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₂)
  let : (catInfinity.vertexEquiv a).1.Quasicategory := (catInfinity.vertexEquiv a).2
  let : (catInfinity.vertexEquiv b).1.Quasicategory := (catInfinity.vertexEquiv b).2
  let : (catInfinity.vertexEquiv c).1.Quasicategory := (catInfinity.vertexEquiv c).2
  let : (catInfinity.vertexEquiv d).1.Quasicategory := (catInfinity.vertexEquiv d).2
  have hRightExactIff : ∀ {X Y X' Y' : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
      [X'.Quasicategory] [Y'.Quasicategory] {f₁ : X ⟶ Y} {f₂ : X' ⟶ Y'}
      {u : X ⟶ X'} {v : Y ⟶ Y'} (hu : categoricalEquivalences u) (hv : categoricalEquivalences v)
      (hc : AreHomotopic (f₁ ≫ v) (u ≫ f₂)), IsRightExact f₁ ↔ IsRightExact f₂ := by
    intro X Y X' Y' _ _ _ _ f₁ f₂ u v hu hv hc
    have huEqv : SimplicialMap.IsCategoricalEquivalence u := .of_categoricalEquivalences _ hu
    obtain ⟨vInv, hv1, hv2⟩ := (categoricalEquivalences_iff_exists_inverse v).1 hv
    have hvInvCat : categoricalEquivalences vInv :=
      (categoricalEquivalences_iff_exists_inverse vInv).2 ⟨v, hv2, hv1⟩
    have hvInv : AreHomotopic (v ≫ vInv) (𝟙 Y) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv1
    constructor
    · intro h1
      exact (isKappaRightExact_comp_iff_of_isCategoricalEquivalence huEqv _).1
        ((isRightExact_iff_of_areHomotopic hc).1
          (h1.comp (isRightExact_of_categoricalEquivalences hv)))
    · intro h2
      have h1v : IsRightExact (f₁ ≫ v) :=
        (isRightExact_iff_of_areHomotopic hc).2
          ((isRightExact_of_categoricalEquivalences hu).comp h2)
      have h1' : IsRightExact (f₁ ≫ v ≫ vInv) := by
        rw [← Category.assoc]
        exact h1v.comp (isRightExact_of_categoricalEquivalences hvInvCat)
      have h1'' : AreHomotopic (f₁ ≫ v ≫ vInv) f₁ := by
        simpa only [Category.comp_id] using hvInv.comp_left f₁
      exact (isRightExact_iff_of_areHomotopic h1'').1 h1'
  refine ⟨⟨α, hα⟩, ⟨β, hβ⟩, hRightExactIff hα hβ hComm, ?_⟩
  let : (catInfinity.vertexEquiv a).1.op.Quasicategory := quasicategory_op
  let : (catInfinity.vertexEquiv b).1.op.Quasicategory := quasicategory_op
  let : (catInfinity.vertexEquiv c).1.op.Quasicategory := quasicategory_op
  let : (catInfinity.vertexEquiv d).1.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact _ Cardinal.aleph0 ↔ IsKappaLeftExact _ Cardinal.aleph0
  rw [isKappaLeftExact_iff_op _ _, isKappaLeftExact_iff_op _ _]
  have hCommOp : AreHomotopic
      (opFunctor.map (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₁))) ≫
        opFunctor.map β)
      (opFunctor.map α ≫
        opFunctor.map (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₂)))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact areHomotopic_op hComm
  exact hRightExactIff
    ((categoricalEquivalences_op_iff α).2 hα)
    ((categoricalEquivalences_op_iff β).2 hβ) hCommOp

private theorem catInfinity_edgeEquiv_symm_src {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    (catInfinity.{u}).δ 1 (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm f).val) =
      catInfinity.vertexEquiv.symm C := by
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
  exact ((catInfinity.edgeEquiv C D).symm f).property.1

private theorem exists_iso_cylinder_vertex {K : SSet.{u + 1}} [K.Quasicategory]
    (H : K ⊗ coherentIso.{u + 1} ⟶ catInfinity.{u}) (v : (K ⊗ coherentIso.{u + 1}) _⦋0⦌) :
    ∃ α : (catInfinity.vertexEquiv (H.app (op ⦋0⦌) (v.1, coherentIso.x₀))).1 ⟶
        (catInfinity.vertexEquiv (H.app (op ⦋0⦌) v)).1,
      categoricalEquivalences α := by
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  let : (K ⊗ coherentIso.{u + 1}).Quasicategory := quasicategory_tensor K coherentIso.{u + 1}
  have hPair : AreHomotopic (SSet.const (v.1, coherentIso.x₀) : (Δ[1] : SSet.{u + 1}) ⟶ _)
      (SSet.const v) := by
    have hJ : AreHomotopic (SSet.const coherentIso.x₀ : (Δ[1] : SSet.{u + 1}) ⟶ coherentIso.{u + 1})
        (SSet.const v.2) :=
      areHomotopic_coherentIso _ _
    obtain ⟨HJ, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hJ
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨lift (SSet.const v.1) HJ, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      · rw [Category.assoc, lift_snd]; exact h0
    · apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      · rw [Category.assoc, lift_snd]; exact h1
  obtain ⟨⟨α, hα⟩, -, -, -⟩ := areHomotopic_edge_props (hPair.comp_right H)
  have h1 : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv
      ((SSet.const (v.1, coherentIso.x₀) : (Δ[1] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) ≫ H)) =
      H.app (op ⦋0⦌) (v.1, coherentIso.x₀) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫
        (SSet.const (v.1, coherentIso.x₀) : (Δ[1] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) =
        (SSet.const (v.1, coherentIso.x₀) : (Δ[0] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
    rw [hδ, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h2 : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv
      ((SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) ≫ H)) =
      H.app (op ⦋0⦌) v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ : stdSimplex.δ (1 : Fin 2) ≫
        (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) =
        (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ K ⊗ coherentIso.{u + 1}) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
    rw [hδ, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact ⟨eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1.symm) ≫ α ≫
      eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h2),
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hα (categoricalEquivalences.of_isIso _))⟩

private theorem edgeFunctor_edgeEquiv_symm_isRightExact_iff {C D : SmallQuasicategory.{u}}
    (f : C.1 ⟶ D.1) :
    IsRightExact (LeftExactInfinityCategories.edgeFunctor
      (Edge.mk' (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm f).val))) ↔
      IsRightExact f := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let g := (catInfinity.edgeEquiv C D).symm f
  have hEq : ∀ {A B : SmallQuasicategory.{u}} (u : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u})
      (hA : catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv u)) = A)
      (hB : catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv u)) = B)
      (hu1 : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ u)) = A)
      (hu0 : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u)) = B),
      LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv u)) =
        eqToHom (congrArg Subtype.val hA) ≫ catInfinity.edgeEquiv A B ⟨u, hu1, hu0⟩ ≫
          eqToHom (congrArg Subtype.val hB.symm) := by
    intro A B u hA hB hu1 hu0
    subst hA hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply congrArg (catInfinity.edgeEquiv _ _); apply Subtype.ext
    exact SSet.yonedaEquiv.symm_apply_apply _
  have hg1 : catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv g.val)) = C := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact g.property.1
  have hg2 : catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv g.val)) = D := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]; exact g.property.2
  have hBase := hEq g.val hg1 hg2 g.property.1 g.property.2
  rw [Equiv.apply_symm_apply] at hBase
  change IsRightExact (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv g.val))) ↔ _
  rw [hBase]
  have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv g.val))).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv g.val))).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  constructor
  · intro h
    have h' := (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
        (eqToHom (congrArg Subtype.val hg1.symm))).comp
      (h.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
        (eqToHom (congrArg Subtype.val hg2))))
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
    exact h'
  · intro h
    exact (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _).comp
      (h.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _))

private theorem range_catInfinityLex_op_le_rex :
    Subcomplex.range (catInfinityLex.{u}.ι ≫ catInfinityOpposite.{u}) ≤ catInfinityRex.{u} := by
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  rw [catInfinityRex, range_le_catInfinitySubcategory_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · have hX : AdmitsFiniteLimits (catInfinity.vertexEquiv x.1).1 :=
      (mem_catInfinityLex_obj_zero x.1).1 x.2
    let C := catInfinity.vertexEquiv x.1
    let : C.1.Quasicategory := C.2
    let : C.1.op.Quasicategory := quasicategory_op
    have hId := areHomotopic_edge_catInfinityOpposite (C := C) (D := C) (𝟙 C.1)
    have hSrc : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv
        (((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val ≫ catInfinityOpposite.{u})) =
        catInfinityOpposite.{u}.app (op ⦋0⦌) x.1 := by
      rw [SSet.yonedaEquiv_comp]
      have hnat' : (catInfinity.{u}).δ 1 (catInfinityOpposite.{u}.app (op ⦋1⦌)
          (SSet.yonedaEquiv ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val)) =
          catInfinityOpposite.{u}.app (op ⦋0⦌) ((catInfinity.{u}).δ 1
            (SSet.yonedaEquiv ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val)) :=
        (ConcreteCategory.congr_hom
          (NatTrans.naturality catInfinityOpposite.{u} (SimplexCategory.δ (1 : Fin 2)).op)
          (SSet.yonedaEquiv ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val)).symm
      rw [hnat']
      have h1 : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val) = x.1 :=
        (catInfinity_edgeEquiv_symm_src (𝟙 C.1)).trans (Equiv.symm_apply_apply _ _)
      exact congrArg (catInfinityOpposite.{u}.app (op ⦋0⦌)) h1
    have hSrc2 : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv
        ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory C)).symm
          (opFunctor.map (𝟙 C.1))).val) =
        catInfinity.vertexEquiv.symm (oppositeQuasicategory C) :=
      catInfinity_edgeEquiv_symm_src _
    obtain ⟨⟨α, hα⟩, -, -, -⟩ := areHomotopic_edge_props hId
    let D := catInfinity.vertexEquiv (catInfinityOpposite.{u}.app (op ⦋0⦌) x.1)
    let : D.1.Quasicategory := D.2
    have hα' : categoricalEquivalences (eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hSrc.symm) ≫
        α ≫ eqToHom (congrArg Subtype.val
          ((congrArg catInfinity.vertexEquiv hSrc2).trans (Equiv.apply_symm_apply _ _)))) :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ hα (categoricalEquivalences.of_isIso _))
    exact (admitsFiniteColimits_iff_of_categoricalEquivalences hα').2 hX
  · let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := e ≫ catInfinityLex.{u}.ι
    let x₀ := (catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₀)
    let y₀ := (catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₀)
    let C := catInfinity.vertexEquiv x₀
    let D := catInfinity.vertexEquiv y₀
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let f : C.1 ⟶ D.1 := LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₀))
    have hfLex : IsLeftExact f := by
      have hmem : SSet.yonedaEquiv e₀ ∈ catInfinityLex.{u}.obj (op ⦋1⦌) := by
        rw [SSet.yonedaEquiv_comp]
        exact (e.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))).property
      exact ((mem_catInfinityLex_obj_one (SSet.yonedaEquiv e₀)).1 hmem).2.2
    have he₀Eq : ((catInfinity.edgeEquiv C D).symm f).val = e₀ := by
      dsimp only [f, LeftExactInfinityCategories.edgeFunctor]
      rw [Equiv.symm_apply_apply]
      exact SSet.yonedaEquiv.symm_apply_apply e₀
    have hHom := areHomotopic_edge_catInfinityOpposite f
    rw [he₀Eq] at hHom
    obtain ⟨-, -, hRexIff, -⟩ := areHomotopic_edge_props hHom
    let : C.1.op.Quasicategory := quasicategory_op
    let : D.1.op.Quasicategory := quasicategory_op
    have hfOpRex : IsRightExact (LeftExactInfinityCategories.edgeFunctor
        (Edge.mk' (SSet.yonedaEquiv
          ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
            (opFunctor.map f)).val))) :=
      (edgeFunctor_edgeEquiv_symm_isRightExact_iff (C := oppositeQuasicategory C)
        (D := oppositeQuasicategory D) (opFunctor.map f)).2
        ((isKappaLeftExact_iff_op f _).1 hfLex)
    have hRes := hRexIff.2 hfOpRex
    intro A B g hg
    have he₀g : e₀ ≫ catInfinityOpposite.{u} = g.val :=
      (Category.assoc e catInfinityLex.{u}.ι catInfinityOpposite.{u}).trans hg.symm
    have hA : catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
        (SSet.yonedaEquiv (e₀ ≫ catInfinityOpposite.{u}))) = A := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, he₀g]; exact g.property.1
    have hB : catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
        (SSet.yonedaEquiv (e₀ ≫ catInfinityOpposite.{u}))) = B := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, he₀g]; exact g.property.2
    have hEqEdge : LeftExactInfinityCategories.edgeFunctor
        (Edge.mk' (SSet.yonedaEquiv (e₀ ≫ catInfinityOpposite.{u}))) =
        eqToHom (congrArg Subtype.val hA) ≫ catInfinity.edgeEquiv A B g ≫
          eqToHom (congrArg Subtype.val hB.symm) := by
      revert g hg he₀g hA hB
      intro g hg he₀g hA hB
      subst hA hB
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply congrArg (catInfinity.edgeEquiv _ _)
      apply Subtype.ext
      exact (SSet.yonedaEquiv.symm_apply_apply _).trans he₀g
    rw [hEqEdge] at hRes
    have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
        (SSet.yonedaEquiv (e₀ ≫ catInfinityOpposite.{u})))).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
        (SSet.yonedaEquiv (e₀ ≫ catInfinityOpposite.{u})))).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    have : A.1.Quasicategory := A.2
    have : B.1.Quasicategory := B.2
    have h' := (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
        (eqToHom (congrArg Subtype.val hA.symm))).comp
      (hRes.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
        (eqToHom (congrArg Subtype.val hB))))
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
    exact h'

private theorem range_catInfinityRex_inv_le_lex {r : catInfinity.{u} ⟶ catInfinity.{u}}
    (hr2' : AreHomotopic (r ≫ catInfinityOpposite.{u}) (𝟙 catInfinity.{u})) :
    Subcomplex.range (catInfinityRex.{u}.ι ≫ r) ≤ catInfinityLex.{u} := by
  rintro n _ ⟨σ, rfl⟩
  rw [mem_catInfinityLex_obj_iff_vertices_and_edges]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · let ci : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop i
    let x : (catInfinityRex.{u} : SSet.{u + 1}) _⦋0⦌ :=
      (catInfinityRex.{u} : SSet.{u + 1}).map ci.op σ
    have hX : AdmitsFiniteColimits (catInfinity.vertexEquiv x.1).1 :=
      (mem_catInfinitySubcategory_zero_iff (fun C _ ↦ by let := C.2; exact isRightExact_id C.1) x.1).1 x.2
    let y := r.app (op ⦋0⦌) x.1
    let C := catInfinity.vertexEquiv y
    let : C.1.Quasicategory := C.2
    let : C.1.op.Quasicategory := quasicategory_op
    let eId : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
      ((catInfinity.edgeEquiv C C).symm (𝟙 C.1)).val
    have h1 := areHomotopic_edge_catInfinityOpposite (𝟙 C.1)
    have h2 : AreHomotopic ((SSet.const x.1 : (Δ[1] : SSet.{u + 1}) ⟶ _) ≫ r ≫
        catInfinityOpposite.{u}) (SSet.const x.1) := by
      simpa only [Category.comp_id] using hr2'.comp_left (SSet.const x.1)
    have hEqConst : eId = SSet.const y := by
      dsimp only [eId]
      exact (catInfinity_edgeEquiv_symm_id C).trans (congrArg SSet.const (Equiv.symm_apply_apply _ _))
    have h3 : (SSet.const x.1 : (Δ[1] : SSet.{u + 1}) ⟶ _) ≫ r = SSet.const y := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
      exact ConcreteCategory.congr_hom (NatTrans.naturality r (SimplexCategory.const d.unop ⦋0⦌ 0).op) x.1
    rw [← Category.assoc, h3, ← hEqConst] at h2
    obtain ⟨⟨α, hα⟩, -, -, -⟩ := areHomotopic_edge_props (h1.symm.trans h2)
    let D := catInfinity.vertexEquiv x.1
    let : D.1.Quasicategory := D.2
    have hSrc1 := catInfinity_edgeEquiv_symm_src (C := oppositeQuasicategory C)
      (D := oppositeQuasicategory C) (opFunctor.map (𝟙 C.1))
    have hSrc2 : (catInfinity.{u}).δ 1 (SSet.yonedaEquiv
        (SSet.const x.1 : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u})) = x.1 := by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        show stdSimplex.δ (1 : Fin 2) ≫ SSet.const x.1 = SSet.const x.1 from by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl,
        SSet.yonedaEquiv_const]
    have hα' : categoricalEquivalences
        (eqToHom (congrArg Subtype.val
          ((congrArg catInfinity.vertexEquiv hSrc1).trans (Equiv.apply_symm_apply _ _)).symm) ≫
          α ≫ eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hSrc2)) :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ hα (categoricalEquivalences.of_isIso _))
    have hNat : (catInfinity.{u}).map ci.op (r.app n σ.1) = y :=
      (ConcreteCategory.congr_hom (NatTrans.naturality r ci.op) σ.1).symm
    refine (mem_catInfinityLex_obj_zero _).2 ?_
    change AdmitsFiniteLimits (catInfinity.vertexEquiv ((catInfinity.{u}).map ci.op (r.app n σ.1))).1
    rw [hNat]
    exact (admitsFiniteColimits_iff_of_categoricalEquivalences hα').2 hX
  · let θ : ⦋1⦌ ⟶ n.unop := LeftExactInfinityCategories.edgeOp (le_of_lt hij)
    let eRex : (Δ[1] : SSet.{u + 1}) ⟶ (catInfinityRex.{u} : SSet.{u + 1}) :=
      SSet.yonedaEquiv.symm ((catInfinityRex.{u} : SSet.{u + 1}).map θ.op σ)
    let e₀ := eRex ≫ catInfinityRex.{u}.ι
    have he₀Rex : IsRightExact (LeftExactInfinityCategories.edgeFunctor
        (Edge.mk' (SSet.yonedaEquiv e₀))) := by
      have hmem : SSet.yonedaEquiv e₀ ∈ catInfinityRex.{u}.obj (op ⦋1⦌) := by
        rw [SSet.yonedaEquiv_comp]; exact (eRex.app (op ⦋1⦌) _).property
      have hSat := hmem.2 (𝟙 ⦋1⦌)
      let A0 := catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₀))
      let B0 := catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₀))
      let g0 := (catInfinity.edgeEquiv A0 B0).symm
        (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv e₀)))
      have hg0 : g0.val = e₀ := by
        dsimp only [g0, LeftExactInfinityCategories.edgeFunctor]
        rw [Equiv.symm_apply_apply]
        exact SSet.yonedaEquiv.symm_apply_apply e₀
      have hSat' : IsRightExact (catInfinity.edgeEquiv A0 B0 g0) :=
        hSat A0 B0 g0 (by
          rw [hg0]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id]
          rfl)
      rwa [Equiv.apply_symm_apply] at hSat'
    let eR := e₀ ≫ r
    let C := catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv eR))
    let D := catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv eR))
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let f : C.1 ⟶ D.1 := LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv eR))
    have heREq : ((catInfinity.edgeEquiv C D).symm f).val = eR := by
      dsimp only [f, LeftExactInfinityCategories.edgeFunctor]
      rw [Equiv.symm_apply_apply]
      exact SSet.yonedaEquiv.symm_apply_apply eR
    have h1 := areHomotopic_edge_catInfinityOpposite f
    rw [heREq] at h1
    have h2 : AreHomotopic (eR ≫ catInfinityOpposite.{u}) e₀ := by
      simpa only [eR, Category.assoc, Category.comp_id] using hr2'.comp_left e₀
    obtain ⟨⟨α1, hα1⟩, ⟨α0, hα0⟩, hRexIff, -⟩ := areHomotopic_edge_props (h1.symm.trans h2)
    let : C.1.op.Quasicategory := quasicategory_op
    let : D.1.op.Quasicategory := quasicategory_op
    have hOpRex : IsRightExact (LeftExactInfinityCategories.edgeFunctor
        (Edge.mk' (SSet.yonedaEquiv
          ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
            (opFunctor.map f)).val))) := hRexIff.2 he₀Rex
    have hfOpRex : IsRightExact (opFunctor.map f) :=
      (edgeFunctor_edgeEquiv_symm_isRightExact_iff (C := oppositeQuasicategory C)
        (D := oppositeQuasicategory D) (opFunctor.map f)).1 hOpRex
    have hfLex : IsLeftExact f := (isKappaLeftExact_iff_op f _).2 hfOpRex
    have hEdgeEq : SSet.yonedaEquiv eR = (catInfinity.{u}).map θ.op (r.app n σ.1) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.naturality r θ.op) σ.1
    have hV0 : AdmitsFiniteLimits C.1 := by
      have hsrc := (mem_catInfinitySubcategory_zero_iff
        (fun X _ ↦ by let := X.2; exact isRightExact_id X.1) _).1
        ((catInfinityRex.{u} : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv eRex)).2
      let : C.1.op.Quasicategory := quasicategory_op
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv e₀))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      have hSrc1 := catInfinity_edgeEquiv_symm_src (C := oppositeQuasicategory C)
        (D := oppositeQuasicategory D) (opFunctor.map f)
      have hα1' : categoricalEquivalences (eqToHom (congrArg Subtype.val
          ((congrArg catInfinity.vertexEquiv hSrc1).trans (Equiv.apply_symm_apply _ _)).symm) ≫ α1) :=
        categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hα1
      exact (admitsFiniteColimits_iff_of_categoricalEquivalences hα1').2 hsrc
    have hV1 : AdmitsFiniteLimits D.1 := by
      have htgt := (mem_catInfinitySubcategory_zero_iff
        (fun X _ ↦ by let := X.2; exact isRightExact_id X.1) _).1
        ((catInfinityRex.{u} : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv eRex)).2
      let : D.1.op.Quasicategory := quasicategory_op
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv e₀))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      have hTgt1 : (catInfinity.{u}).δ 0 (SSet.yonedaEquiv
          ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
            (opFunctor.map f)).val) =
          catInfinity.vertexEquiv.symm (oppositeQuasicategory D) := by
        apply catInfinity.vertexEquiv.injective
        rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
        exact ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
          (opFunctor.map f)).property.2
      have hα0' : categoricalEquivalences (eqToHom (congrArg Subtype.val
          ((congrArg catInfinity.vertexEquiv hTgt1).trans (Equiv.apply_symm_apply _ _)).symm) ≫ α0) :=
        categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hα0
      exact (admitsFiniteColimits_iff_of_categoricalEquivalences hα0').2 htgt
    change (catInfinity.{u}).map θ.op (r.app n σ.1) ∈ catInfinityLex.{u}.obj (op ⦋1⦌)
    rw [← hEdgeEq]
    exact (mem_catInfinityLex_obj_one _).2 ⟨hV0, hV1, hfLex⟩

private theorem areHomotopic_catInfinityLex_of_ambient
    {φ ψ : (catInfinityLex.{u} : SSet.{u + 1}) ⟶ (catInfinityLex.{u} : SSet.{u + 1})}
    (hAmb : AreHomotopic (φ ≫ catInfinityLex.{u}.ι) (ψ ≫ catInfinityLex.{u}.ι)) :
    AreHomotopic φ ψ := by
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  let : (catInfinityLex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityLex
  let : ((catInfinityLex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1}).Quasicategory :=
    quasicategory_tensor _ _
  obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hAmb
  have hHrange : Subcomplex.range H ≤ catInfinityLex.{u} := by
    rintro n _ ⟨s, rfl⟩
    rw [mem_catInfinityLex_obj_iff_vertices_and_edges]
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · let ck : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop k
      let v := ((catInfinityLex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1}).map ck.op s
      obtain ⟨α, hα⟩ := exists_iso_cylinder_vertex H v
      have hV0 : H.app (op ⦋0⦌) (v.1, coherentIso.x₀) = (φ ≫ catInfinityLex.{u}.ι).app (op ⦋0⦌) v.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hH0 (op ⦋0⦌)) v.1
      have hLim0 : AdmitsFiniteLimits (catInfinity.vertexEquiv
          (H.app (op ⦋0⦌) (v.1, coherentIso.x₀))).1 := by
        rw [hV0]
        exact (mem_catInfinityLex_obj_zero _).1 (φ.app (op ⦋0⦌) v.1).2
      have hNat : (catInfinity.{u}).map ck.op (H.app n s) = H.app (op ⦋0⦌) v :=
        (ConcreteCategory.congr_hom (NatTrans.naturality H ck.op) s).symm
      rw [hNat]
      let : (catInfinity.vertexEquiv (H.app (op ⦋0⦌) (v.1, coherentIso.x₀))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      let : (catInfinity.vertexEquiv (H.app (op ⦋0⦌) v)).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      exact (mem_catInfinityLex_obj_zero _).2
        ((admitsFiniteLimits_iff_of_categoricalEquivalences hα).1 hLim0)
    · let θ : ⦋1⦌ ⟶ n.unop := LeftExactInfinityCategories.edgeOp (le_of_lt hkl)
      let ePair : (Δ[1] : SSet.{u + 1}) ⟶ (catInfinityLex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1} :=
        SSet.yonedaEquiv.symm (((catInfinityLex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1}).map θ.op s)
      let eX := ePair ≫ fst _ _
      let eJ := ePair ≫ snd _ _
      have heJ : AreHomotopic eJ (SSet.const coherentIso.x₀) :=
        areHomotopic_coherentIso _ _
      have hPair : AreHomotopic ePair (lift eX (SSet.const coherentIso.x₀)) := by
        obtain ⟨HJ, hJ0, hJ1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
          coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 heJ
        refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
          coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
          ⟨lift (fst _ _ ≫ eX) HJ, ?_, ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          · rw [Category.assoc, lift_snd]; exact hJ0
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          · rw [Category.assoc, lift_snd]; exact hJ1
      have hHedge : AreHomotopic (ePair ≫ H) (eX ≫ φ ≫ catInfinityLex.{u}.ι) := by
        have h1 := hPair.comp_right H
        have h2 : lift eX (SSet.const coherentIso.x₀) ≫ H = eX ≫ φ ≫ catInfinityLex.{u}.ι := by
          rw [← hH0, ← Category.assoc]
          refine congrArg (· ≫ H) ?_
          apply CartesianMonoidalCategory.hom_ext <;>
            (apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl)
        rwa [h2] at h1
      obtain ⟨⟨α1, hα1⟩, ⟨α0, hα0⟩, -, hLexIff⟩ := areHomotopic_edge_props hHedge
      have hMem : SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityLex.{u}.ι) ∈
          catInfinityLex.{u}.obj (op ⦋1⦌) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact ((eX ≫ φ).app (op ⦋1⦌) _).property
      have hMem' := (mem_catInfinityLex_obj_one _).1 hMem
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1 (SSet.yonedaEquiv (ePair ≫ H)))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0 (SSet.yonedaEquiv (ePair ≫ H)))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
          (SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityLex.{u}.ι)))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      let : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
          (SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityLex.{u}.ι)))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      have hEdgeEq : SSet.yonedaEquiv (ePair ≫ H) = (catInfinity.{u}).map θ.op (H.app n s) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom (NatTrans.naturality H θ.op) s
      change (catInfinity.{u}).map θ.op (H.app n s) ∈ catInfinityLex.{u}.obj (op ⦋1⦌)
      rw [← hEdgeEq]
      exact (mem_catInfinityLex_obj_one _).2
        ⟨(admitsFiniteLimits_iff_of_categoricalEquivalences hα1).2 hMem'.1,
         (admitsFiniteLimits_iff_of_categoricalEquivalences hα0).2 hMem'.2.1,
         hLexIff.2 hMem'.2.2⟩
  let H' : (catInfinityLex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1} ⟶
      (catInfinityLex.{u} : SSet.{u + 1}) := Subcomplex.lift H hHrange
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
  · rw [← cancel_mono catInfinityLex.{u}.ι, Category.assoc, Subcomplex.lift_ι]; exact hH0
  · rw [← cancel_mono catInfinityLex.{u}.ι, Category.assoc, Subcomplex.lift_ι]; exact hH1

private theorem areHomotopic_catInfinityRex_of_ambient
    {φ ψ : (catInfinityRex.{u} : SSet.{u + 1}) ⟶ (catInfinityRex.{u} : SSet.{u + 1})}
    (hAmb : AreHomotopic (φ ≫ catInfinityRex.{u}.ι) (ψ ≫ catInfinityRex.{u}.ι)) :
    AreHomotopic φ ψ := by
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  let : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityRex
  let : ((catInfinityRex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1}).Quasicategory :=
    quasicategory_tensor _ _
  obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hAmb
  have hHrange : Subcomplex.range H ≤ catInfinityRex.{u} := by
    change Subcomplex.range H ≤ catInfinitySubcategory _ _
    rw [range_le_catInfinitySubcategory_iff]
    refine ⟨fun v ↦ ?_, fun ePair ↦ ?_⟩
    · obtain ⟨α, hα⟩ := exists_iso_cylinder_vertex H v
      have hV0 : H.app (op ⦋0⦌) (v.1, coherentIso.x₀) = (φ ≫ catInfinityRex.{u}.ι).app (op ⦋0⦌) v.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hH0 (op ⦋0⦌)) v.1
      have hCol0 : AdmitsFiniteColimits (catInfinity.vertexEquiv
          (H.app (op ⦋0⦌) (v.1, coherentIso.x₀))).1 := by
        rw [hV0]
        exact (mem_catInfinitySubcategory_zero_iff
          (fun C _ ↦ by let := C.2; exact isRightExact_id C.1) _).1
          (φ.app (op ⦋0⦌) v.1).2
      let : (catInfinity.vertexEquiv (H.app (op ⦋0⦌) (v.1, coherentIso.x₀))).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      let : (catInfinity.vertexEquiv (H.app (op ⦋0⦌) v)).1.Quasicategory :=
        (catInfinity.vertexEquiv _).2
      exact (admitsFiniteColimits_iff_of_categoricalEquivalences hα).1 hCol0
    · let eX := ePair ≫ fst _ _
      let eJ := ePair ≫ snd _ _
      have heJ : AreHomotopic eJ (SSet.const coherentIso.x₀) :=
        areHomotopic_coherentIso _ _
      have hPair : AreHomotopic ePair (lift eX (SSet.const coherentIso.x₀)) := by
        obtain ⟨HJ, hJ0, hJ1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
          coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 heJ
        refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
          coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
          ⟨lift (fst _ _ ≫ eX) HJ, ?_, ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          · rw [Category.assoc, lift_snd]; exact hJ0
        · apply CartesianMonoidalCategory.hom_ext
          · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          · rw [Category.assoc, lift_snd]; exact hJ1
      have hHedge : AreHomotopic (ePair ≫ H) (eX ≫ φ ≫ catInfinityRex.{u}.ι) := by
        have h1 := hPair.comp_right H
        have h2 : lift eX (SSet.const coherentIso.x₀) ≫ H = eX ≫ φ ≫ catInfinityRex.{u}.ι := by
          rw [← hH0, ← Category.assoc]
          refine congrArg (· ≫ H) ?_
          apply CartesianMonoidalCategory.hom_ext <;>
            (apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl)
        rwa [h2] at h1
      obtain ⟨-, -, hRexIff, -⟩ := areHomotopic_edge_props hHedge
      have hMem : SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityRex.{u}.ι) ∈
          catInfinityRex.{u}.obj (op ⦋1⦌) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact ((eX ≫ φ).app (op ⦋1⦌) _).property
      have hRex0 : IsRightExact (LeftExactInfinityCategories.edgeFunctor
          (Edge.mk' (SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityRex.{u}.ι)))) := by
        have hSat := hMem.2 (𝟙 ⦋1⦌)
        let A0 := catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
          (SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityRex.{u}.ι)))
        let B0 := catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
          (SSet.yonedaEquiv (eX ≫ φ ≫ catInfinityRex.{u}.ι)))
        let g0 := (catInfinity.edgeEquiv A0 B0).symm
          (LeftExactInfinityCategories.edgeFunctor (Edge.mk' (SSet.yonedaEquiv
            (eX ≫ φ ≫ catInfinityRex.{u}.ι))))
        have hg0 : g0.val = eX ≫ φ ≫ catInfinityRex.{u}.ι := by
          dsimp only [g0, LeftExactInfinityCategories.edgeFunctor]
          rw [Equiv.symm_apply_apply]
          exact SSet.yonedaEquiv.symm_apply_apply _
        have hSat' : IsRightExact (catInfinity.edgeEquiv A0 B0 g0) :=
          hSat A0 B0 g0 (by
            rw [hg0]
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id]
            rfl)
        rwa [Equiv.apply_symm_apply] at hSat'
      have hRes := hRexIff.2 hRex0
      intro A B g hg
      have hA : catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
          (SSet.yonedaEquiv (ePair ≫ H))) = A := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hg]; exact g.property.1
      have hB : catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
          (SSet.yonedaEquiv (ePair ≫ H))) = B := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← hg]; exact g.property.2
      have hEqEdge : LeftExactInfinityCategories.edgeFunctor
          (Edge.mk' (SSet.yonedaEquiv (ePair ≫ H))) =
          eqToHom (congrArg Subtype.val hA) ≫ catInfinity.edgeEquiv A B g ≫
            eqToHom (congrArg Subtype.val hB.symm) := by
        revert g hg hA hB
        intro g hg hA hB
        subst hA hB
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        apply congrArg (catInfinity.edgeEquiv _ _)
        apply Subtype.ext
        exact (SSet.yonedaEquiv.symm_apply_apply _).trans hg.symm
      rw [hEqEdge] at hRes
      have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 1
          (SSet.yonedaEquiv (ePair ≫ H)))).1.Quasicategory := (catInfinity.vertexEquiv _).2
      have : (catInfinity.vertexEquiv ((catInfinity.{u}).δ 0
          (SSet.yonedaEquiv (ePair ≫ H)))).1.Quasicategory := (catInfinity.vertexEquiv _).2
      have : A.1.Quasicategory := A.2
      have : B.1.Quasicategory := B.2
      have h' := (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
          (eqToHom (congrArg Subtype.val hA.symm))).comp
        (hRes.comp (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0
          (eqToHom (congrArg Subtype.val hB))))
      rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      exact h'
  let H' : (catInfinityRex.{u} : SSet.{u + 1}) ⊗ coherentIso.{u + 1} ⟶
      (catInfinityRex.{u} : SSet.{u + 1}) := Subcomplex.lift H hHrange
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
  · rw [← cancel_mono catInfinityRex.{u}.ι, Category.assoc, Subcomplex.lift_ι]; exact hH0
  · rw [← cancel_mono catInfinityRex.{u}.ι, Category.assoc, Subcomplex.lift_ι]; exact hH1

/-- `catInfinityOpposite` restricts to a categorical equivalence `catInfinityLex ≃ catInfinityRex`. -/
theorem exists_equivalence_catInfinityLex_catInfinityRex :
    ∃ (F : (catInfinityLex.{u} : SSet.{u + 1}) ⟶ (catInfinityRex.{u} : SSet.{u + 1})),
      SimplicialMap.IsCategoricalEquivalence F := by
  let : (catInfinityLex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityLex
  let : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityRex
  obtain ⟨r, hr1, hr2⟩ := (categoricalEquivalences_iff_exists_inverse catInfinityOpposite.{u}).1
    catInfinityOpposite_equivalence.{u}
  have hr1' : AreHomotopic (catInfinityOpposite.{u} ≫ r) (𝟙 catInfinity.{u}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr1
  have hr2' : AreHomotopic (r ≫ catInfinityOpposite.{u}) (𝟙 catInfinity.{u}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr2
  let F : (catInfinityLex.{u} : SSet.{u + 1}) ⟶ (catInfinityRex.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (catInfinityLex.{u}.ι ≫ catInfinityOpposite.{u})
      range_catInfinityLex_op_le_rex
  let G : (catInfinityRex.{u} : SSet.{u + 1}) ⟶ (catInfinityLex.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (catInfinityRex.{u}.ι ≫ r) (range_catInfinityRex_inv_le_lex hr2')
  have hFι : F ≫ catInfinityRex.{u}.ι = catInfinityLex.{u}.ι ≫ catInfinityOpposite.{u} :=
    Subcomplex.lift_ι _ _
  have hGι : G ≫ catInfinityLex.{u}.ι = catInfinityRex.{u}.ι ≫ r := Subcomplex.lift_ι _ _
  have hFG : AreHomotopic (F ≫ G) (𝟙 (catInfinityLex.{u} : SSet.{u + 1})) := by
    apply areHomotopic_catInfinityLex_of_ambient
    rw [Category.assoc, hGι, ← Category.assoc, hFι, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using hr1'.comp_left catInfinityLex.{u}.ι
  have hGF : AreHomotopic (G ≫ F) (𝟙 (catInfinityRex.{u} : SSet.{u + 1})) := by
    apply areHomotopic_catInfinityRex_of_ambient
    rw [Category.assoc, hFι, ← Category.assoc, hGι, Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using hr2'.comp_left catInfinityRex.{u}.ι
  refine ⟨F, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F ?_⟩
  exact (categoricalEquivalences_iff_exists_inverse F).2
    ⟨G, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hFG,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGF⟩

/-- If `catInfinityLex.{u}` admits small colimits (HTT Lemma 6.3.4.4), then so does
`catInfinityRex.{u}`. -/
theorem admitsSmallColimits_catInfinityRex_of_catInfinityLex
    (h6344 : PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      (catInfinityLex.{u} : SSet.{u + 1})) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (catInfinityRex.{u} : SSet.{u + 1}) := by
  let : (catInfinityLex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityLex
  let : (catInfinityRex.{u} : SSet.{u + 1}).Quasicategory := quasicategory_catInfinityRex
  obtain ⟨F, hF⟩ := exists_equivalence_catInfinityLex_catInfinityRex.{u}
  intro K hK d
  exact admitsSmallColimits_of_categoricalEquivalences.{u, u + 1} hF.categoricalEquivalences h6344 d

/-! ### Section 2: Covariant presheaves and the enriched presheaf functor -/

/-- `Fun(A↑, 𝒮)` for a small simplicial set `A : SSet.{u}`. When `A = C.op`, this is definitionally
`printedPresheaves C`. -/
abbrev covPresheaves (A : SSet.{u}) : SSet.{u + 1} :=
  (ihom (U1.obj A)).obj spaces.{u}

/-- Presheaf restriction `Fun(B↑, 𝒮) ⟶ Fun(A↑, 𝒮)` along `f : A ⟶ B`. When `f = opFunctor.map g`,
this is definitionally `(pre (U1.map g.op)).app spaces.{u}`. -/
def covPresheafRestriction {A B : SSet.{u}} (f : A ⟶ B) :
    covPresheaves B ⟶ covPresheaves A :=
  (pre (U1.map f)).app spaces.{u}

/-- `printedPresheaves C` is an ∞-topos for every small quasicategory `C`. -/
theorem isInfinityTopos_printedPresheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (printedPresheaves C) := by
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)
  exact IsInfinityTopos.of_iso e.symm
    (HigherToposTheory.SheafPushforwardCriterion.isInfinityTopos_presheaves.{u} C)

private theorem pre_comp_app' {X Y Z W : SSet.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pre g).app W ≫ (pre f).app W = (pre (f ≫ g)).app W := by
  apply uncurry_injective
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, h⟩; rfl

/-- Helper isomorphism on `covPresheaves` induced by an isomorphism of small simplicial sets. -/
def covPresheavesIso {A B : SSet.{u}} (e : A ≅ B) : covPresheaves A ≅ covPresheaves B where
  hom := (pre (U1.map e.inv)).app spaces.{u}
  inv := (pre (U1.map e.hom)).app spaces.{u}
  hom_inv_id := by
    rw [pre_comp_app', ← U1.map_comp, e.hom_inv_id, U1.map_id]
    apply uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, h⟩; rfl
  inv_hom_id := by
    rw [pre_comp_app', ← U1.map_comp, e.inv_hom_id, U1.map_id]
    apply uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, h⟩; rfl

private theorem admitsFiniteColimits_op_ulift {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) :
    AdmitsFiniteColimits (U1.obj X).op := by
  let : X.op.Quasicategory := quasicategory_op
  let : (U1.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U1.obj X).op.Quasicategory := quasicategory_op
  intro K hK p
  have : K.Finite := hK
  let : FunctorToTypes.Small.{u} K := fun d ↦ inferInstanceAs (Small.{u} (K.obj d))
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := IndAmbient.shrinkLiftIso.{u, u + 1} K
  have hJ : J.Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u, 0},
      ← LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1}]
    exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK).of_mono e.hom
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨c, hc, hcolim⟩ := hX J (ff.preimage (e.hom ≫ p))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c, ?_,
    (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u, u + 1} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{u, u + 1} c).trans
      ((congrArg U1.map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{u, u + 1} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

/-- `covPresheaves A` is an ∞-topos for every small quasicategory `A`. -/
theorem isInfinityTopos_covPresheaves (A : SSet.{u}) [A.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (covPresheaves A) := by
  let : A.op.Quasicategory := quasicategory_op
  let e : covPresheaves A ≅ printedPresheaves A.op :=
    covPresheavesIso (opOpIso A).symm
  exact IsInfinityTopos.of_iso e (isInfinityTopos_printedPresheaves A.op)

/-- For a left exact functor `g : C ⟶ D` where `C` admits finite limits, presheaf restriction
`P(D) ⟶ P(C)` is a geometric morphism pushforward. -/
theorem presheafRestriction_isGeometricMorphism {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (hC : AdmitsFiniteLimits C) {g : C ⟶ D} (hg : IsLeftExact g) :
    IsGeometricMorphism (covPresheafRestriction (opFunctor.map g)) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U1.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (U1.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨Pg, hAdj, hPres, hYon⟩ := exists_presheafRestriction_leftAdjoint g
  have hUCop : AdmitsFiniteColimits (U1.obj C).op := admitsFiniteColimits_op_ulift hC
  have hYg : IsLeftExact (U1.map g ≫ printedYonedaEmbedding D) := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hUCop _).2 fun K _ q hq ↦ ?_
    have h1 : IsLimitDiagram (q ≫ U1.map g) :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams hUCop _).1
        (isLeftExact_uliftFunctor_map hg) K q hq
    rw [← Category.assoc]
    exact isLimitDiagram_printedYoneda_of_lifted (A := D) (q ≫ U1.map g) h1
  have hPgLex : IsLeftExact Pg :=
    (isInfinityTopos_printedPresheaves D).isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp
      hC (fun {K} hK q hq ↦ by
        let : FunctorToTypes.Small.{u} K := hK
        exact hPres q hq)
      (isLeftExact_of_areHomotopic_of_finiteLimits hUCop hYon.symm hYg)
  exact ⟨Pg, hAdj, hPgLex⟩

/-- For a right exact functor `f : A ⟶ B` where `A` admits finite colimits, `covPresheafRestriction f`
is a geometric morphism pushforward. -/
theorem covPresheafRestriction_isGeometricMorphism {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] (hA : AdmitsFiniteColimits A) {f : A ⟶ B} (hf : IsRightExact f) :
    IsGeometricMorphism (covPresheafRestriction f) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  have hAop : AdmitsFiniteLimits A.op := (admitsFiniteColimits_iff_admitsFiniteLimits_op A).1 hA
  have hfop : IsLeftExact (opFunctor.map f) := (isRightExact_iff_op f).1 hf
  obtain ⟨L, hAdj, hLex⟩ := presheafRestriction_isGeometricMorphism hAop hfop
  let eA : covPresheaves A ≅ printedPresheaves A.op :=
    covPresheavesIso (opOpIso A).symm
  let eB : covPresheaves B ≅ printedPresheaves B.op :=
    covPresheavesIso (opOpIso B).symm
  have hComm : covPresheafRestriction f =
      eB.hom ≫ covPresheafRestriction (opFunctor.map (opFunctor.map f)) ≫ eA.inv := by
    dsimp only [covPresheafRestriction, eA, eB, covPresheavesIso]
    rw [pre_comp_app', pre_comp_app', ← U1.map_comp, ← U1.map_comp]
    refine congrArg (fun g ↦ (pre (U1.map g)).app spaces.{u}) ?_
    have hn := opFunctorCompOpFunctorIso.hom.naturality f
    change opFunctor.map (opFunctor.map f) ≫ (opOpIso B).hom = (opOpIso A).hom ≫ f at hn
    rw [Category.assoc]
    exact (Iso.eq_inv_comp (opOpIso A)).2 hn.symm
  rw [hComm]
  let : (covPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (covPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves A.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves B.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hAdjA : IsQuasicategoryLeftAdjoint eA.hom eA.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [eA.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [eA.inv_hom_id]; exact AreHomotopic.refl _)
  have hAdjB : IsQuasicategoryLeftAdjoint eB.inv eB.hom :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [eB.inv_hom_id]; exact AreHomotopic.refl _)
      (by rw [eB.hom_inv_id]; exact AreHomotopic.refl _)
  refine ⟨eA.hom ≫ L ≫ eB.inv, ?_, ?_⟩
  · have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjA hAdj
    have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 hAdjB
    simpa only [Category.assoc] using h2
  · exact (isLeftExact_of_isIso eA.hom).comp (hLex.comp (isLeftExact_of_isIso eB.inv))

/-- `covPresheafRestriction f` packaged as a `GeometricMorphism`. -/
def covPresheafRestrictionGeometricMorphism {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hA : AdmitsFiniteColimits A) {f : A ⟶ B} (hf : IsRightExact f) :
    GeometricMorphism.{u, u + 1} (covPresheaves B) (covPresheaves A) where
  sourceTopos := isInfinityTopos_covPresheaves B
  targetTopos := isInfinityTopos_covPresheaves A
  pushforward := covPresheafRestriction f
  inverseImage := (covPresheafRestriction_isGeometricMorphism hA hf).choose
  adjunction := (covPresheafRestriction_isGeometricMorphism hA hf).choose_spec.1
  leftExact := (covPresheafRestriction_isGeometricMorphism hA hf).choose_spec.2

/-- Internal-hom covariant presheaf restriction map
`Fun(A↑, B↑) ⟶ Fun(Fun(B↑, 𝒮), Fun(A↑, 𝒮))` in `SSet.{u + 1}`. -/
def covPresheafRestrictionInternal (A B : SSet.{u}) :
    (ihom (U1.obj A)).obj (U1.obj B) ⟶ (ihom (covPresheaves B)).obj (covPresheaves A) :=
  let evalAB : U1.obj A ⊗ (ihom (U1.obj A)).obj (U1.obj B) ⟶ U1.obj B :=
    (ihom.adjunction (U1.obj A)).counit.app (U1.obj B)
  let evalPB : U1.obj B ⊗ covPresheaves B ⟶ spaces.{u} :=
    (ihom.adjunction (U1.obj B)).counit.app spaces.{u}
  curry (curry (
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ evalAB) (snd _ _ ≫ fst _ _) ≫ evalPB))

private theorem uncurry_uncurry_covPresheafRestrictionInternal (A B : SSet.{u}) :
    uncurry (uncurry (covPresheafRestrictionInternal A B)) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
        (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (snd _ _ ≫ fst _ _) ≫
      (ihom.adjunction (U1.obj B)).counit.app spaces.{u} := by
  dsimp only [covPresheafRestrictionInternal]
  rw [uncurry_curry, uncurry_curry]

theorem covPresheafRestrictionInternal_vertex {A B : SSet.{u}} (f : U1.obj A ⟶ U1.obj B) :
    (covPresheafRestrictionInternal A B).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ f) =
      SSet.functionSpaceVertexEquiv _ _ ((pre f).app spaces.{u}) := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective; apply uncurry_injective
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, s⟩
  rfl

theorem covPresheafRestrictionInternal_id (A : SSet.{u}) :
    MonoidalClosed.id (U1.obj A) ≫ covPresheafRestrictionInternal A A =
      MonoidalClosed.id (covPresheaves A) := by
  apply uncurry_injective; apply uncurry_injective
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, s⟩
  rfl

private theorem uncurry_monoidalClosed_comp {X Y Z : SSet.{v}} :
    uncurry (MonoidalClosed.comp X Y Z) =
      (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv ≫
        ((ihom.adjunction X).counit.app Y ▷ (ihom Y).obj Z) ≫
        (ihom.adjunction Y).counit.app Z := by
  unfold MonoidalClosed.comp
  exact uncurry_curry _

theorem covPresheafRestrictionInternal_comp (A B C : SSet.{u}) :
    MonoidalClosed.comp (U1.obj A) (U1.obj B) (U1.obj C) ≫
        covPresheafRestrictionInternal A C =
      (β_ ((ihom (U1.obj A)).obj (U1.obj B)) ((ihom (U1.obj B)).obj (U1.obj C))).hom ≫
      (covPresheafRestrictionInternal B C ⊗ₘ covPresheafRestrictionInternal A B) ≫
      MonoidalClosed.comp (covPresheaves C) (covPresheaves B) (covPresheaves A) := by
  apply uncurry_injective; apply uncurry_injective
  have hL : uncurry (uncurry (MonoidalClosed.comp (U1.obj A) (U1.obj B) (U1.obj C) ≫
      covPresheafRestrictionInternal A C)) =
      lift (lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
        (ihom.adjunction (U1.obj B)).counit.app (U1.obj C))
        (snd _ _ ≫ fst _ _) ≫
      (ihom.adjunction (U1.obj C)).counit.app spaces.{u} := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_covPresheafRestrictionInternal,
      ← Category.assoc]
    congr 1
  have hEval : ∀ {P Q : SSet.{u}} {X : SSet.{u + 1}} (u : X ⟶ U1.obj P) (v : X ⟶ covPresheaves Q)
      (w : X ⟶ (ihom (U1.obj P)).obj (U1.obj Q)),
      lift u (lift v w) ≫
        (U1.obj P ◁ (covPresheaves Q ◁ covPresheafRestrictionInternal P Q ≫
          (ihom.adjunction (covPresheaves Q)).counit.app (covPresheaves P))) ≫
        (ihom.adjunction (U1.obj P)).counit.app spaces.{u} =
      lift (lift u w ≫ (ihom.adjunction (U1.obj P)).counit.app (U1.obj Q)) v ≫
        (ihom.adjunction (U1.obj Q)).counit.app spaces.{u} := by
    intro P Q X u v w
    rw [show (U1.obj P ◁ (covPresheaves Q ◁ covPresheafRestrictionInternal P Q ≫
        (ihom.adjunction (covPresheaves Q)).counit.app (covPresheaves P))) ≫
        (ihom.adjunction (U1.obj P)).counit.app spaces.{u} =
        uncurry (uncurry (covPresheafRestrictionInternal P Q)) from rfl,
      uncurry_uncurry_covPresheafRestrictionInternal, ← Category.assoc]
    congr 1
  rw [hL, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_monoidalClosed_comp]
  symm
  have hStep : (U1.obj A ◁ (covPresheaves C ◁ (β_ _ _).hom ≫
      covPresheaves C ◁ (covPresheafRestrictionInternal B C ⊗ₘ covPresheafRestrictionInternal A B) ≫
      (α_ (covPresheaves C) ((ihom (covPresheaves C)).obj (covPresheaves B))
        ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
      (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B) ▷
        (ihom (covPresheaves B)).obj (covPresheaves A))) =
      lift (fst _ _)
        (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
            (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
              (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B)))
          (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
        (U1.obj A ◁ (covPresheaves B ◁ covPresheafRestrictionInternal A B)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, f, g⟩; rfl
  have hReassoc :
      (U1.obj A ◁ ((covPresheaves C ◁ (β_ _ _).hom) ≫
        (covPresheaves C ◁ (covPresheafRestrictionInternal B C ⊗ₘ
          covPresheafRestrictionInternal A B)) ≫
        (α_ (covPresheaves C) ((ihom (covPresheaves C)).obj (covPresheaves B))
          ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
        ((ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B) ▷
          (ihom (covPresheaves B)).obj (covPresheaves A)) ≫
        (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A))) ≫
      (ihom.adjunction (U1.obj A)).counit.app spaces.{u} =
      (U1.obj A ◁ (covPresheaves C ◁ (β_ _ _).hom ≫
        covPresheaves C ◁ (covPresheafRestrictionInternal B C ⊗ₘ
          covPresheafRestrictionInternal A B) ≫
        (α_ (covPresheaves C) ((ihom (covPresheaves C)).obj (covPresheaves B))
          ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
        (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B) ▷
          (ihom (covPresheaves B)).obj (covPresheaves A))) ≫
      (U1.obj A ◁ (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A)) ≫
      (ihom.adjunction (U1.obj A)).counit.app spaces.{u} := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, f, g⟩; rfl
  have hStep2 : lift (fst _ _)
        (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
            (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
              (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B)))
          (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
      (U1.obj A ◁ (covPresheaves B ◁ covPresheafRestrictionInternal A B)) ≫
      (U1.obj A ◁ (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A)) ≫
      (ihom.adjunction (U1.obj A)).counit.app spaces.{u} =
      lift (fst _ _)
        (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
            (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
              (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B)))
          (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
      (U1.obj A ◁ (covPresheaves B ◁ covPresheafRestrictionInternal A B ≫
        (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A))) ≫
      (ihom.adjunction (U1.obj A)).counit.app spaces.{u} := by
    rw [← whiskerLeft_comp_assoc]
  have hStep3 :
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
          (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
            (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B))) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫
        (U1.obj B ◁ (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
          (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B))) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, f, g⟩; rfl
  calc
    _ = (U1.obj A ◁ ((covPresheaves C ◁ (β_ _ _).hom) ≫
          (covPresheaves C ◁ (covPresheafRestrictionInternal B C ⊗ₘ
            covPresheafRestrictionInternal A B)) ≫
          (α_ (covPresheaves C) ((ihom (covPresheaves C)).obj (covPresheaves B))
            ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
          ((ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B) ▷
            (ihom (covPresheaves B)).obj (covPresheaves A)) ≫
          (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A))) ≫
        (ihom.adjunction (U1.obj A)).counit.app spaces.{u} := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, p, f, g⟩; rfl
    _ = _ := hReassoc
    _ = _ := by rw [hStep, Category.assoc]
    _ = _ := hStep2
    _ = lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
          (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
            (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B))) ≫
        (ihom.adjunction (U1.obj B)).counit.app spaces.{u} := hEval _ _ _
    _ = lift (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫
        (U1.obj B ◁ (covPresheaves C ◁ covPresheafRestrictionInternal B C ≫
          (ihom.adjunction (covPresheaves C)).counit.app (covPresheaves B))) ≫
        (ihom.adjunction (U1.obj B)).counit.app spaces.{u} := by rw [hStep3, Category.assoc]
    _ = _ := hEval _ _ _

theorem isIso_homMk_of_map_edge {X Y : SSet.{v}} [X.KanComplex] [Y.Quasicategory]
    (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ} (s : X.obj n) (e : ⦋1⦌ ⟶ n.unop) :
    IsIso (homMk (Edge.mk' (Y.map e.op (f.app n s)))) := by
  let edgeX := Edge.mk' (X.map e.op s)
  have hIsoX : IsIso (homMk edgeX) := isIso_homMk_of_kanComplex _
  have hIsoM : IsIso (homMk (edgeX.map f)) :=
    Functor.map_isIso (mapHomotopyCategory f) (homMk edgeX)
  have hMap : Y.map e.op (f.app n s) = (edgeX.map f).edge :=
    (ConcreteCategory.congr_hom (NatTrans.naturality f e.op) s).symm
  rw [hMap, isIso_homMk_mk'_iff']
  exact hIsoM

/-- Map on Hom simplicial sets induced by `covPresheafRestrictionInternal`, landing in the
equivalence core of geometric morphisms. -/
def covPresheafMapToCore (A B : catInfinityRexSimplicial.{u}) :
    (A ⟶[SSet.{u + 1}] B) ⟶
      geometricMorphismCore (covPresheaves B.1.1) (covPresheaves A.1.1) := by
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  let : (covPresheaves A.1.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (covPresheaves B.1.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  let raw : (A ⟶[SSet.{u + 1}] B) ⟶
      (ihom (covPresheaves B.1.1)).obj (covPresheaves A.1.1) :=
    (vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1 ≫
      covPresheafRestrictionInternal A.1.1 B.1.1
  have hRangeGM : Subcomplex.range raw ≤
      geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1) := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    change IsGeometricMorphism ((SSet.functionSpaceVertexEquiv _ _).symm
      (raw.app (op ⦋0⦌) v))
    have hv : (catInfinity.homInclusion A.1 B.1).app (op ⦋0⦌) v.1 =
        SSet.functionSpaceVertexEquiv _ _ (U1.map (catInfinity.homVertexEquiv A.1 B.1 v.1)) :=
      catInfinity.homInclusion_app_vertex v.1
    have hRaw : raw.app (op ⦋0⦌) v =
        SSet.functionSpaceVertexEquiv _ _
          (covPresheafRestriction (catInfinity.homVertexEquiv A.1 B.1 v.1)) := by
      change (covPresheafRestrictionInternal A.1.1 B.1.1).app (op ⦋0⦌)
        ((catInfinity.homInclusion A.1 B.1).app (op ⦋0⦌) v.1) = _
      rw [hv, covPresheafRestrictionInternal_vertex]
      rfl
    rw [hRaw, Equiv.symm_apply_apply]
    have hvRex : IsRightExact (catInfinity.homVertexEquiv A.1 B.1 v.1) := by
      simpa using v.2 (𝟙 ⦋0⦌)
    exact covPresheafRestriction_isGeometricMorphism A.2 hvRex
  let toGM : (A ⟶[SSet.{u + 1}] B) ⟶
      (geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1) : SSet.{u + 1}) :=
    Subcomplex.lift raw hRangeGM
  let : (A ⟶[SSet.{u + 1}] B).KanComplex := kanComplex_catInfinityRexSimplicial_hom A B
  have hRangeCore : Subcomplex.range toGM ≤
      equivalenceCore (geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1) : SSet.{u + 1}) := by
    let : ((ihom (covPresheaves B.1.1)).obj (covPresheaves A.1.1)).Quasicategory :=
      quasicategory_ihom _ _
    let : (geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    rintro n _ ⟨s, rfl⟩
    intro e
    exact (isIso_homMk_iff_nonempty_invStruct _).1 (isIso_homMk_of_map_edge toGM s e)
  exact Subcomplex.lift toGM hRangeCore

theorem covPresheafMapToCore_ι (A B : catInfinityRexSimplicial.{u}) :
    covPresheafMapToCore A B ≫
        (equivalenceCore (geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1) : SSet.{u + 1})).ι ≫
        (geometricMorphisms (covPresheaves B.1.1) (covPresheaves A.1.1)).ι =
      (vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1 ≫
        covPresheafRestrictionInternal A.1.1 B.1.1 := by
  unfold covPresheafMapToCore
  rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

private theorem covPresheafMapToCore_coreLift (A B : catInfinityRexSimplicial.{u}) :
    letI : A.1.1.Quasicategory := A.1.2
    letI : B.1.1.Quasicategory := B.1.2
    U2.map (covPresheafMapToCore A B) ≫
        coreLift (RTopStrict.of (isInfinityTopos_covPresheaves B.1.1)).val
          (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)).val =
      U2.map ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1 ≫
        covPresheafRestrictionInternal A.1.1 B.1.1) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} (covPresheaves B.1.1) (covPresheaves A.1.1) := by
  unfold coreLift coreInclusion
  rw [← Category.assoc, ← U2.map_comp, ← Category.assoc, ← U2.map_comp]
  congr 2

private theorem mono_rTopHomIso_coreLift (P Q : rTopSimplicial.{u}) :
    Mono ((rTopHomIso P Q).hom ≫ coreLift P.val Q.val) := by
  have : Mono (rTopHomIso P Q).hom := IsIso.mono_of_iso _
  have : Mono (coreLift P.val Q.val) := by
    unfold coreLift coreInclusion
    have : Mono (equivalenceCoreMap (geometricMorphisms P.val.1 Q.val.1).ι) := by
      have h := equivalenceCoreMap_ι (geometricMorphisms P.val.1 Q.val.1).ι
      have hm : Mono ((equivalenceCore (geometricMorphisms P.val.1 Q.val.1 : SSet.{u + 1})).ι ≫
          (geometricMorphisms P.val.1 Q.val.1).ι) := mono_comp _ _
      rw [← h] at hm
      exact mono_of_mono _ (equivalenceCore ((ihom P.val.1).obj Q.val.1)).ι
    have : Mono (U2.map (equivalenceCoreMap (geometricMorphisms P.val.1 Q.val.1).ι)) :=
      U2.map_mono _
    have : Mono (U2.map (equivalenceCore ((ihom P.val.1).obj Q.val.1)).ι) := U2.map_mono _
    have : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} P.val.1 Q.val.1) :=
      isIso_simplicialULiftExpComparison P.val.1 Q.val.1
    have : Mono (simplicialULiftExpComparison.{u + 1, u + 2} P.val.1 Q.val.1) :=
      IsIso.mono_of_iso _
    have : Mono (U2.map (equivalenceCore ((ihom P.val.1).obj Q.val.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} P.val.1 Q.val.1) := mono_comp _ _
    exact mono_comp _ _
  exact mono_comp _ _

private theorem ulift_μ_braiding (X Y : SSet.{u + 1}) :
    Functor.LaxMonoidal.μ U2 X Y ≫ U2.map (β_ X Y).hom =
      (β_ (U2.obj X) (U2.obj Y)).hom ≫ Functor.LaxMonoidal.μ U2 Y X := by
  have h1 : (Functor.LaxMonoidal.μ U2 X Y ≫ U2.map (β_ X Y).hom) ≫ U2.map (fst Y X) =
      ((β_ (U2.obj X) (U2.obj Y)).hom ≫ Functor.LaxMonoidal.μ U2 Y X) ≫ U2.map (fst Y X) := by
    rw [Category.assoc, ← U2.map_comp, braiding_hom_fst, Category.assoc,
      Functor.Monoidal.μ_snd, Functor.Monoidal.μ_fst, braiding_hom_fst]
  have h2 : (Functor.LaxMonoidal.μ U2 X Y ≫ U2.map (β_ X Y).hom) ≫ U2.map (snd Y X) =
      ((β_ (U2.obj X) (U2.obj Y)).hom ≫ Functor.LaxMonoidal.μ U2 Y X) ≫ U2.map (snd Y X) := by
    rw [Category.assoc, ← U2.map_comp, braiding_hom_snd, Category.assoc,
      Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd, braiding_hom_snd]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  apply ULift.ext; apply Prod.ext
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) z)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) z)

private theorem uliftExpComparison_id (P : SSet.{u + 1}) :
    Functor.LaxMonoidal.ε U2 ≫ U2.map (MonoidalClosed.id P) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} P P =
    MonoidalClosed.id (U2.obj P) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← U2.map_comp,
    show (P ◁ MonoidalClosed.id P) ≫ (ihom.ev P).app P =
      uncurry (MonoidalClosed.id P) from rfl,
    MonoidalClosed.id_eq, uncurry_curry,
    show uncurry (MonoidalClosed.id (U2.obj P)) = (ρ_ (U2.obj P)).hom from by
      rw [MonoidalClosed.id_eq, uncurry_curry]]
  exact (Functor.LaxMonoidal.right_unitality U2 P).symm

private theorem rTopHomIso_inv_homLift (P Q : rTopSimplicial.{u}) :
    (rTopHomIso P Q).inv ≫ homLift P.val Q.val = coreLift P.val Q.val := by
  have h : (rTopHomIso P Q).hom ≫ coreLift P.val Q.val = homLift P.val Q.val :=
    (exists_homIso P.val Q.val).choose_spec
  rw [← h, Iso.inv_hom_id_assoc]

private theorem uliftExpComparison_comp (P Q R : SSet.{u + 1}) :
    Functor.LaxMonoidal.μ U2 ((ihom P).obj Q) ((ihom Q).obj R) ≫
      U2.map (MonoidalClosed.comp P Q R) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} P R =
    (simplicialULiftExpComparison.{u + 1, u + 2} P Q ⊗ₘ
      simplicialULiftExpComparison.{u + 1, u + 2} Q R) ≫
      MonoidalClosed.comp (U2.obj P) (U2.obj Q) (U2.obj R) := by
  have hUnc : ∀ {X Y : SSet.{u + 1}},
      uncurry (simplicialULiftExpComparison.{u + 1, u + 2} X Y) =
        Functor.LaxMonoidal.μ U2 X ((ihom X).obj Y) ≫ U2.map ((ihom.adjunction X).counit.app Y) :=
    fun {_ _} ↦ uncurry_curry _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, hUnc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← U2.map_comp,
    show (P ◁ MonoidalClosed.comp P Q R) ≫ (ihom.adjunction P).counit.app R =
      uncurry (MonoidalClosed.comp P Q R) from rfl,
    uncurry_monoidalClosed_comp, U2.map_comp, U2.map_comp,
    uncurry_natural_left, uncurry_monoidalClosed_comp]
  have hR1 : (U2.obj P ◁ (simplicialULiftExpComparison.{u + 1, u + 2} P Q ⊗ₘ
      simplicialULiftExpComparison.{u + 1, u + 2} Q R)) ≫
      (α_ (U2.obj P) ((ihom (U2.obj P)).obj (U2.obj Q)) ((ihom (U2.obj Q)).obj (U2.obj R))).inv ≫
      ((ihom.adjunction (U2.obj P)).counit.app (U2.obj Q) ▷
        ((ihom (U2.obj Q)).obj (U2.obj R))) ≫
      (ihom.adjunction (U2.obj Q)).counit.app (U2.obj R) =
      (α_ (U2.obj P) (U2.obj ((ihom P).obj Q)) (U2.obj ((ihom Q).obj R))).inv ≫
      (Functor.LaxMonoidal.μ U2 P ((ihom P).obj Q) ▷ U2.obj ((ihom Q).obj R)) ≫
      (U2.map ((ihom.adjunction P).counit.app Q) ▷ U2.obj ((ihom Q).obj R)) ≫
      (U2.obj Q ◁ simplicialULiftExpComparison.{u + 1, u + 2} Q R) ≫
      (ihom.adjunction (U2.obj Q)).counit.app (U2.obj R) := by
    have hAssoc : (U2.obj P ◁ (simplicialULiftExpComparison.{u + 1, u + 2} P Q ⊗ₘ
        simplicialULiftExpComparison.{u + 1, u + 2} Q R)) ≫
        (α_ (U2.obj P) ((ihom (U2.obj P)).obj (U2.obj Q)) ((ihom (U2.obj Q)).obj (U2.obj R))).inv =
        (α_ (U2.obj P) (U2.obj ((ihom P).obj Q)) (U2.obj ((ihom Q).obj R))).inv ≫
        ((U2.obj P ◁ simplicialULiftExpComparison.{u + 1, u + 2} P Q) ⊗ₘ
          simplicialULiftExpComparison.{u + 1, u + 2} Q R) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [← Category.assoc, hAssoc, Category.assoc]
    congr 1
    rw [← Category.assoc, tensorHom_def', Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
      show (U2.obj P ◁ simplicialULiftExpComparison.{u + 1, u + 2} P Q) ≫
        (ihom.adjunction (U2.obj P)).counit.app (U2.obj Q) =
        uncurry (simplicialULiftExpComparison.{u + 1, u + 2} P Q) from rfl,
      hUnc, comp_whiskerRight_assoc, ← Category.assoc,
      whisker_exchange, Category.assoc]
    congr 1
  rw [hR1]
  have hR2 : (U2.obj Q ◁ simplicialULiftExpComparison.{u + 1, u + 2} Q R) ≫
      (ihom.adjunction (U2.obj Q)).counit.app (U2.obj R) =
      Functor.LaxMonoidal.μ U2 Q ((ihom Q).obj R) ≫ U2.map ((ihom.adjunction Q).counit.app R) :=
    hUnc
  have hNatL : U2.map ((ihom.adjunction P).counit.app Q) ▷ U2.obj ((ihom Q).obj R) ≫
      Functor.LaxMonoidal.μ U2 Q ((ihom Q).obj R) =
      Functor.LaxMonoidal.μ U2 (P ⊗ ((ihom P).obj Q)) ((ihom Q).obj R) ≫
        U2.map (((ihom.adjunction P).counit.app Q) ▷ ((ihom Q).obj R)) :=
    Functor.LaxMonoidal.μ_natural_left U2 ((ihom.adjunction P).counit.app Q) ((ihom Q).obj R)
  rw [hR2, ← Category.assoc (U2.map _ ▷ _), hNatL, Category.assoc, ← U2.map_comp]
  have hAssocU := Functor.LaxMonoidal.associativity U2 P ((ihom P).obj Q) ((ihom Q).obj R)
  have hAssocU' : (U2.obj P ◁ Functor.LaxMonoidal.μ U2 ((ihom P).obj Q) ((ihom Q).obj R)) ≫
      Functor.LaxMonoidal.μ U2 P (((ihom P).obj Q) ⊗ ((ihom Q).obj R)) ≫
      U2.map (α_ P ((ihom P).obj Q) ((ihom Q).obj R)).inv =
      (α_ (U2.obj P) (U2.obj ((ihom P).obj Q)) (U2.obj ((ihom Q).obj R))).inv ≫
      (Functor.LaxMonoidal.μ U2 P ((ihom P).obj Q) ▷ U2.obj ((ihom Q).obj R)) ≫
      Functor.LaxMonoidal.μ U2 (P ⊗ ((ihom P).obj Q)) ((ihom Q).obj R) := by
    rw [Iso.eq_inv_comp]
    have h1 := congrArg (· ≫ U2.map (α_ P ((ihom P).obj Q) ((ihom Q).obj R)).inv) hAssocU.symm
    simpa only [Category.assoc, ← U2.map_comp, Iso.hom_inv_id, U2.map_id, Category.comp_id] using h1
  simp only [← Category.assoc]
  exact congrArg (· ≫ U2.map (((ihom.adjunction P).counit.app Q ▷ ((ihom Q).obj R)) ≫
    (ihom.adjunction Q).counit.app R)) (by simpa only [Category.assoc] using hAssocU')

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Enriched presheaf functor from the opposite of `catInfinityRexSimplicial` (lifted to `SSet.{u+2}`)
to `rTopSimplicial.{u}`, sending `A` to `covPresheaves A` and `f : A ⟶ B` to
`covPresheafRestriction f`. -/
def covPresheafEnrichedFunctor :
    EnrichedFunctor SSet.{u + 2}
      (NativeCoherentOpposite.O (coherentYonedaLift catInfinityRexSimplicial.{u}))
      rTopSimplicial.{u} where
  obj X :=
    letI : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    RTopStrict.of (isInfinityTopos_covPresheaves X.unop.down.1.1)
  map X Y :=
    letI : X.unop.down.1.1.Quasicategory := X.unop.down.1.2
    letI : Y.unop.down.1.1.Quasicategory := Y.unop.down.1.2
    U2.map (covPresheafMapToCore Y.unop.down X.unop.down) ≫
      (rTopHomIso (RTopStrict.of (isInfinityTopos_covPresheaves X.unop.down.1.1))
        (RTopStrict.of (isInfinityTopos_covPresheaves Y.unop.down.1.1))).inv
  map_id X := by
    let A := X.unop.down
    let : A.1.1.Quasicategory := A.1.2
    let P := RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)
    have hMono := mono_rTopHomIso_coreLift P P
    rw [← cancel_mono ((rTopHomIso P P).hom ≫ coreLift P.val P.val)]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, covPresheafMapToCore_coreLift]
    have hR : eId SSet.{u + 2} P ≫ (rTopHomIso P P).hom ≫ coreLift P.val P.val =
        MonoidalClosed.id (U2.obj P.val.1) := by
      change eId SSet.{u + 2} P ≫ (exists_homIso P.val P.val).choose.hom ≫ coreLift P.val P.val = _
      rw [(exists_homIso P.val P.val).choose_spec]
      unfold homLift
      change (eId SSet.{u + 2} P ≫ rTopSubcategory.{u}.inclusion.map P P) ≫
        catInfinity.homInclusion P.val P.val = _
      rw [rTopSubcategory.{u}.inclusion.map_id P]
      exact catInfinity.eId_homInclusion P.val
    rw [hR]
    have hIdA : eId SSet.{u + 2} X ≫ U2.map ((vertexSpannedSubcomplex _).ι ≫
        catInfinity.homInclusion A.1 A.1) =
        Functor.LaxMonoidal.ε U2 ≫ U2.map (MonoidalClosed.id (U1.obj A.1.1)) := by
      change (Functor.LaxMonoidal.ε U2 ≫ U2.map (eId SSet.{u + 1} A)) ≫ _ = _
      rw [Category.assoc, ← U2.map_comp, ← Category.assoc]
      congr 2
      have hSub : eId SSet.{u + 1} A ≫ (vertexSpannedSubcomplex _).ι = eId SSet.{u + 1} A.1 := rfl
      rw [hSub, catInfinity.eId_homInclusion]
    rw [show (vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 A.1 ≫
          covPresheafRestrictionInternal A.1.1 A.1.1 =
        ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 A.1) ≫
          covPresheafRestrictionInternal A.1.1 A.1.1 from (Category.assoc _ _ _).symm,
      U2.map_comp, ← Category.assoc, ← Category.assoc, hIdA,
      Category.assoc (Functor.LaxMonoidal.ε U2), ← U2.map_comp,
      covPresheafRestrictionInternal_id, Category.assoc]
    exact uliftExpComparison_id (covPresheaves A.1.1)
  map_comp X Y Z := by
    let A := Z.unop.down
    let B := Y.unop.down
    let C := X.unop.down
    let : A.1.1.Quasicategory := A.1.2
    let : B.1.1.Quasicategory := B.1.2
    let : C.1.1.Quasicategory := C.1.2
    let PA := RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)
    let PB := RTopStrict.of (isInfinityTopos_covPresheaves B.1.1)
    let PC := RTopStrict.of (isInfinityTopos_covPresheaves C.1.1)
    have hMono := mono_rTopHomIso_coreLift PC PA
    rw [← cancel_mono ((rTopHomIso PC PA).hom ≫ coreLift PC.val PA.val)]
    have hLHS : eComp SSet.{u + 2} X Y Z ≫
        (U2.map (covPresheafMapToCore A C) ≫ (rTopHomIso PC PA).inv) ≫
        (rTopHomIso PC PA).hom ≫ coreLift PC.val PA.val =
        (β_ _ _).hom ≫
        (U2.map ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1) ⊗ₘ
          U2.map ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion B.1 C.1)) ≫
        Functor.LaxMonoidal.μ U2 _ _ ≫
        U2.map (MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) (U1.obj C.1.1) ≫
          covPresheafRestrictionInternal A.1.1 C.1.1) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} PC.val.1 PA.val.1 := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, covPresheafMapToCore_coreLift]
      change ((β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (eComp SSet.{u + 1} A B C)) ≫ _ = _
      simp only [Category.assoc]
      congr 1
      rw [← U2.map_comp_assoc]
      have hSubComp : eComp SSet.{u + 1} A B C ≫ (vertexSpannedSubcomplex _).ι ≫
          catInfinity.homInclusion A.1 C.1 ≫ covPresheafRestrictionInternal A.1.1 C.1.1 =
          (((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1) ⊗ₘ
            ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion B.1 C.1)) ≫
            (MonoidalClosed.comp (U1.obj A.1.1) (U1.obj B.1.1) (U1.obj C.1.1) ≫
              covPresheafRestrictionInternal A.1.1 C.1.1) := by
        have hLift : eComp SSet.{u + 1} A B C ≫ (vertexSpannedSubcomplex _).ι =
            ((vertexSpannedSubcomplex _).ι ⊗ₘ (vertexSpannedSubcomplex _).ι) ≫
              eComp SSet.{u + 1} A.1 B.1 C.1 := rfl
        rw [← Category.assoc (eComp SSet.{u + 1} A B C), hLift, Category.assoc,
          ← Category.assoc (eComp SSet.{u + 1} A.1 B.1 C.1), catInfinity.eComp_homInclusion,
          ← Category.assoc, tensorHom_comp_tensorHom_assoc, Category.assoc]
      rw [hSubComp, U2.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc]
      rfl
    have hRHS : ((U2.map (covPresheafMapToCore B C) ≫ (rTopHomIso PC PB).inv) ⊗ₘ
        (U2.map (covPresheafMapToCore A B) ≫ (rTopHomIso PB PA).inv)) ≫
        eComp SSet.{u + 2} PC PB PA ≫ (rTopHomIso PC PA).hom ≫ coreLift PC.val PA.val =
        (U2.map ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion B.1 C.1 ≫
          covPresheafRestrictionInternal B.1.1 C.1.1) ⊗ₘ
          U2.map ((vertexSpannedSubcomplex _).ι ≫ catInfinity.homInclusion A.1 B.1 ≫
          covPresheafRestrictionInternal A.1.1 B.1.1)) ≫
        (simplicialULiftExpComparison.{u + 1, u + 2} PC.val.1 PB.val.1 ⊗ₘ
          simplicialULiftExpComparison.{u + 1, u + 2} PB.val.1 PA.val.1) ≫
        MonoidalClosed.comp (U2.obj PC.val.1) (U2.obj PB.val.1) (U2.obj PA.val.1) := by
      change _ ≫ eComp SSet.{u + 2} PC PB PA ≫
        (exists_homIso PC.val PA.val).choose.hom ≫ coreLift PC.val PA.val = _
      rw [(exists_homIso PC.val PA.val).choose_spec]
      unfold homLift
      have hCompR : eComp SSet.{u + 2} PC PB PA ≫ (rTopSubcategory.{u}.hom PC.val PA.val).ι ≫
          catInfinity.homInclusion PC.val PA.val =
          (homLift PC.val PB.val ⊗ₘ homLift PB.val PA.val) ≫
            MonoidalClosed.comp (U2.obj PC.val.1) (U2.obj PB.val.1) (U2.obj PA.val.1) := by
        change rTopSubcategory.{u}.comp PC.val PB.val PA.val ≫
          (rTopSubcategory.{u}.hom PC.val PA.val).ι ≫ catInfinity.homInclusion PC.val PA.val = _
        rw [rTopSubcategory.{u}.comp_ι_assoc PC.val PB.val PA.val (catInfinity.homInclusion _ _),
          catInfinity.eComp_homInclusion, tensorHom_comp_tensorHom_assoc]
        rfl
      rw [hCompR, ← Category.assoc, tensorHom_comp_tensorHom,
        Category.assoc (U2.map (covPresheafMapToCore B C)), rTopHomIso_inv_homLift PC PB,
        covPresheafMapToCore_coreLift B C,
        Category.assoc (U2.map (covPresheafMapToCore A B)), rTopHomIso_inv_homLift PB PA,
        covPresheafMapToCore_coreLift A B, tensorHom_comp_tensorHom_assoc]
      rfl
    change (eComp SSet.{u + 2} X Y Z ≫
        (U2.map (covPresheafMapToCore A C) ≫ (rTopHomIso PC PA).inv)) ≫
        (rTopHomIso PC PA).hom ≫ coreLift PC.val PA.val =
      (((U2.map (covPresheafMapToCore B C) ≫ (rTopHomIso PC PB).inv) ⊗ₘ
        (U2.map (covPresheafMapToCore A B) ≫ (rTopHomIso PB PA).inv)) ≫
        eComp SSet.{u + 2} PC PB PA) ≫ (rTopHomIso PC PA).hom ≫ coreLift PC.val PA.val
    conv_lhs => rw [Category.assoc]
    conv_rhs => rw [Category.assoc]
    rw [hLHS, hRHS, covPresheafRestrictionInternal_comp]
    let ιAB : (A ⟶[SSet.{u + 1}] B) ⟶ (A.1 ⟶[SSet.{u + 1}] B.1) := (vertexSpannedSubcomplex _).ι
    let ιBC : (B ⟶[SSet.{u + 1}] C) ⟶ (B.1 ⟶[SSet.{u + 1}] C.1) := (vertexSpannedSubcomplex _).ι
    have hBr : (β_ (U2.obj (B ⟶[SSet.{u + 1}] C)) (U2.obj (A ⟶[SSet.{u + 1}] B))).hom ≫
        (U2.map (ιAB ≫ catInfinity.homInclusion A.1 B.1) ⊗ₘ
          U2.map (ιBC ≫ catInfinity.homInclusion B.1 C.1)) ≫
        Functor.LaxMonoidal.μ U2 _ _ ≫
        U2.map (β_ ((ihom (U1.obj A.1.1)).obj (U1.obj B.1.1))
          ((ihom (U1.obj B.1.1)).obj (U1.obj C.1.1))).hom ≫
        U2.map (covPresheafRestrictionInternal B.1.1 C.1.1 ⊗ₘ
          covPresheafRestrictionInternal A.1.1 B.1.1) =
        (U2.map (ιBC ≫ catInfinity.homInclusion B.1 C.1 ≫
          covPresheafRestrictionInternal B.1.1 C.1.1) ⊗ₘ
          U2.map (ιAB ≫ catInfinity.homInclusion A.1 B.1 ≫
          covPresheafRestrictionInternal A.1.1 B.1.1)) ≫
        Functor.LaxMonoidal.μ U2 _ _ := by
      rw [← Category.assoc (Functor.LaxMonoidal.μ U2 _ _), ulift_μ_braiding, Category.assoc,
        ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, ← Category.assoc,
        Category.assoc (β_ _ _).hom, BraidedCategory.braiding_naturality,
        ← Category.assoc (β_ _ _).hom, SymmetricCategory.symmetry, Category.id_comp,
        ← Category.assoc, tensorHom_comp_tensorHom, ← U2.map_comp, ← U2.map_comp]
      simp only [Category.assoc]
    have hStep := congrArg (· ≫ U2.map (MonoidalClosed.comp (covPresheaves C.1.1)
        (covPresheaves B.1.1) (covPresheaves A.1.1)) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} (covPresheaves C.1.1) (covPresheaves A.1.1)) hBr
    simp only [U2.map_comp, Category.assoc] at hStep ⊢
    exact hStep.trans (congrArg (_ ≫ ·) (uliftExpComparison_comp (covPresheaves C.1.1)
      (covPresheaves B.1.1) (covPresheaves A.1.1)))

/-- Swap isomorphism between `coherentYonedaLift (O B)` and `O (coherentYonedaLift B)`. -/
def liftOppositeIso (B : SmallSimplicialCategory.{u + 1}) :
    coherentYonedaLift (NativeCoherentOpposite.O B) ⟶
      NativeCoherentOpposite.O (coherentYonedaLift B) where
  obj x := Opposite.op (ULift.up x.down.unop)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u + 2} (C := coherentYonedaLift (NativeCoherentOpposite.O B)) x y z ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u + 2} (C := NativeCoherentOpposite.O (coherentYonedaLift B))
        (Opposite.op (ULift.up x.down.unop)) (Opposite.op (ULift.up y.down.unop))
        (Opposite.op (ULift.up z.down.unop))
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    change Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map ((β_ _ _).hom ≫ eComp SSet.{u + 1} z.down.unop y.down.unop x.down.unop) =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ U2 _ _ ≫ U2.map (eComp SSet.{u + 1} z.down.unop y.down.unop x.down.unop)
    rw [U2.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ U2.map (eComp SSet.{u + 1} z.down.unop y.down.unop x.down.unop))
      (ulift_μ_braiding _ _)

/-- The coherent nerve of `covPresheafEnrichedFunctor`:
`(catInfinityRex.{u} : SSet.{u + 1}).op↑ ⟶ (rTop.{u} : SSet.{u + 2})`. -/
def covPresheafNerveFunctor :
    U2.obj (catInfinityRex.{u} : SSet.{u + 1}).op ⟶ (rTop.{u} : SSet.{u + 2}) :=
  U2.map (opFunctor.map catInfinityRexNerveIso.{u}.inv) ≫
    U2.map (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} catInfinityRexSimplicial.{u})).hom ≫
    (coherentYonedaLiftNerveIso (NativeCoherentOpposite.O catInfinityRexSimplicial.{u})).hom ≫
    simplicialNerveFunctor.map (liftOppositeIso catInfinityRexSimplicial.{u}) ≫
    simplicialNerveFunctor.map covPresheafEnrichedFunctor.{u} ≫
    rTopNerveIso.{u}.hom

/-! ### Section 3: Strict exponential swap and co-Yoneda identification -/

/-- Locally small co-Yoneda embedding `Tᵒᵖ ⟶ Fun(T, 𝒮)` obtained by transposing
`locallySmallYonedaEmbedding T hLocal`. -/
def coYoneda (T : SSet.{u + 1}) [T.Quasicategory]
    (hLocal : ∀ x y : T _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    T.op ⟶ (ihom T).obj spaces.{u} :=
  curry ((β_ T T.op).hom ≫ uncurry (locallySmallYonedaEmbedding T hLocal))

/-- Factorization of the transpose of `printedYonedaEmbedding A` through
`coherentCovariantEmbedding (RS A)`. -/
private theorem printedCoYoneda_factor (A : SSet.{v}) :
    curry ((β_ ((SSet.uliftFunctor.{v + 1, v}).obj A) ((SSet.uliftFunctor.{v + 1, v}).obj A.op)).hom ≫
        uncurry (printedYonedaEmbedding A)) =
      oldPresentation A ≫ coherentCovariantEmbedding (RS A) ≫
        (pre ((SSet.uliftFunctor.{v + 1, v}).map (spaceUnit A))).app spaces.{v} := by
  apply uncurry_injective
  have hPre : ∀ {X Y T W : SSet.{v + 1}} (j : X ⟶ Y) (g : T ⟶ (ihom Y).obj W),
      uncurry (g ≫ (pre j).app W) = (j ▷ T) ≫ uncurry g := by
    intro X Y T W j g
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩; rfl
  rw [uncurry_curry, printedYonedaEmbedding, uncurry_curry]
  conv_rhs => rw [← Category.assoc]
  rw [hPre, uncurry_natural_left, coherentCovariantEmbedding, uncurry_curry,
    ← MonoidalCategory.tensorHom_def_assoc]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨x⟩, ⟨q⟩⟩
  let F := (opFunctor.map (spaceUnit A) ≫ (reversedNerveIso (B A)).hom).app d q
  let G := (spaceUnit A).app d x
  change (printedYonedaMap A).app d
      ((Functor.LaxMonoidal.μ (SSet.uliftFunctor.{v + 1, v}) A.op A).app d (ULift.up q, ULift.up x)) =
    (liftedProductNerveLabel (coherentTwoVariableHom (B A) (RS A))).app d (ULift.up F, ULift.up G)
  rw [liftedProduct_apply, printedYonedaMap_simplex, liftedProductNerveLabel_simplex]

/-- The transpose of `printedYonedaEmbedding A` is fully faithful. -/
theorem isFullyFaithful_printedCoYoneda (A : SSet.{v}) :
    SimplicialMap.IsFullyFaithful
      (curry ((β_ ((SSet.uliftFunctor.{v + 1, v}).obj A)
        ((SSet.uliftFunctor.{v + 1, v}).obj A.op)).hom ≫ uncurry (printedYonedaEmbedding A))) := by
  rw [printedCoYoneda_factor]
  let : ((SSet.uliftFunctor.{v + 1, v}).obj (simplicialNerveFunctor.obj (B A))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _ (RS A))
  let : ((SSet.uliftFunctor.{v + 1, v}).obj
      (simplicialNerveFunctor.obj (NativeCoherentOpposite.O (B A)))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _ (RSop A))
  have hj : SSet.categoricalEquivalences
      ((pre ((SSet.uliftFunctor.{v + 1, v}).map (spaceUnit A))).app spaces.{v}) :=
    (SSet.categoricalEquivalences_iff_pre _).1
      (categoricalEquivalences_uliftFunctor_map
        (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
      spaces.{v}
  exact fullyFaithful_comp _ _
    (fullyFaithful_of_categorical _ (oldPresentation_isCategoricalEquivalence A))
    (fullyFaithful_comp _ _
      (fullyFaithful_of_rightMap_geometric _ (coherentCovariantEmbedding_geometric (RS A)))
      (fullyFaithful_of_categorical _ hj))

private theorem isFullyFaithful_of_comp_isFullyFaithful {X Y Z : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  intro x y
  have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (f ≫ g)).1 hfg x y
  have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    g).1 hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h1
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) x)
      (f.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
      (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace ((f ≫ g).app (op ⦋0⦌) x)
      ((f ≫ g).app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h1 h2 ⊢
  rw [Functor.map_comp] at h1
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap g
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)))

/-- The locally small co-Yoneda embedding `coYoneda T hLocal : Tᵒᵖ ⟶ Fun(T, 𝒮)` is fully faithful. -/
theorem isFullyFaithful_coYoneda (T : SSet.{u + 1}) [T.Quasicategory]
    (hLocal : ∀ x y : T _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    SimplicialMap.IsFullyFaithful (coYoneda T hLocal) := by
  let : T.op.Quasicategory := quasicategory_op
  let : (U2.obj T).Quasicategory := (quasicategory_ulift_iff T).2 inferInstance
  let : (U2.obj T.op).Quasicategory := (quasicategory_ulift_iff T.op).2 inferInstance
  let : (U2.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U2.obj ((ihom T).obj spaces.{u})).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U2.obj T)).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (coherentIso.{u + 2}).KanComplex := coherentIso_kanComplex
  have hj := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding T hLocal
  let Φ : U2.obj ((ihom T).obj spaces.{u}) ⟶ (ihom (U2.obj T)).obj spaces.{u + 1} :=
    simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u} ≫
      (ihom (U2.obj T)).map spacesValueUniverseLift.{u}
  have hΦff : SimplicialMap.IsFullyFaithful Φ := by
    let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u}) :=
      isIso_simplicialULiftExpComparison T spaces.{u}
    exact fullyFaithful_comp _ _
      (fullyFaithful_of_categorical _ (MorphismProperty.of_isIso _ _))
      (isFullyFaithful_ihom_map spacesValueUniverseLift_isFullyFaithful.{u})
  have hEq : U2.map (coYoneda T hLocal) ≫ Φ =
      curry ((β_ (U2.obj T) (U2.obj T.op)).hom ≫
        uncurry (U2.map (locallySmallYonedaEmbedding T hLocal) ≫ presheavesValueLift T)) := by
    apply uncurry_injective
    dsimp only [Φ, presheavesValueLift]
    rw [uncurry_curry, ← Category.assoc, uncurry_natural_right, ← Category.assoc,
      uncurry_natural_right, ← Category.assoc]
    congr 1
    have hCmp : ∀ {X Y S : SSet.{u + 1}} (a : S ⟶ (ihom X).obj Y),
        uncurry (U2.map a ≫ simplicialULiftExpComparison.{u + 1, u + 2} X Y) =
          Functor.LaxMonoidal.μ U2 X S ≫ U2.map (uncurry a) := by
      intro X Y S a
      rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
        Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]
    rw [hCmp, hCmp, coYoneda, uncurry_curry, U2.map_comp, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ U2.map (uncurry (locallySmallYonedaEmbedding T hLocal))) ?_
    exact ulift_μ_braiding T T.op
  have hHom : AreHomotopic (U2.map (coYoneda T hLocal) ≫ Φ)
      (curry ((β_ (U2.obj T) (U2.obj T.op)).hom ≫ uncurry (printedYonedaEmbedding T))) := by
    rw [hEq]
    obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hj
    let H' : U2.obj T.op ⊗ coherentIso.{u + 2} ⟶ (ihom (U2.obj T)).obj spaces.{u + 1} :=
      curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry H)
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hH0, uncurry_natural_left,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry H) ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩; rfl
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hH1, uncurry_natural_left,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry H) ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩; rfl
  have hCompFF : SimplicialMap.IsFullyFaithful (U2.map (coYoneda T hLocal) ≫ Φ) :=
    isFullyFaithful_of_areHomotopic hHom.symm (isFullyFaithful_printedCoYoneda T)
  have hUff : SimplicialMap.IsFullyFaithful (U2.map (coYoneda T hLocal)) :=
    isFullyFaithful_of_comp_isFullyFaithful hΦff hCompFF
  exact (isFullyFaithful_ulift_iff (coYoneda T hLocal)).1 hUff

/-- Every ∞-topos is locally `u`-small (right mapping spaces are essentially `u`-small). -/
theorem isLocallySmall_of_isInfinityTopos {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T) :
    ∀ x y : T _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  exact (IsInfinityTopos.isIndAccessible_and_universal_and_effective hT).1.1.isAccessibleQuasicategory.1

/-- The full subcategory `Corep(T) ⊆ Fun(T, 𝒮)` of corepresentable functors, equivalent to `Tᵒᵖ`. -/
def corepTopos {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T) :
    ((ihom T).obj spaces.{u}).Subcomplex :=
  letI : T.Quasicategory := hT.quasicategory_ambient
  fullSubcategory ((ihom T).obj spaces.{u})
    (essentialImageProperty (coYoneda T (isLocallySmall_of_isInfinityTopos hT)))

/-- Canonical categorical equivalence `Tᵒᵖ ⟶ Corep(T)`. -/
def corepEquiv {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T) :
    T.op ⟶ (corepTopos hT : SSet.{u + 1}) :=
  letI : T.Quasicategory := hT.quasicategory_ambient
  letI : T.op.Quasicategory := quasicategory_op
  letI : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  Subcomplex.lift (coYoneda T (isLocallySmall_of_isInfinityTopos hT))
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩)

theorem corepEquiv_ι {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T) :
    corepEquiv hT ≫ (corepTopos hT).ι =
      letI : T.Quasicategory := hT.quasicategory_ambient
      coYoneda T (isLocallySmall_of_isInfinityTopos hT) :=
  Subcomplex.lift_ι _ _

theorem isCategoricalEquivalence_corepEquiv {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    SimplicialMap.IsCategoricalEquivalence (corepEquiv hT) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : T.op.Quasicategory := quasicategory_op
  let : (U2.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hFF : SimplicialMap.IsFullyFaithful (coYoneda T (isLocallySmall_of_isInfinityTopos hT)) :=
    isFullyFaithful_coYoneda T (isLocallySmall_of_isInfinityTopos hT)
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  refine ⟨⟨fun y ↦ ?_⟩, fun x y ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨x, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero _ y.1).1 y.2
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom T).obj spaces.{u})
      (essentialImageProperty (coYoneda T (isLocallySmall_of_isInfinityTopos hT)))).ordinary
    refine ⟨HomotopyCategory.mk x, ⟨ff.preimageIso ?_⟩⟩
    exact eqToIso (congrArg (fun f : T.op ⟶ _ ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) x))
      (corepEquiv_ι hT)) ≪≫ iso
  · have hff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      (coYoneda T (isLocallySmall_of_isInfinityTopos hT))).1 hFF x y
    rw [← corepEquiv_ι hT, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hff
    have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (corepTopos hT).ι
        ((corepEquiv hT).app (op ⦋0⦌) x) ((corepEquiv hT).app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι
        (C := (ihom T).obj spaces.{u})
        (essentialImageProperty (coYoneda T (isLocallySmall_of_isInfinityTopos hT)))
        ((corepEquiv hT).app (op ⦋0⦌) x) ((corepEquiv hT).app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      ((corepEquiv hT).app (op ⦋0⦌) x) ((corepEquiv hT).app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (((corepEquiv hT ≫ (corepTopos hT).ι).app (op ⦋0⦌)) x)
      (((corepEquiv hT ≫ (corepTopos hT).ι).app (op ⦋0⦌)) y)
    rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hff ⊢
    exact (categoricalEquivalences.cancel_right_of_respectsIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (corepEquiv hT) x y)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (corepTopos hT).ι
        ((corepEquiv hT).app (op ⦋0⦌) x) ((corepEquiv hT).app (op ⦋0⦌) y))).1 hff

/-- Forward map of `expSwap`. -/
def expSwapHom (T : SSet.{u + 1}) (A : SSet.{u}) :
    (ihom T).obj (covPresheaves A) ⟶ (ihom (U1.obj A)).obj ((ihom T).obj spaces.{u}) :=
  curry (curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
    uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A))))))

/-- Inverse map of `expSwap`. -/
def expSwapInv (T : SSet.{u + 1}) (A : SSet.{u}) :
    (ihom (U1.obj A)).obj ((ihom T).obj spaces.{u}) ⟶ (ihom T).obj (covPresheaves A) :=
  curry (curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
    uncurry (uncurry (𝟙 ((ihom (U1.obj A)).obj ((ihom T).obj spaces.{u}))))))

private theorem uncurry_uncurry_expSwapHom (T : SSet.{u + 1}) (A : SSet.{u}) :
    uncurry (uncurry (expSwapHom T A)) =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A)))) := by
  dsimp only [expSwapHom]; rw [uncurry_curry, uncurry_curry]

private theorem uncurry_uncurry_expSwapInv (T : SSet.{u + 1}) (A : SSet.{u}) :
    uncurry (uncurry (expSwapInv T A)) =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        uncurry (uncurry (𝟙 ((ihom (U1.obj A)).obj ((ihom T).obj spaces.{u})))) := by
  dsimp only [expSwapInv]; rw [uncurry_curry, uncurry_curry]

/-- Strict exponential swap isomorphism
`Fun(T, Fun(A↑, 𝒮)) ≅ Fun(A↑, Fun(T, 𝒮))` in `SSet.{u + 1}`. -/
def expSwap (T : SSet.{u + 1}) (A : SSet.{u}) :
    (ihom T).obj (covPresheaves A) ≅ (ihom (U1.obj A)).obj ((ihom T).obj spaces.{u}) where
  hom := expSwapHom T A
  inv := expSwapInv T A
  hom_inv_id := by
    apply uncurry_injective; apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_expSwapInv]
    have hLift : (U1.obj A ◁ (T ◁ expSwapHom T A)) ≫
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
          (T ◁ (U1.obj A ◁ expSwapHom T A)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t, f⟩; rfl
    rw [← Category.assoc, hLift, Category.assoc]
    have hUn : (T ◁ (U1.obj A ◁ expSwapHom T A)) ≫
        uncurry (uncurry (𝟙 ((ihom (U1.obj A)).obj ((ihom T).obj spaces.{u})))) =
        uncurry (uncurry (expSwapHom T A)) := rfl
    rw [hUn, uncurry_uncurry_expSwapHom, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A)))))]
    congr 1
  inv_hom_id := by
    apply uncurry_injective; apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_expSwapHom]
    have hLift : (T ◁ (U1.obj A ◁ expSwapInv T A)) ≫
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
          (U1.obj A ◁ (T ◁ expSwapInv T A)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, f⟩; rfl
    rw [← Category.assoc, hLift, Category.assoc]
    have hUn : (U1.obj A ◁ (T ◁ expSwapInv T A)) ≫
        uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A)))) =
        uncurry (uncurry (expSwapInv T A)) := rfl
    rw [hUn, uncurry_uncurry_expSwapInv, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (uncurry (uncurry (𝟙 ((ihom (U1.obj A)).obj ((ihom T).obj spaces.{u})))))]
    congr 1

theorem expSwap_vertex {T : SSet.{u + 1}} {A : SSet.{u}} (G : T ⟶ covPresheaves A) :
    (expSwap T A).hom.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ G) =
      SSet.functionSpaceVertexEquiv _ _ (curry ((β_ T (U1.obj A)).hom ≫ uncurry G)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply uncurry_injective; apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  change (T ◁ (U1.obj A ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) ≫
      uncurry (uncurry (expSwapHom T A)) = _
  rw [uncurry_uncurry_expSwapHom]
  have h1 : (T ◁ (U1.obj A ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) ≫
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        (U1.obj A ◁ (T ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, s⟩; rfl
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : (U1.obj A ◁ (T ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) ≫
      uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A)))) =
      (U1.obj A ◁ fst T (Δ[0] : SSet.{u + 1})) ≫ uncurry G := by
    have hA : (U1.obj A ◁ (T ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) ≫
        (U1.obj A ◁ (ihom.adjunction T).counit.app (covPresheaves A)) =
        U1.obj A ◁ (fst T (Δ[0] : SSet.{u + 1}) ≫ G) := by
      rw [← whiskerLeft_comp,
        show (T ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G)) ≫
          (ihom.adjunction T).counit.app (covPresheaves A) =
          uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G)) from rfl,
        uncurry_functionSpaceVertex]
    change (U1.obj A ◁ (T ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ G))) ≫
        (U1.obj A ◁ (ihom.adjunction T).counit.app (covPresheaves A)) ≫
        (ihom.adjunction (U1.obj A)).counit.app spaces.{u} = _
    rw [← Category.assoc, hA, whiskerLeft_comp, Category.assoc]
    rfl
  rw [h2, ← Category.assoc]
  have hR : uncurry (uncurry (SSet.yonedaEquiv.symm
      (SSet.functionSpaceVertexEquiv (U1.obj A) ((ihom T).obj spaces.{u})
        (curry ((β_ T (U1.obj A)).hom ≫ uncurry G))))) =
      (T ◁ fst (U1.obj A) (Δ[0] : SSet.{u + 1})) ≫ (β_ T (U1.obj A)).hom ≫ uncurry G := by
    have hB : uncurry (SSet.yonedaEquiv.symm
        (SSet.functionSpaceVertexEquiv (U1.obj A) ((ihom T).obj spaces.{u})
          (curry ((β_ T (U1.obj A)).hom ≫ uncurry G)))) =
        fst (U1.obj A) (Δ[0] : SSet.{u + 1}) ≫ curry ((β_ T (U1.obj A)).hom ≫ uncurry G) :=
      uncurry_functionSpaceVertex _
    change (T ◁ uncurry (SSet.yonedaEquiv.symm
        (SSet.functionSpaceVertexEquiv (U1.obj A) ((ihom T).obj spaces.{u})
          (curry ((β_ T (U1.obj A)).hom ≫ uncurry G))))) ≫
        (ihom.adjunction T).counit.app spaces.{u} = _
    rw [hB, whiskerLeft_comp, Category.assoc,
      show (T ◁ curry ((β_ T (U1.obj A)).hom ≫ uncurry G)) ≫
        (ihom.adjunction T).counit.app spaces.{u} =
        uncurry (curry ((β_ T (U1.obj A)).hom ≫ uncurry G)) from rfl,
      uncurry_curry]
  rw [hR, ← Category.assoc]
  refine congrArg (· ≫ uncurry G) ?_
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, s⟩; rfl

set_option maxHeartbeats 400000 in
/-- Strict naturality of `expSwap` with respect to `covPresheafRestrictionInternal`. -/
theorem expSwap_natural_comp (T : SSet.{u + 1}) (A B : SSet.{u}) :
    ((expSwap T B).hom ⊗ₘ 𝟙 ((ihom (U1.obj A)).obj (U1.obj B))) ≫
        (β_ _ _).hom ≫
        MonoidalClosed.comp (U1.obj A) (U1.obj B) ((ihom T).obj spaces.{u}) =
      (𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
        MonoidalClosed.comp T (covPresheaves B) (covPresheaves A) ≫
        (expSwap T A).hom := by
  apply uncurry_injective; apply uncurry_injective
  have hL : uncurry (uncurry (((expSwap T B).hom ⊗ₘ 𝟙 ((ihom (U1.obj A)).obj (U1.obj B))) ≫
      (β_ _ _).hom ≫ MonoidalClosed.comp (U1.obj A) (U1.obj B) ((ihom T).obj spaces.{u}))) =
      lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
        (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
        (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
      uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves B)))) := by
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
      uncurry_monoidalClosed_comp]
    have h1 : (T ◁ (U1.obj A ◁ ((expSwap T B).hom ⊗ₘ 𝟙 _) ≫ U1.obj A ◁ (β_ _ _).hom ≫
        (α_ (U1.obj A) ((ihom (U1.obj A)).obj (U1.obj B))
          ((ihom (U1.obj B)).obj ((ihom T).obj spaces.{u}))).inv ≫
        (ihom.adjunction (U1.obj A)).counit.app (U1.obj B) ▷ _)) =
        lift (fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
          (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
          (T ◁ (U1.obj B ◁ expSwapHom T B)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl
    have hRe :
        (T ◁ ((U1.obj A ◁ ((expSwap T B).hom ⊗ₘ 𝟙 _)) ≫ (U1.obj A ◁ (β_ _ _).hom) ≫
          (α_ (U1.obj A) ((ihom (U1.obj A)).obj (U1.obj B))
            ((ihom (U1.obj B)).obj ((ihom T).obj spaces.{u}))).inv ≫
          ((ihom.adjunction (U1.obj A)).counit.app (U1.obj B) ▷ _) ≫
          (ihom.adjunction (U1.obj B)).counit.app ((ihom T).obj spaces.{u}))) ≫
        (ihom.adjunction T).counit.app spaces.{u} =
        (T ◁ (U1.obj A ◁ ((expSwap T B).hom ⊗ₘ 𝟙 _) ≫ U1.obj A ◁ (β_ _ _).hom ≫
          (α_ (U1.obj A) ((ihom (U1.obj A)).obj (U1.obj B))
            ((ihom (U1.obj B)).obj ((ihom T).obj spaces.{u}))).inv ≫
          (ihom.adjunction (U1.obj A)).counit.app (U1.obj B) ▷ _)) ≫
        (T ◁ (ihom.adjunction (U1.obj B)).counit.app ((ihom T).obj spaces.{u})) ≫
        (ihom.adjunction T).counit.app spaces.{u} := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl
    calc
      _ = (T ◁ ((U1.obj A ◁ ((expSwap T B).hom ⊗ₘ 𝟙 _)) ≫ (U1.obj A ◁ (β_ _ _).hom) ≫
            (α_ (U1.obj A) ((ihom (U1.obj A)).obj (U1.obj B))
              ((ihom (U1.obj B)).obj ((ihom T).obj spaces.{u}))).inv ≫
            ((ihom.adjunction (U1.obj A)).counit.app (U1.obj B) ▷ _) ≫
            (ihom.adjunction (U1.obj B)).counit.app ((ihom T).obj spaces.{u}))) ≫
          (ihom.adjunction T).counit.app spaces.{u} := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl
      _ = _ := hRe
      _ = lift (fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
            (ihom.adjunction (U1.obj A)).counit.app (U1.obj B))
            (snd _ _ ≫ snd _ _ ≫ fst _ _)) ≫
          uncurry (uncurry (expSwapHom T B)) := by
            rw [h1, Category.assoc, ← whiskerLeft_comp_assoc]; rfl
      _ = _ := by
            rw [uncurry_uncurry_expSwapHom, ← Category.assoc]
            refine congrArg (· ≫ uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves B))))) ?_
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl
  rw [hL, uncurry_natural_left, uncurry_natural_left]
  change _ = (T ◁ (U1.obj A ◁ ((𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
      MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)))) ≫
    uncurry (uncurry (expSwapHom T A))
  rw [uncurry_uncurry_expSwapHom]
  have hMove : (T ◁ (U1.obj A ◁ ((𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
      MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)))) ≫
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        (U1.obj A ◁ (T ◁ ((𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
          MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)))) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl
  conv_rhs => rw [← Category.assoc, hMove, Category.assoc]
  have hMid : (U1.obj A ◁ (T ◁ ((𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
      MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)))) ≫
      uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves A)))) =
      lift (fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
          (ihom.adjunction T).counit.app (covPresheaves B))
        (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫
      uncurry (uncurry (covPresheafRestrictionInternal A B)) := by
    change (U1.obj A ◁ (T ◁ ((𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
        MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)))) ≫
      (U1.obj A ◁ (ihom.adjunction T).counit.app (covPresheaves A)) ≫
      (ihom.adjunction (U1.obj A)).counit.app spaces.{u} = _
    rw [← Category.assoc, ← whiskerLeft_comp (U1.obj A), whiskerLeft_comp T, Category.assoc,
      show (T ◁ MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)) ≫
        (ihom.adjunction T).counit.app (covPresheaves A) =
        uncurry (MonoidalClosed.comp T (covPresheaves B) (covPresheaves A)) from rfl,
      uncurry_monoidalClosed_comp]
    have hLift : U1.obj A ◁ (T ◁ (𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
        (α_ T ((ihom T).obj (covPresheaves B))
          ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
        (ihom.adjunction T).counit.app (covPresheaves B) ▷ _) =
        lift (fst _ _) (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
            (ihom.adjunction T).counit.app (covPresheaves B))
          (snd _ _ ≫ snd _ _ ≫ snd _ _)) ≫
        (U1.obj A ◁ (covPresheaves B ◁ covPresheafRestrictionInternal A B)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t, g, f⟩; rfl
    have hRe2 : (U1.obj A ◁ (T ◁ (𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
          (α_ T ((ihom T).obj (covPresheaves B))
            ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
          ((ihom.adjunction T).counit.app (covPresheaves B) ▷ _) ≫
          (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A))) ≫
        (ihom.adjunction (U1.obj A)).counit.app spaces.{u} =
        (U1.obj A ◁ (T ◁ (𝟙 _ ⊗ₘ covPresheafRestrictionInternal A B) ≫
          (α_ T ((ihom T).obj (covPresheaves B))
            ((ihom (covPresheaves B)).obj (covPresheaves A))).inv ≫
          (ihom.adjunction T).counit.app (covPresheaves B) ▷ _)) ≫
        (U1.obj A ◁ (ihom.adjunction (covPresheaves B)).counit.app (covPresheaves A)) ≫
        (ihom.adjunction (U1.obj A)).counit.app spaces.{u} := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t, g, f⟩; rfl
    calc
      _ = _ := hRe2
      _ = _ := by rw [hLift, Category.assoc, ← whiskerLeft_comp_assoc]; rfl
  rw [hMid, uncurry_uncurry_covPresheafRestrictionInternal, ← Category.assoc, ← Category.assoc]
  rw [show uncurry (uncurry (𝟙 ((ihom T).obj (covPresheaves B)))) =
      (U1.obj B ◁ (ihom.adjunction T).counit.app (covPresheaves B)) ≫
        (ihom.adjunction (U1.obj B)).counit.app spaces.{u} from rfl, ← Category.assoc]
  conv_rhs => rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (ihom.adjunction (U1.obj B)).counit.app spaces.{u}) ?_
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a, g, f⟩; rfl

private theorem areHomotopic_of_comp_fullSubcategory_ι {A C : SSet.{v}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) [P.IsClosedUnderIsomorphisms]
    {f g : A ⟶ (fullSubcategory C P : SSet.{v})}
    (h : AreHomotopic (f ≫ (fullSubcategory C P).ι) (g ≫ (fullSubcategory C P).ι)) :
    AreHomotopic f g := by
  let : (coherentIso.{v}).KanComplex := coherentIso_kanComplex
  let : (fullSubcategory C P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  have hRange : Subcomplex.range H ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun ⟨a, j⟩ ↦ ?_
    have hJ : AreHomotopic (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v})
        (SSet.const j) := areHomotopic_coherentIso _ _
    obtain ⟨HJ, hJ0, hJ1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hJ
    let edgeJ : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ HJ
    have hIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) edgeJ ≫ H)))) := by
      have h0' : IsIso (homMk (Edge.mk' coherentIso.hom.edge)) :=
        isIso_homMk_of_kanComplex coherentIso.hom.edge
      have h1' := Functor.map_isIso
        (mapHomotopyCategory (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ HJ ≫
          lift (SSet.const a) (𝟙 _) ≫ H)) (homMk (Edge.mk' coherentIso.hom.edge))
      have hEq : SSet.yonedaEquiv (lift (SSet.const a) edgeJ ≫ H) =
          ((Edge.mk' coherentIso.hom.edge).map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (𝟙 _) ≫ HJ ≫ lift (SSet.const a) (𝟙 _) ≫ H)).edge := by
        have hFac : lift (SSet.const a) edgeJ ≫ H =
            SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
              (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ HJ ≫
                lift (SSet.const a) (𝟙 _) ≫ H) := by
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ H) ?_
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
        rw [hFac, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hEq, isIso_homMk_mk'_iff']; exact h1'
    have hSrc : C.δ 1 (SSet.yonedaEquiv (lift (SSet.const a) edgeJ ≫ H)) =
        (f ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) a := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const a) edgeJ =
          SSet.const a ≫ lift (𝟙 A) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp only [Category.assoc, lift_snd]
          have h1' : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
              SSet.const coherentIso.x₀ := by
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
            exact coherentIso.hom.src_eq
          have hStep : stdSimplex.δ (1 : Fin 2) ≫ edgeJ =
              (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) := by
            dsimp only [edgeJ]
            rw [← Category.assoc,
              show stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
                  (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
                  lift (𝟙 (Δ[0] : SSet.{v})) (SSet.const coherentIso.x₀) from by
                apply CartesianMonoidalCategory.hom_ext
                · apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
                  exact Fin.ext (by omega)
                · rw [Category.assoc, lift_snd, lift_snd]; exact h1', hJ0]
          rw [hStep]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hδ, Category.assoc, h0, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hTgt : C.δ 0 (SSet.yonedaEquiv (lift (SSet.const a) edgeJ ≫ H)) =
        H.app (op ⦋0⦌) (a, j) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hδ : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const a) edgeJ =
          SSet.const (a, j) := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
        · simp only [Category.assoc, lift_snd]
          have h0' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
              SSet.const coherentIso.x₁ := by
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
            exact coherentIso.hom.tgt_eq
          have hStep : stdSimplex.δ (0 : Fin 2) ≫ edgeJ =
              (SSet.const j : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) := by
            dsimp only [edgeJ]
            rw [← Category.assoc,
              show stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
                  (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
                  lift (𝟙 (Δ[0] : SSet.{v})) (SSet.const coherentIso.x₁) from by
                apply CartesianMonoidalCategory.hom_ext
                · apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective
                  exact Fin.ext (by omega)
                · rw [Category.assoc, lift_snd, lift_snd]; exact h0', hJ1]
          rw [hStep]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hδ, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    let e : Edge ((f ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) a) (H.app (op ⦋0⦌) (a, j)) :=
      Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) edgeJ ≫ H)) hSrc hTgt
    have : IsIso (homMk e) := by rw [← isIso_homMk_mk'_iff']; exact hIso
    exact P.prop_of_iso (asIso (homMk e))
      ((mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) a).2)
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Subcomplex.lift H hRange, ?_, ?_⟩
  · exact (cancel_mono (fullSubcategory C P).ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h0)
  · exact (cancel_mono (fullSubcategory C P).ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h1)

set_option maxHeartbeats 600000 in
/-- Vertex characterization: a functor `G : T ⟶ covPresheaves A` is a geometric morphism pushforward
if and only if its exponential-swap transpose `Φ : A↑ ⟶ Fun(T, 𝒮)` factors through `corepTopos hT`
as a right exact functor `A↑ ⟶ corepTopos hT`. -/
theorem mem_geometricMorphisms_covPresheaves_iff {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A) (G : T ⟶ covPresheaves A) :
    IsGeometricMorphism G ↔
      ∃ (Φ : U1.obj A ⟶ (corepTopos hT : SSet.{u + 1})),
        Φ ≫ (corepTopos hT).ι = curry ((β_ T (U1.obj A)).hom ≫ uncurry G) ∧
        IsRightExact Φ := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : T.op.Quasicategory := quasicategory_op
  let : T.op.op.Quasicategory := quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : (U1.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (U1.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let : (U1.obj A.op.op).Quasicategory := (quasicategory_ulift_iff A.op.op).2 quasicategory_op
  let : ((U1.obj A.op).op).Quasicategory := quasicategory_op
  let : ((U1.obj A.op).op.op).Quasicategory := quasicategory_op
  let : (covPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves A.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U2.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
  let j' := locallySmallYonedaEmbedding T (isLocallySmall_of_isInfinityTopos hT)
  let eA : covPresheaves A ≅ printedPresheaves A.op :=
    covPresheavesIso (opOpIso A).symm
  have hAopLim : AdmitsFiniteLimits A.op := (admitsFiniteColimits_iff_admitsFiniteLimits_op A).1 hA
  have hUAopLim : AdmitsFiniteColimits (U1.obj A.op).op := admitsFiniteColimits_op_ulift hAopLim
  constructor
  · rintro ⟨F, hAdj, hLex⟩
    let F' : printedPresheaves A.op ⟶ T := eA.inv ≫ F
    have hAdj' : IsQuasicategoryLeftAdjoint F' (G ≫ eA.hom) := by
      have hAe : IsQuasicategoryLeftAdjoint eA.inv eA.hom :=
        isQuasicategoryLeftAdjoint_of_areHomotopic_id
          (by rw [eA.inv_hom_id]; exact AreHomotopic.refl _)
          (by rw [eA.hom_inv_id]; exact AreHomotopic.refl _)
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hAe hAdj
    have hF'Pres : PresheafUniversalProperty.PreservesSmallColimits F' :=
      fun q hq ↦ hAdj'.isColimitDiagram_comp q hq
    have hF'Lex : IsLeftExact F' := (isLeftExact_of_isIso eA.inv).comp hLex
    have hAdj5265 := (presheafColimitAdjunction_locallySmallYonedaEmbedding
      (isLocallySmall_of_isInfinityTopos hT) F' hF'Pres).1
    let f : U1.obj A.op ⟶ T := printedYonedaEmbedding A.op ≫ F'
    let G' : T ⟶ printedPresheaves A.op := j' ≫ (pre (opFunctor.map f)).app spaces.{u}
    have hGG' : AreHomotopic (G ≫ eA.hom) G' :=
      areHomotopic_op_iff.1 (hAdj'.op.areHomotopic_of_commonRightAdjoint hAdj5265.op)
    have hG_G' : AreHomotopic G (G' ≫ eA.inv) := by
      simpa only [Category.assoc, eA.hom_inv_id, Category.comp_id] using hGG'.comp_right eA.inv
    have hTrans : curry ((β_ T (U1.obj A)).hom ≫ uncurry (G' ≫ eA.inv)) =
        U1.map (opOpIso A).inv ≫ opFunctor.map f ≫
          coYoneda T (isLocallySmall_of_isInfinityTopos hT) := by
      apply uncurry_injective
      have hPre : ∀ {X Y S W : SSet.{u + 1}} (j : X ⟶ Y) (g : S ⟶ (ihom Y).obj W),
          uncurry (g ≫ (pre j).app W) = (j ▷ S) ≫ uncurry g := by
        intro X Y S W j g
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩; rfl
      have heA : uncurry (G' ≫ eA.inv) =
          (U1.map (opOpIso A).inv ▷ T) ≫ (opFunctor.map f ▷ T) ≫ uncurry j' := by
        dsimp only [eA, covPresheavesIso, G']
        rw [hPre, hPre]
        rfl
      rw [uncurry_curry, heA, uncurry_natural_left, uncurry_natural_left]
      dsimp only [coYoneda]
      rw [uncurry_curry, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry j') ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨a⟩⟩; rfl
    have hSwapHom : AreHomotopic (curry ((β_ T (U1.obj A)).hom ≫ uncurry G))
        (U1.map (opOpIso A).inv ≫ opFunctor.map f ≫
          corepEquiv hT ≫ (corepTopos hT).ι) := by
      rw [corepEquiv_ι, ← hTrans]
      obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
        coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hG_G'
      let H' : U1.obj A ⊗ coherentIso.{u + 1} ⟶ (ihom T).obj spaces.{u} :=
        curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry H)
      refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
        coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hH0, uncurry_natural_left,
          ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry H) ?_
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a⟩; rfl
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hH1, uncurry_natural_left,
          ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry H) ?_
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, a⟩; rfl
    have hRange : Subcomplex.range (curry ((β_ T (U1.obj A)).hom ≫ uncurry G)) ≤ corepTopos hT := by
      refine range_le_fullSubcategory_of_vertices _ _ fun a ↦ ?_
      obtain ⟨hIso⟩ := hSwapHom
      let hIsoAt := (mapHomotopyCategory (evalAtVertex a ((ihom T).obj spaces.{u}))).mapIso hIso
      have hEv : ∀ (φ : U1.obj A ⟶ (ihom T).obj spaces.{u}),
          (mapHomotopyCategory (evalAtVertex a ((ihom T).obj spaces.{u}))).obj
            (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm φ)) =
            HomotopyCategory.mk (φ.app (op ⦋0⦌) a) := fun φ ↦ by
        apply congrArg HomotopyCategory.mk
        exact evalAtVertex_functionSpaceVertexEquiv φ a
      have hIso' : HomotopyCategory.mk ((curry ((β_ T (U1.obj A)).hom ≫ uncurry G)).app (op ⦋0⦌) a) ≅
          HomotopyCategory.mk ((U1.map (opOpIso A).inv ≫ opFunctor.map f ≫
            corepEquiv hT ≫ (corepTopos hT).ι).app (op ⦋0⦌) a) :=
        eqToIso (hEv _).symm ≪≫ hIsoAt ≪≫ eqToIso (hEv _)
      exact (essentialImageProperty (coYoneda T (isLocallySmall_of_isInfinityTopos hT))).prop_of_iso
        hIso'.symm ⟨HomotopyCategory.mk ((U1.map (opOpIso A).inv ≫
          opFunctor.map f).app (op ⦋0⦌) a), ⟨eqToIso (by rw [corepEquiv_ι]; rfl)⟩⟩
    let Φ : U1.obj A ⟶ (corepTopos hT : SSet.{u + 1}) := Subcomplex.lift _ hRange
    have hΦι : Φ ≫ (corepTopos hT).ι = curry ((β_ T (U1.obj A)).hom ≫ uncurry G) :=
      Subcomplex.lift_ι _ _
    have hΦHom : AreHomotopic Φ
        (U1.map (opOpIso A).inv ≫ opFunctor.map f ≫ corepEquiv hT) := by
      apply areHomotopic_of_comp_fullSubcategory_ι
      change AreHomotopic (Φ ≫ (corepTopos hT).ι)
        ((U1.map (opOpIso A).inv ≫ opFunctor.map f ≫ corepEquiv hT) ≫ (corepTopos hT).ι)
      rw [hΦι, Category.assoc, Category.assoc]
      exact hSwapHom
    have hfLex : IsLeftExact f := by
      have hYonLex : IsLeftExact (printedYonedaEmbedding A.op) := by
        refine (isLeftExact_iff_preservesFiniteLimitDiagrams hUAopLim _).2 fun K _ q hq ↦
          isLimitDiagram_printedYoneda_of_lifted (A := A.op) q hq
      exact hYonLex.comp hF'Lex
    have hΦRex : IsRightExact Φ := by
      refine (isRightExact_iff_of_areHomotopic hΦHom).2 ?_
      exact (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (U1.map (opOpIso A).inv)).comp
        (((isKappaLeftExact_iff_op f _).1 hfLex).comp
          (isRightExact_of_categoricalEquivalences
            (isCategoricalEquivalence_corepEquiv hT).categoricalEquivalences))
    exact ⟨Φ, hΦι, hΦRex⟩
  · rintro ⟨Φ, hΦι, hΦRex⟩
    obtain ⟨rT, hrT1, hrT2⟩ := (categoricalEquivalences_iff_exists_inverse (corepEquiv hT)).1
      (isCategoricalEquivalence_corepEquiv hT).categoricalEquivalences
    have hrTCat : categoricalEquivalences rT :=
      (categoricalEquivalences_iff_exists_inverse rT).2 ⟨_, hrT2, hrT1⟩
    have hrT2' : AreHomotopic (rT ≫ corepEquiv hT) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrT2
    let fOp : (U1.obj A.op).op ⟶ T.op := U1.map (opOpIso A).hom ≫ Φ ≫ rT
    have hfOpRex : IsRightExact fOp :=
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (U1.map (opOpIso A).hom)).comp
        (hΦRex.comp (isRightExact_of_categoricalEquivalences hrTCat))
    let f : U1.obj A.op ⟶ T :=
      (opOpIso (U1.obj A.op)).inv ≫ opFunctor.map fOp ≫ (opOpIso T).hom
    have hfLex : IsLeftExact f :=
      (isLeftExact_of_isIso (opOpIso (U1.obj A.op)).inv).comp
        (((isRightExact_iff_op fOp).1 hfOpRex).comp (isLeftExact_of_isIso (opOpIso T).hom))
    obtain ⟨F', hF'Pres, hF'Yon⟩ := (isFreeCocompletion_printedYonedaEmbedding A.op).exists_extension
      (D := T) (fun {K} hK d ↦ by
        let : FunctorToTypes.Small.{u} K := hK
        exact IsInfinityTopos.admitsSmallColimits.{u, u + 1} hT d)
      (g := f) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
    have hF'Lex : IsLeftExact F' :=
      hT.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp hAopLim
        (fun {K} hK q hq ↦ hF'Pres hK q hq)
        (isLeftExact_of_areHomotopic_of_finiteLimits hUAopLim hF'Yon.symm hfLex)
    have hAdj' := (presheafColimitAdjunction_locallySmallYonedaEmbedding
      (isLocallySmall_of_isInfinityTopos hT) F'
      (fun {K} _ q hq ↦ hF'Pres (fun _ ↦ inferInstance) q hq)).1
    let G' : T ⟶ printedPresheaves A.op :=
      j' ≫ (pre (opFunctor.map (printedYonedaEmbedding A.op ≫ F'))).app spaces.{u}
    have hTrans' : curry ((β_ T (U1.obj A)).hom ≫ uncurry (G' ≫ eA.inv)) =
        U1.map (opOpIso A).inv ≫
          opFunctor.map (printedYonedaEmbedding A.op ≫ F') ≫
          coYoneda T (isLocallySmall_of_isInfinityTopos hT) := by
      apply uncurry_injective
      have hPre : ∀ {X Y S W : SSet.{u + 1}} (j : X ⟶ Y) (g : S ⟶ (ihom Y).obj W),
          uncurry (g ≫ (pre j).app W) = (j ▷ S) ≫ uncurry g := by
        intro X Y S W j g
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, s⟩; rfl
      have heA : uncurry (G' ≫ eA.inv) =
          (U1.map (opOpIso A).inv ▷ T) ≫
            (opFunctor.map (printedYonedaEmbedding A.op ≫ F') ▷ T) ≫ uncurry j' := by
        dsimp only [eA, covPresheavesIso, G']
        rw [hPre, hPre]
        rfl
      rw [uncurry_curry, heA, uncurry_natural_left, uncurry_natural_left]
      dsimp only [coYoneda]
      rw [uncurry_curry, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry j') ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨a⟩⟩; rfl
    have hOpF : opFunctor.map f = fOp := by
      dsimp only [f]
      rw [Functor.map_comp, Functor.map_comp]
      have hn := opFunctorCompOpFunctorIso.hom.naturality fOp
      change opFunctor.map (opFunctor.map fOp) ≫ (opOpIso T.op).hom =
        (opOpIso (U1.obj A.op).op).hom ≫ fOp at hn
      change opFunctor.map (opOpIso (U1.obj A.op)).inv ≫
        opFunctor.map (opFunctor.map fOp) ≫ (opOpIso T.op).hom = fOp
      rw [hn, ← Category.assoc]
      have h1 : opFunctor.map (opOpIso (U1.obj A.op)).inv ≫
          (opOpIso (U1.obj A.op).op).hom = 𝟙 _ :=
        SSet.opEquivalence.functor_unitIso_comp (U1.obj A.op)
      exact (congrArg (· ≫ fOp) h1).trans (Category.id_comp fOp)
    have hTransHom : AreHomotopic (curry ((β_ T (U1.obj A)).hom ≫ uncurry (G' ≫ eA.inv)))
        (curry ((β_ T (U1.obj A)).hom ≫ uncurry G)) := by
      rw [hTrans', ← hΦι, ← corepEquiv_ι hT]
      have h1 : AreHomotopic (opFunctor.map (printedYonedaEmbedding A.op ≫ F')) fOp := by
        rw [← hOpF]
        exact areHomotopic_op_iff.2 hF'Yon
      have h2 := ((h1.comp_left (U1.map (opOpIso A).inv)).comp_right
        (corepEquiv hT ≫ (corepTopos hT).ι))
      refine h2.trans ?_
      dsimp only [fOp]
      rw [← Category.assoc (U1.map (opOpIso A).inv), ← U1.map_comp, Iso.inv_hom_id, U1.map_id,
        Category.id_comp]
      have h3 : AreHomotopic (Φ ≫ (rT ≫ corepEquiv hT)) Φ := by
        simpa only [Category.comp_id] using hrT2'.comp_left Φ
      simpa only [Category.assoc] using h3.comp_right (corepTopos hT).ι
    have hGG' : AreHomotopic (G' ≫ eA.inv) G := by
      obtain ⟨H, hH0, hH1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
        coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hTransHom
      let H' : T ⊗ coherentIso.{u + 1} ⟶ covPresheaves A :=
        curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry H)
      have h0' : (β_ (U1.obj A) T).hom ≫ (T ◁ lift (𝟙 (U1.obj A)) (SSet.const coherentIso.x₀)) ≫
          uncurry H = uncurry (G' ≫ eA.inv) := by
        have := congrArg (fun k ↦ (β_ (U1.obj A) T).hom ≫ uncurry k) hH0
        simpa only [uncurry_natural_left, uncurry_curry,
          SymmetricCategory.symmetry_assoc] using this
      have h1' : (β_ (U1.obj A) T).hom ≫ (T ◁ lift (𝟙 (U1.obj A)) (SSet.const coherentIso.x₁)) ≫
          uncurry H = uncurry G := by
        have := congrArg (fun k ↦ (β_ (U1.obj A) T).hom ≫ uncurry k) hH1
        simpa only [uncurry_natural_left, uncurry_curry,
          SymmetricCategory.symmetry_assoc] using this
      refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
        coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, ← h0', ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry H) ?_
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, ← h1', ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry H) ?_
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩; rfl
    have hAe : IsQuasicategoryLeftAdjoint eA.hom eA.inv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [eA.hom_inv_id]; exact AreHomotopic.refl _)
        (by rw [eA.inv_hom_id]; exact AreHomotopic.refl _)
    exact ⟨eA.hom ≫ F',
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAe hAdj').of_areHomotopic_right hGG',
      (isLeftExact_of_isIso eA.hom).comp hF'Lex⟩

private theorem isIso_homMk_of_fullyFaithful_map {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) (e : X _⦋1⦌)
    (h : IsIso (homMk (Edge.mk' (i.app (op ⦋1⦌) e)))) :
    IsIso (homMk (Edge.mk' e)) := by
  obtain ⟨ff⟩ := hi.ordinary
  have : (mapHomotopyCategory i).ReflectsIsomorphisms := ff.reflectsIsomorphisms
  have h1 : IsIso ((mapHomotopyCategory i).map (homMk (Edge.mk' e))) := by
    change IsIso (homMk ((Edge.mk' e).map i))
    rw [← isIso_homMk_mk'_iff']
    exact h
  exact isIso_of_reflects_iso (homMk (Edge.mk' e)) (mapHomotopyCategory i)

private theorem ihom_map_functionSpaceVertexEquiv {X Y Z : SSet.{v}} (g : Y ⟶ Z) (f : X ⟶ Y) :
    ((ihom X).map g).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv X Y f) =
      SSet.functionSpaceVertexEquiv X Z (f ≫ g) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_functionSpaceVertex, uncurry_functionSpaceVertex,
    Category.assoc]

private theorem iso_hom_inv_app {X Y : SSet.{v}} (e : X ≅ Y) (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    e.hom.app n (e.inv.app n y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) y

private theorem iso_inv_hom_app {X Y : SSet.{v}} (e : X ≅ Y) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    e.inv.app n (e.hom.app n x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id n) x

private theorem natTrans_naturality_app {X Y : SSet.{v}} (f : X ⟶ Y) {m n : SimplexCategoryᵒᵖ}
    (g : m ⟶ n) (x : X.obj m) : f.app n (X.map g x) = Y.map g (f.app m x) :=
  ConcreteCategory.congr_hom (NatTrans.naturality f g) x

private theorem rTopCovPresheaf_vertex_iff {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) (A : catInfinityRexSimplicial.{u})
    (v : ((ihom (U1.obj A.1.1)).obj ((ihom T).obj spaces.{u})) _⦋0⦌) :
    ((expSwap T A.1.1).inv.app (op ⦋0⦌) v ∈
        (geometricMorphisms T (covPresheaves A.1.1)).obj (op ⦋0⦌)) ↔
      (∃ w : (rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌,
        ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋0⦌) w.1 = v) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : A.1.1.Quasicategory := A.1.2
  let : (covPresheaves A.1.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom T).obj (covPresheaves A.1.1)).Quasicategory := quasicategory_ihom _ _
  let : ((ihom (U1.obj A.1.1)).obj (corepTopos hT : SSet.{u + 1})).Quasicategory :=
    quasicategory_ihom _ _
  let G : T ⟶ covPresheaves A.1.1 :=
    (SSet.functionSpaceVertexEquiv _ _).symm ((expSwap T A.1.1).inv.app (op ⦋0⦌) v)
  have hG : (expSwap T A.1.1).inv.app (op ⦋0⦌) v = SSet.functionSpaceVertexEquiv _ _ G :=
    (Equiv.apply_symm_apply _ _).symm
  have hvEq : v = SSet.functionSpaceVertexEquiv _ _ (curry ((β_ T (U1.obj A.1.1)).hom ≫ uncurry G)) := by
    have h1 := iso_hom_inv_app (expSwap T A.1.1) (op ⦋0⦌) v
    rw [← h1, hG, expSwap_vertex]
  rw [hG, geometricMorphisms, mem_fullSubcategory_obj_zero]
  have hLeft : IsGeometricMorphism (ClosedComplementSubtopos.functorOfVertex
      (HomotopyCategory.objEquiv (HomotopyCategory.mk
        (SSet.functionSpaceVertexEquiv T (covPresheaves A.1.1) G)))) ↔
      IsGeometricMorphism G := by
    change IsGeometricMorphism ((SSet.functionSpaceVertexEquiv _ _).symm
      (SSet.functionSpaceVertexEquiv _ _ G)) ↔ IsGeometricMorphism G
    rw [Equiv.symm_apply_apply]
  rw [hLeft, mem_geometricMorphisms_covPresheaves_iff hT A.2 G]
  constructor
  · rintro ⟨Φ, hΦι, hΦRex⟩
    refine ⟨⟨SSet.functionSpaceVertexEquiv _ _ Φ, ?_⟩, ?_⟩
    · rw [mem_rexFunctors_zero, Equiv.symm_apply_apply]; exact hΦRex
    · rw [hvEq, ← hΦι]
      exact ihom_map_functionSpaceVertexEquiv (corepTopos hT).ι Φ
  · rintro ⟨w, hw⟩
    let Φ := (SSet.functionSpaceVertexEquiv _ _).symm w.1
    refine ⟨Φ, ?_, (mem_rexFunctors_zero w.1).1 w.2⟩
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [← hvEq, ← hw]
    have hw' : w.1 = SSet.functionSpaceVertexEquiv _ _ Φ := (Equiv.apply_symm_apply _ _).symm
    rw [hw']
    exact (ihom_map_functionSpaceVertexEquiv (corepTopos hT).ι Φ).symm

private theorem evalAtVertex_map_const {X Y : SSet.{v}} {n : SimplexCategoryᵒᵖ}
    (x : ((ihom X).obj Y).obj n) (a : X _⦋0⦌) (k : Δ[n.unop.len] _⦋0⦌) :
    (evalAtVertex a Y).app (op ⦋0⦌)
        (((ihom X).obj Y).map (SimplexCategory.const ⦋0⦌ n.unop (stdSimplex.obj₀Equiv k)).op x) =
      (uncurry (SSet.yonedaEquiv.symm x)).app (op ⦋0⦌) (a, k) := by
  let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop (stdSimplex.obj₀Equiv k)
  have h1 : SSet.yonedaEquiv.symm (((ihom X).obj Y).map i.op x) =
      stdSimplex.map i ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hn := natTrans_naturality_app (SSet.yonedaEquiv.symm x) i.op (SSet.yonedaEquiv (𝟙 _))
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv x ▸ hn).symm
  have h2 : stdSimplex.map i ≫ lift (SSet.const a) (𝟙 Δ[n.unop.len]) = SSet.const (a, k) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
    · rw [Category.assoc, lift_snd, Category.comp_id]
      apply SSet.yonedaEquiv.injective
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      exact Equiv.apply_symm_apply _ _
  have h3 := congrArg (SSet.yonedaEquiv ·)
    (show SSet.yonedaEquiv.symm (((ihom X).obj Y).map i.op x) ≫ evalAtVertex a Y =
        SSet.const (a, k) ≫ uncurry (SSet.yonedaEquiv.symm x) by
      rw [h1, Category.assoc, comp_evalAtVertex, ← Category.assoc, h2])
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const] at h3
  exact h3

set_option maxHeartbeats 400000 in
private theorem exists_rTopCovPresheafHomIso {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) (A : catInfinityRexSimplicial.{u}) :
    letI : A.1.1.Quasicategory := A.1.2
    ∃ e : (RTopStrict.of hT ⟶[SSet.{u + 2}]
        RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)) ≅
      U2.obj (rexFunctorCore (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})),
      e.hom ≫ U2.map (equivalenceCoreMap ((rexFunctors _ _).ι ≫
          (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) =
        (rTopHomIso (RTopStrict.of hT)
          (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).hom ≫
        U2.map (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
          (expSwap T A.1.1).hom)) := by
  let : T.Quasicategory := hT.quasicategory_ambient
  let : A.1.1.Quasicategory := A.1.2
  let : (covPresheaves A.1.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U2.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (corepTopos hT : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let LHS_map := (rTopHomIso (RTopStrict.of hT)
    (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).hom ≫
    U2.map (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
      (expSwap T A.1.1).hom))
  let RHS_map := U2.map (equivalenceCoreMap ((rexFunctors (U1.obj A.1.1)
    (corepTopos hT : SSet.{u + 1})).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι))
  have hMonoL : Mono LHS_map := by
    have : Mono (rTopHomIso (RTopStrict.of hT)
      (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).hom := IsIso.mono_of_iso _
    have : Mono (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
        (expSwap T A.1.1).hom)) := by
      have h := equivalenceCoreMap_ι ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
        (expSwap T A.1.1).hom)
      have : Mono (expSwap T A.1.1).hom := IsIso.mono_of_iso _
      have : Mono ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫ (expSwap T A.1.1).hom) :=
        mono_comp _ _
      have hm : Mono ((equivalenceCore (geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1})).ι ≫
          ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫ (expSwap T A.1.1).hom)) :=
        mono_comp _ _
      rw [← h] at hm; exact mono_of_mono _ (equivalenceCore _).ι
    have : Mono (U2.map (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
        (expSwap T A.1.1).hom))) := U2.map_mono _
    exact mono_comp _ _
  have hMonoR : Mono RHS_map := by
    have : Mono (equivalenceCoreMap ((rexFunctors (U1.obj A.1.1)
        (corepTopos hT : SSet.{u + 1})).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) := by
      have h := equivalenceCoreMap_ι ((rexFunctors (U1.obj A.1.1)
        (corepTopos hT : SSet.{u + 1})).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)
      have : Mono ((rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})).ι ≫
          (ihom (U1.obj A.1.1)).map (corepTopos hT).ι) := mono_comp _ _
      have hm : Mono ((equivalenceCore (rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1}) :
          SSet.{u + 1})).ι ≫
          ((rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) :=
        mono_comp _ _
      rw [← h] at hm; exact mono_of_mono _ (equivalenceCore _).ι
    exact U2.map_mono _
  have hRange : Subcomplex.range LHS_map = Subcomplex.range RHS_map := by
    let Ambient := (ihom (U1.obj A.1.1)).obj ((ihom T).obj spaces.{u})
    let : Ambient.Quasicategory := quasicategory_ihom _ _
    let : ((ihom T).obj (covPresheaves A.1.1)).Quasicategory := quasicategory_ihom _ _
    let : (geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : ((ihom (U1.obj A.1.1)).obj (corepTopos hT : SSet.{u + 1})).Quasicategory :=
      quasicategory_ihom _ _
    let : (rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hVtx := rTopCovPresheaf_vertex_iff hT A
    ext n x
    constructor
    · rintro ⟨y, rfl⟩
      let y' := ((rTopHomIso (RTopStrict.of hT)
        (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).hom.app n y).down
      have hSub : ∀ i : ⦋0⦌ ⟶ n.unop, ∃ w : (rexFunctors (U1.obj A.1.1)
          (corepTopos hT : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌,
          ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋0⦌) w.1 =
            Ambient.map i.op ((expSwap T A.1.1).hom.app n y'.val.val) := by
        intro i
        refine (hVtx _).1 ?_
        have hNat := natTrans_naturality_app (expSwap T A.1.1).inv i.op
          ((expSwap T A.1.1).hom.app n y'.val.val)
        have hInv := iso_inv_hom_app (expSwap T A.1.1) n y'.val.val
        rw [hNat, hInv]
        exact (geometricMorphisms T (covPresheaves A.1.1)).map i.op y'.val.property
      have hLiftCorep : ∃ z : ((ihom (U1.obj A.1.1)).obj (corepTopos hT : SSet.{u + 1})).obj n,
          ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app n z =
            (expSwap T A.1.1).hom.app n y'.val.val := by
        let σ : U1.obj A.1.1 ⊗ Δ[n.unop.len] ⟶ (ihom T).obj spaces.{u} :=
          uncurry (SSet.yonedaEquiv.symm ((expSwap T A.1.1).hom.app n y'.val.val))
        have hσRange : Subcomplex.range σ ≤ corepTopos hT := by
          refine range_le_fullSubcategory_of_vertices _ _ fun ⟨a, k⟩ ↦ ?_
          obtain ⟨w, hw⟩ := hSub (SimplexCategory.const ⦋0⦌ n.unop (stdSimplex.obj₀Equiv k))
          let Φ := (SSet.functionSpaceVertexEquiv _ _).symm w.1
          have hEv : σ.app (op ⦋0⦌) (a, k) = ((corepTopos hT).ι).app (op ⦋0⦌) (Φ.app (op ⦋0⦌) a) := by
            have hW := congrArg (fun u ↦ (evalAtVertex a ((ihom T).obj spaces.{u})).app (op ⦋0⦌) u) hw
            have hL : (evalAtVertex a ((ihom T).obj spaces.{u})).app (op ⦋0⦌)
                (Ambient.map (SimplexCategory.const ⦋0⦌ n.unop (stdSimplex.obj₀Equiv k)).op
                  ((expSwap T A.1.1).hom.app n y'.val.val)) = σ.app (op ⦋0⦌) (a, k) :=
              evalAtVertex_map_const ((expSwap T A.1.1).hom.app n y'.val.val) a k
            have hR : (evalAtVertex a ((ihom T).obj spaces.{u})).app (op ⦋0⦌)
                (((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋0⦌) w.1) =
                ((corepTopos hT).ι).app (op ⦋0⦌) (Φ.app (op ⦋0⦌) a) := by
              have h1 : w.1 = SSet.functionSpaceVertexEquiv _ _ Φ := (Equiv.apply_symm_apply _ _).symm
              rw [h1]
              have h2 : (((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋0⦌)
                  (SSet.functionSpaceVertexEquiv _ _ Φ)) =
                  SSet.functionSpaceVertexEquiv _ _ (Φ ≫ (corepTopos hT).ι) :=
                ihom_map_functionSpaceVertexEquiv (corepTopos hT).ι Φ
              rw [h2, evalAtVertex_functionSpaceVertexEquiv]; rfl
            exact hL.symm.trans (hW.symm.trans hR)
          rw [hEv]
          exact (mem_fullSubcategory_obj_zero _ _).1 (Φ.app (op ⦋0⦌) a).2
        refine ⟨SSet.yonedaEquiv (curry (Subcomplex.lift σ hσRange)), ?_⟩
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
      obtain ⟨z, hz⟩ := hLiftCorep
      have hzRex : z ∈ (rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})).obj n := by
        intro i
        obtain ⟨w, hw⟩ := hSub i
        have hinj : Function.Injective (((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋0⦌)) :=
          (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance (op ⦋0⦌))
        have hEq : ((ihom (U1.obj A.1.1)).obj (corepTopos hT : SSet.{u + 1})).map i.op z = w.1 := by
          apply hinj
          rw [hw, ← hz]
          exact ConcreteCategory.congr_hom (NatTrans.naturality ((ihom _).map (corepTopos hT).ι) i.op) z
        rw [hEq]
        exact (mem_rexFunctors_zero w.1).1 w.2
      have hzCore : (⟨z, hzRex⟩ : (rexFunctors _ _ : SSet.{u + 1}).obj n) ∈
          (equivalenceCore (rexFunctors _ _ : SSet.{u + 1})).obj n := by
        intro e
        have hEmbFF : SimplicialMap.IsFullyFaithful
            ((rexFunctors (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})).ι ≫
              (ihom (U1.obj A.1.1)).map (corepTopos hT).ι) :=
          fullyFaithful_comp _ _ (isFullyFaithful_fullSubcategory_ι _)
            (isFullyFaithful_ihom_map (isFullyFaithful_fullSubcategory_ι _))
        have hIsoAmb : IsIso (homMk (Edge.mk' (Ambient.map e.op ((expSwap T A.1.1).hom.app n y'.val.val)))) := by
          have hIsoY : IsIso (homMk (Edge.mk' ((geometricMorphisms T (covPresheaves A.1.1) :
              SSet.{u + 1}).map e.op y'.val))) :=
            (isIso_homMk_iff_nonempty_invStruct _).2 (y'.property e)
          have hMap : Ambient.map e.op ((expSwap T A.1.1).hom.app n y'.val.val) =
              ((Edge.mk' ((geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1}).map e.op y'.val)).map
                ((geometricMorphisms _ _).ι ≫ (expSwap T A.1.1).hom)).edge :=
            (natTrans_naturality_app ((geometricMorphisms _ _).ι ≫ (expSwap T A.1.1).hom) e.op y'.val).symm
          rw [hMap, isIso_homMk_mk'_iff']
          exact Functor.map_isIso
            (mapHomotopyCategory ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫ (expSwap T A.1.1).hom))
            (homMk (Edge.mk' ((geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1}).map e.op y'.val)))
        refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
        apply isIso_homMk_of_fullyFaithful_map hEmbFF
        have h1 : (((rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app (op ⦋1⦌)
            ((rexFunctors _ _ : SSet.{u + 1}).map e.op ⟨z, hzRex⟩)) =
            Ambient.map e.op ((expSwap T A.1.1).hom.app n y'.val.val) := by
          rw [← hz]
          exact (natTrans_naturality_app ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι) e.op z).symm
        rw [h1]; exact hIsoAmb
      refine ⟨ULift.up ⟨⟨z, hzRex⟩, hzCore⟩, ?_⟩
      apply ULift.ext; apply Subtype.ext; exact hz
    · rintro ⟨w, rfl⟩
      let v0 := ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι).app n w.down.val.val
      let u0 := (expSwap T A.1.1).inv.app n v0
      have hu0GM : u0 ∈ (geometricMorphisms T (covPresheaves A.1.1)).obj n := by
        intro i
        have hNat := (natTrans_naturality_app (expSwap T A.1.1).inv i.op v0).symm
        rw [hNat]
        refine (mem_fullSubcategory_obj_zero _ _).1
          ((hVtx _).2 ⟨(rexFunctors _ _ : SSet.{u + 1}).map i.op w.down.val, ?_⟩)
        exact natTrans_naturality_app ((ihom (U1.obj A.1.1)).map (corepTopos hT).ι) i.op w.down.val.val
      have hu0Core : (⟨u0, hu0GM⟩ : (geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1}).obj n) ∈
          (equivalenceCore (geometricMorphisms T (covPresheaves A.1.1) : SSet.{u + 1})).obj n := by
        intro e
        have hIsoW : IsIso (homMk (Edge.mk' ((rexFunctors _ _ : SSet.{u + 1}).map e.op w.down.val))) :=
          (isIso_homMk_iff_nonempty_invStruct _).2 (w.down.property e)
        have hMap : ((ihom T).obj (covPresheaves A.1.1)).map e.op u0 =
            ((Edge.mk' ((rexFunctors _ _ : SSet.{u + 1}).map e.op w.down.val)).map
              ((rexFunctors _ _).ι ≫ (ihom (U1.obj A.1.1)).map (corepTopos hT).ι ≫
                (expSwap T A.1.1).inv)).edge :=
          (natTrans_naturality_app ((rexFunctors _ _).ι ≫
            (ihom (U1.obj A.1.1)).map (corepTopos hT).ι ≫ (expSwap T A.1.1).inv) e.op w.down.val).symm
        refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
        apply isIso_homMk_of_fullyFaithful_map
          (isFullyFaithful_fullSubcategory_ι (C := (ihom T).obj (covPresheaves A.1.1)) _)
        change IsIso (homMk (Edge.mk' (((ihom T).obj (covPresheaves A.1.1)).map e.op u0)))
        rw [hMap, isIso_homMk_mk'_iff']
        exact Functor.map_isIso
          (mapHomotopyCategory ((rexFunctors _ _).ι ≫
            (ihom (U1.obj A.1.1)).map (corepTopos hT).ι ≫ (expSwap T A.1.1).inv))
          (homMk (Edge.mk' ((rexFunctors _ _ : SSet.{u + 1}).map e.op w.down.val)))
      refine ⟨(rTopHomIso (RTopStrict.of hT)
        (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).inv.app n
        (ULift.up ⟨⟨u0, hu0GM⟩, hu0Core⟩), ?_⟩
      have hApp : LHS_map.app n ((rTopHomIso (RTopStrict.of hT)
          (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).inv.app n
          (ULift.up ⟨⟨u0, hu0GM⟩, hu0Core⟩)) =
          (U2.map (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
            (expSwap T A.1.1).hom))).app n (ULift.up ⟨⟨u0, hu0GM⟩, hu0Core⟩) := by
        dsimp only [LHS_map]
        exact congrArg ((U2.map (equivalenceCoreMap _)).app n)
          (iso_hom_inv_app (rTopHomIso _ _) n _)
      rw [hApp]
      apply ULift.ext; apply Subtype.ext
      exact iso_hom_inv_app (expSwap T A.1.1) n v0
  let e := asIso (Subcomplex.toRange LHS_map) ≪≫ Subcomplex.eqToIso hRange ≪≫
    (asIso (Subcomplex.toRange RHS_map)).symm
  refine ⟨e, ?_⟩
  change Subcomplex.toRange LHS_map ≫ (Subcomplex.eqToIso hRange).hom ≫
    (asIso (Subcomplex.toRange RHS_map)).inv ≫ RHS_map = LHS_map
  have h1 : (asIso (Subcomplex.toRange RHS_map)).inv ≫ RHS_map = (Subcomplex.range RHS_map).ι := by
    rw [Iso.inv_comp_eq]; exact (Subcomplex.toRange_ι _).symm
  rw [h1, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

/-- Strict isomorphism of Kan complexes
`Hom_{rTop}(T, covPresheaves A) ≅ U2(Core(Fun^{rex}(A↑, corepTopos hT)))`. -/
@[no_expose] def rTopCovPresheafHomIso {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T)
    (A : catInfinityRexSimplicial.{u}) :
    letI : A.1.1.Quasicategory := A.1.2
    (RTopStrict.of hT ⟶[SSet.{u + 2}]
        RTopStrict.of (isInfinityTopos_covPresheaves A.1.1)) ≅
      U2.obj (rexFunctorCore (U1.obj A.1.1) (corepTopos hT : SSet.{u + 1})) :=
  (exists_rTopCovPresheafHomIso hT A).choose

theorem rTopCovPresheafHomIso_hom_comp {T : SSet.{u + 1}} (hT : IsInfinityTopos.{u, u + 1} T)
    (A : catInfinityRexSimplicial.{u}) :
    letI : A.1.1.Quasicategory := A.1.2
    (rTopCovPresheafHomIso hT A).hom ≫ U2.map (equivalenceCoreMap ((rexFunctors _ _).ι ≫
        (ihom (U1.obj A.1.1)).map (corepTopos hT).ι)) =
      (rTopHomIso (RTopStrict.of hT)
        (RTopStrict.of (isInfinityTopos_covPresheaves A.1.1))).hom ≫
      U2.map (equivalenceCoreMap ((geometricMorphisms T (covPresheaves A.1.1)).ι ≫
        (expSwap T A.1.1).hom)) :=
  (exists_rTopCovPresheafHomIso hT A).choose_spec

end

end HigherToposTheory.RTopPullbacks
