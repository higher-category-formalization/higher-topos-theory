module

public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.GiraudFiniteLimitPresentation
public import HigherToposTheory.Chapter6.LocalizationIntersectionTopos
public import HigherToposTheory.Chapter7.CoefficientSheafIntersection
public import HigherToposTheory.Chapter7.PresheafToposProducts
public import HigherToposTheory.Chapter7.SheafTopos
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.CofinalNerve
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.ConeLimitObjects
import HigherToposTheory.Chapter7.FrameSheafTopos
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.Topology.Sets.Opens

/-!
# Sheaves on a topological space with values in an ∞-topos (HTT Theorem 7.3.3.9)

Formalization of **HTT Theorem 7.3.3.9** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF pp. 785–786](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=785), printed pp. 767–768):

Let `X` be a small topological space (`X : Type (u + 1)` with `[TopologicalSpace X]` and
`[Small.{u} X]`), let `𝒳` be an ∞-topos (`IsInfinityTopos.{u, u + 1} 𝒳`), and let
`π_* : 𝒳 ⟶ spaces.{u}` be a geometric morphism (essentially unique by HTT Proposition 6.3.4.1).
Then:
1. `Shv(X; 𝒳) = sheavesOfSpace X 𝒳` is an ∞-topos (`isInfinityTopos_sheavesOfSpace_with_topos`),
   with a left exact sheafification left adjoint to the inclusion `Shv(X; 𝒳) ↪ P(X; 𝒳)`
   (`exists_leftExact_leftAdjoint_sheavesOfSpace_ι`, `isGeometricPushforward_sheavesOfSpace_ι`).
2. Global sections `Γ = sheafEvaluation 𝒳 (⊤ : Opens X) : Shv(X; 𝒳) ⟶ 𝒳` and postcomposition
   `π_* : Shv(X; 𝒳) ⟶ Shv(X)` (`sheavesPostcomp X πR hπR`) are geometric morphisms
   (`sheafGlobalSectionsGeometricMorphism`, `sheavesPostcompGeometricMorphism`).
3. For every ∞-topos `𝒴`, composition with `Γ` and `π_*` induces a categorical equivalence
   `Fun_*(𝒴, Shv(X; 𝒳)) ⟶ Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Shv(X))`
   (`categoricalEquivalences_sheafToposProductComparison`,
   `categoricalEquivalences_funGeometricMorphismsSheafProductComparison`), and a simplicial homotopy
   equivalence on mapping spaces / largest Kan complexes
   (`hasSimplicialHomotopyInverse_equivalenceCoreMap_sheafToposProductComparison`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open HigherToposTheory.ClosedComplementSubtopos (geometricMorphisms)
open HigherToposTheory.PresheafProductTopoi
  (geometricPushforwardPostcomposition geometricPushforwardPostcomposition_ι
    geometricPushforwardPostcomposition_vertex geometricPushforwardVertex)
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.CoefficientSheafIntersection
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.SheafToposProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Small categorical, sheaf, and accessibility helpers -/

section Helpers

private theorem mapHomotopyCategory_comp_obj {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C)
    (x : A.HomotopyCategory) :
    (mapHomotopyCategory (f ≫ g)).obj x =
      (mapHomotopyCategory g).obj ((mapHomotopyCategory f).obj x) := by
  induction x using HomotopyCategory.rec with
  | mk v => rfl

private theorem mapHomotopyCategory_id_obj {A : SSet.{v}} (x : A.HomotopyCategory) :
    (mapHomotopyCategory (𝟙 A)).obj x = x := by
  induction x using HomotopyCategory.rec with
  | mk v => rfl

private theorem iso_homotopyCategory_of_areHomotopic {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (x : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨iso⟩ := h
  refine ⟨eqToIso ?_ ≪≫ (mapHomotopyCategory (evalAtVertex x B)).mapIso iso ≪≫ eqToIso ?_⟩
  · rw [mapHomotopyCategory_obj_mk,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
  · rw [mapHomotopyCategory_obj_mk,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]

private theorem exists_homotopyInverse_of_catEquiv {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    ∃ g : B ⟶ A, AreHomotopic (f ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2⟩

private theorem categoricalEquivalences_of_homotopyInverse' {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}
    (h1 : AreHomotopic (f ≫ g) (𝟙 A)) (h2 : AreHomotopic (g ≫ f) (𝟙 B)) :
    SSet.categoricalEquivalences f :=
  (categoricalEquivalences_iff_exists_inverse f).2
    ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩

private theorem areHomotopic_ihom_map {I C D : SSet.{v}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) :
    AreHomotopic ((ihom I).map f) ((ihom I).map g) := by
  let J := SSet.coherentIso.{v}
  let : J.KanComplex := coherentIso_kanComplex
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let K : ((ihom I).obj C) ⊗ J ⟶ (ihom I).obj D :=
    curry ((α_ I ((ihom I).obj C) J).inv ≫ (MonoidalClosed.uncurry (𝟙 ((ihom I).obj C)) ▷ J) ≫ H)
  have hK (x : J _⦋0⦌) :
      CartesianMonoidalCategory.lift (𝟙 ((ihom I).obj C)) (SSet.const x) ≫ K =
        (ihom I).map (CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hMap : uncurry ((ihom I).map (CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H)) =
        uncurry (𝟙 ((ihom I).obj C)) ≫ CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H := by
      simpa only [Category.id_comp] using
        uncurry_natural_right (𝟙 ((ihom I).obj C)) (CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H)
    have hEq : (I ◁ lift (𝟙 ((ihom I).obj C)) (SSet.const x)) ≫ (α_ I ((ihom I).obj C) J).inv ≫
        (uncurry (𝟙 ((ihom I).obj C)) ▷ J) =
        uncurry (𝟙 ((ihom I).obj C)) ≫ lift (𝟙 C) (SSet.const x) := by
      apply CartesianMonoidalCategory.hom_ext
      · have hFst : (I ◁ lift (𝟙 ((ihom I).obj C)) (SSet.const x)) ≫ (α_ I ((ihom I).obj C) J).inv ≫
            fst (I ⊗ (ihom I).obj C) J = 𝟙 (I ⊗ (ihom I).obj C) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc (α_ I _ J).inv,
          ← Category.assoc (I ◁ _), hFst, Category.id_comp, Category.assoc, lift_fst, Category.comp_id]
      · simp [SSet.comp_const]
    rw [hMap, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (I ◁ lift (𝟙 ((ihom I).obj C)) (SSet.const x)), hEq, Category.assoc]
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨K, (hK _).trans (by rw [h₀]), (hK _).trans (by rw [h₁])⟩

private theorem hasSimplicialHomotopyInverse_of_comp_right' {A B C : SSet.{v}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hg hfg ⊢
  rw [Functor.map_comp] at hfg
  exact IsIso.of_isIso_comp_right (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map f)
    (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map g)

private theorem isFullyFaithful_and_essSurj_of_categoricalEquivalences
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f ∧ (mapHomotopyCategory f).EssSurj := by
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse] at hf
  exact ⟨(SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).2
    hf.2, hf.1⟩

private theorem isFullyFaithful_of_comp_right {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap] at hg hfg ⊢
  intro x y
  have h1 := hfg x y
  have h2 := hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h1
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_comp_right' h2 h1

private theorem isFullyFaithful_tensorHom {A₁ B₁ A₂ B₂ : SSet.{v}}
    [A₁.Quasicategory] [B₁.Quasicategory] [A₂.Quasicategory] [B₂.Quasicategory]
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hf₁ : SimplicialMap.IsFullyFaithful f₁) (hf₂ : SimplicialMap.IsFullyFaithful f₂) :
    SimplicialMap.IsFullyFaithful (f₁ ⊗ₘ f₂) := by
  let : (A₁ ⊗ A₂).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  let : (B₁ ⊗ B₂).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  rw [← isCategoricalEquivalence_toFullVertexImage_iff] at hf₁ hf₂ ⊢
  let j : (fullVertexImage f₁ : SSet.{v}) ⊗ (fullVertexImage f₂ : SSet.{v}) ⟶
      (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{v}) :=
    Subcomplex.lift ((fullVertexImage f₁).ι ⊗ₘ (fullVertexImage f₂).ι)
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
        obtain ⟨x₁, hx₁⟩ := (mem_fullSubcategory_obj_zero _ z.1.val).1 z.1.property
        obtain ⟨x₂, hx₂⟩ := (mem_fullSubcategory_obj_zero _ z.2.val).1 z.2.property
        exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩)
  have hEq : toFullVertexImage (f₁ ⊗ₘ f₂) =
      (toFullVertexImage f₁ ⊗ₘ toFullVertexImage f₂) ≫ j := by
    apply (cancel_mono (fullVertexImage (f₁ ⊗ₘ f₂)).ι).1
    rw [toFullVertexImage_ι, Category.assoc, Subcomplex.lift_ι, tensorHom_comp_tensorHom,
      toFullVertexImage_ι, toFullVertexImage_ι]
  let jInv : (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{v}) ⟶
      (fullVertexImage f₁ : SSet.{v}) ⊗ (fullVertexImage f₂ : SSet.{v}) :=
    { app := fun _ ↦ ↾fun x ↦
        (⟨x.val.1, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₁, congrArg Prod.fst ha⟩⟩,
         ⟨x.val.2, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₂, congrArg Prod.snd ha⟩⟩)
      naturality := fun _ _ _ ↦ rfl }
  have hIso : IsIso j :=
    ⟨⟨jInv,
      by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl),
      by ext n x; rfl⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hf₁ hf₂ ⊢
  rw [hEq]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hf₁.tensorHom hf₂)
    (SSet.categoricalEquivalences.of_isIso j)

private theorem isFullyFaithful_geometricPushforwardPostcomposition
    {Y A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {g : A ⟶ B} (hg : IsGeometricPushforward g) (hff : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (geometricPushforwardPostcomposition g hg Y) := by
  let : (geometricMorphisms Y A : SSet.{v}).Quasicategory := geometricMorphisms_quasicategory Y A
  let : (geometricMorphisms Y B : SSet.{v}).Quasicategory := geometricMorphisms_quasicategory Y B
  let : (functorSimplicialSet Y A).Quasicategory := functorSimplicialSet_quasicategory Y A
  let : (functorSimplicialSet Y B).Quasicategory := functorSimplicialSet_quasicategory Y B
  have h1 : SimplicialMap.IsFullyFaithful ((geometricMorphisms Y A).ι ≫ (ihom Y).map g) :=
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hff)
  rw [← geometricPushforwardPostcomposition_ι g hg Y] at h1
  exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) h1

private theorem isLeftExact_of_isIso {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) [IsIso f] : IsLeftExact f :=
  isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso f)

private theorem isLeftExact_of_isQuasicategoryLeftAdjoint {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (hB : AdmitsFiniteColimits B.op)
    {L : A ⟶ B} {R : B ⟶ A} (hAdj : IsQuasicategoryLeftAdjoint L R) : IsLeftExact R :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams hB R).2 fun _ _ q hq ↦
    hAdj.isLimitDiagram_comp q hq

private theorem isQuasicategoryLeftAdjoint_of_iso {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (e : A ≅ B) :
    IsQuasicategoryLeftAdjoint e.hom e.inv :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [e.hom_inv_id]; exact AreHomotopic.refl _)
    (by rw [e.inv_hom_id]; exact AreHomotopic.refl _)

private theorem isGeometricPushforward_of_iso {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (e : A ≅ B) :
    IsGeometricPushforward e.hom :=
  ⟨e.inv, isQuasicategoryLeftAdjoint_of_iso e.symm, isLeftExact_of_isIso e.inv⟩

private theorem geometricPushforwardPostcomposition_comp {Y A B C : SSet.{v}}
    {f : A ⟶ B} (hf : IsGeometricPushforward f)
    {g : B ⟶ C} (hg : IsGeometricPushforward g)
    (hfg : IsGeometricPushforward (f ≫ g)) :
    geometricPushforwardPostcomposition f hf Y ≫ geometricPushforwardPostcomposition g hg Y =
      geometricPushforwardPostcomposition (f ≫ g) hfg Y := by
  apply (cancel_mono (geometricMorphisms Y C).ι).1
  rw [Category.assoc, geometricPushforwardPostcomposition_ι,
    ← Category.assoc (geometricPushforwardPostcomposition f hf Y),
    geometricPushforwardPostcomposition_ι, geometricPushforwardPostcomposition_ι,
    Category.assoc, Functor.map_comp]

private theorem geometricPushforwardPostcomposition_id {Y A : SSet.{v}} [A.Quasicategory]
    (hid : IsGeometricPushforward (𝟙 A)) :
    geometricPushforwardPostcomposition (𝟙 A) hid Y =
      𝟙 (geometricMorphisms Y A : SSet.{v}) := by
  apply (cancel_mono (geometricMorphisms Y A).ι).1
  rw [geometricPushforwardPostcomposition_ι, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.comp_id]

private def geometricPushforwardPostcompositionIso {Y A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] (e : A ≅ B) :
    (geometricMorphisms Y A : SSet.{v}) ≅ (geometricMorphisms Y B : SSet.{v}) where
  hom := geometricPushforwardPostcomposition e.hom (isGeometricPushforward_of_iso e) Y
  inv := geometricPushforwardPostcomposition e.inv (isGeometricPushforward_of_iso e.symm) Y
  hom_inv_id := by
    have hid : IsGeometricPushforward (𝟙 A) := isGeometricPushforward_of_iso (Iso.refl A)
    rw [geometricPushforwardPostcomposition_comp _ _ (by rw [e.hom_inv_id]; exact hid)]
    have hEq : geometricPushforwardPostcomposition (e.hom ≫ e.inv)
        (by rw [e.hom_inv_id]; exact hid) Y =
        geometricPushforwardPostcomposition (𝟙 A) hid Y := by
      apply (cancel_mono (geometricMorphisms Y A).ι).1
      rw [geometricPushforwardPostcomposition_ι, geometricPushforwardPostcomposition_ι,
        e.hom_inv_id]
    exact hEq.trans (geometricPushforwardPostcomposition_id hid)
  inv_hom_id := by
    have hid : IsGeometricPushforward (𝟙 B) := isGeometricPushforward_of_iso (Iso.refl B)
    rw [geometricPushforwardPostcomposition_comp _ _ (by rw [e.inv_hom_id]; exact hid)]
    have hEq : geometricPushforwardPostcomposition (e.inv ≫ e.hom)
        (by rw [e.inv_hom_id]; exact hid) Y =
        geometricPushforwardPostcomposition (𝟙 B) hid Y := by
      apply (cancel_mono (geometricMorphisms Y B).ι).1
      rw [geometricPushforwardPostcomposition_ι, geometricPushforwardPostcomposition_ι,
        e.inv_hom_id]
    exact hEq.trans (geometricPushforwardPostcomposition_id hid)

private theorem areHomotopic_geometricPushforwardPostcomposition
    {Y A B : SSet.{v}} [B.Quasicategory]
    {g₁ g₂ : A ⟶ B} (hg₁ : IsGeometricPushforward g₁) (hg₂ : IsGeometricPushforward g₂)
    (h : AreHomotopic g₁ g₂) :
    AreHomotopic (geometricPushforwardPostcomposition g₁ hg₁ Y)
      (geometricPushforwardPostcomposition g₂ hg₂ Y) := by
  let : (functorSimplicialSet Y B).Quasicategory := functorSimplicialSet_quasicategory Y B
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
    (A := geometricMorphisms Y B) ⟨_, rfl⟩ ?_
  rw [geometricPushforwardPostcomposition_ι, geometricPushforwardPostcomposition_ι]
  exact (areHomotopic_ihom_map (I := Y) h).comp_left (geometricMorphisms Y A).ι

private theorem isKappaContinuousOfSize_conj_iso {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {F : D ⟶ D} {κ : Cardinal.{u}} (h : IsKappaContinuousOfSize F κ)
    (e : C ≅ D) :
    IsKappaContinuousOfSize (e.hom ≫ F ≫ e.inv) κ where
  sourceQuasicategory := inferInstance
  targetQuasicategory := inferInstance
  isRegular := h.isRegular
  exists_colimit {K} _ hK d := by
    obtain ⟨c, hc, hc'⟩ := h.exists_colimit hK (d ≫ e.hom)
    refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 hc'⟩
    rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  preserves_colimit {K} _ hK c hc := by
    have hAssoc : c ≫ e.hom ≫ F ≫ e.inv = ((c ≫ e.hom) ≫ F) ≫ e.inv := by simp [Category.assoc]
    rw [hAssoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) _).2 (h.preserves_colimit hK _
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso e.hom) _).2 hc))

private theorem isAccessibleLeftExactLocalizationEndofunctor_of_adj
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] (hB : AdmitsFiniteColimits B.op)
    {L : A ⟶ B} {R : B ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {κ : Cardinal.{u}} (hCont : IsKappaContinuousOfSize (L ≫ R) κ) :
    IsAccessibleLeftExactLocalizationEndofunctor.{u} (L ≫ R) :=
  ⟨⟨B, inferInstance, L, R, hAdj, hR, NaturallyEquivalent.refl _⟩,
    hL.comp (isLeftExact_of_isQuasicategoryLeftAdjoint hB hAdj), κ, hCont⟩

/-- Shrunk order isomorphism `Opens X ≃o Shrink.{u} (Opens X)`. -/
def orderIsoShrinkOpens (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    letI : Small.{u} (Opens X) := small_opens_of_small X
    Opens X ≃o Shrink.{u} (Opens X) :=
  letI : Small.{u} (Opens X) := small_opens_of_small X
  orderIsoShrink (Opens X)

/-- If `X : Type (u + 1)` is `u`-small, `Opens X` is a `u`-small complete lattice, so its shrunk
nerve `opensNerve X : SSet.{u}` is a small quasicategory admitting finite limits and a final
object. -/
def opensNerve (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] : SSet.{u} :=
  letI : Small.{u} (Opens X) := small_opens_of_small X
  nerve (Shrink.{u} (Opens X))

instance opensNerve_quasicategory (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    (opensNerve X).Quasicategory := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  change (nerve (Shrink.{u} (Opens X))).Quasicategory
  infer_instance

/-- `opensNerve X` admits finite limits. -/
theorem admitsFiniteColimits_op_opensNerve (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    AdmitsFiniteColimits (opensNerve X).op := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  let e : Opens X ≃o Shrink.{u} (Opens X) := orderIsoShrink (Opens X)
  let : CompleteLattice (Shrink.{u} (Opens X)) := e.symm.toEquiv.completeLattice
  have : HasFiniteLimits (Shrink.{u} (Opens X)) :=
    hasFiniteLimits_of_hasLimitsOfSize.{u, u} (C := Shrink.{u} (Opens X))
  exact FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := Shrink.{u} (Opens X))

/-- The final vertex of `opensNerve X` corresponding to `⊤ : Opens X`. -/
def opensNerveTop (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    (opensNerve X) _⦋0⦌ :=
  letI : Small.{u} (Opens X) := small_opens_of_small X
  nerveEquiv.symm (orderIsoShrink (Opens X) ⊤)

/-- `opensNerveTop X` is a final object of `opensNerve X`. -/
theorem isFinal_opensNerveTop (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsFinal (opensNerve X) (opensNerveTop X) := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  change IsFinal (nerve (Shrink.{u} (Opens X))) (nerveEquiv.symm (orderIsoShrink (Opens X) ⊤))
  rw [isFinal_nerve_iff_nonempty_isTerminal]
  refine ⟨IsTerminal.ofUniqueHom (fun U ↦ homOfLE ?_) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have h : (orderIsoShrink (Opens X)).symm U ≤ (⊤ : Opens X) := le_top
  simp

/-- The vertex of `nerve (Opens X)ᵒᵖ` corresponding to `⊤ : Opens X`. -/
abbrev topOpenVertex (X : Type (u + 1)) [TopologicalSpace X] : (nerve (Opens X)ᵒᵖ) _⦋0⦌ :=
  nerveEquiv.symm (op (⊤ : Opens X))

/-- Canonical isomorphism `nerve (Opens X)ᵒᵖ ≅ uliftFunctor.obj (opensNerve X).op`. -/
def nerveOpensOpIsoUlift (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    nerve (Opens X)ᵒᵖ ≅ (SSet.uliftFunctor.{u + 1, u}).obj (opensNerve X).op :=
  letI : Small.{u} (Opens X) := small_opens_of_small X
  nerveOpLiftIso (orderIsoShrink (Opens X)) ≪≫ (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso _)

theorem nerveOpensOpIsoUlift_inv_top (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    (nerveOpensOpIsoUlift X).inv.app (op ⦋0⦌) (opLiftVertex (opensNerveTop X)) =
      topOpenVertex X := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  change (nerveOpLiftIso (orderIsoShrink (Opens X))).inv.app (op ⦋0⦌)
      (ULift.up ((nerveOpIso (Shrink.{u} (Opens X))).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (nerveEquiv.symm (orderIsoShrink (Opens X) ⊤))))) = _
  rw [nerveOpIso_inv_app]
  exact ComposableArrows.ext₀ (congrArg op ((orderIsoShrink (Opens X)).symm_apply_apply ⊤))

theorem nerveOpensOpIsoUlift_hom_top (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    (nerveOpensOpIsoUlift X).hom.app (op ⦋0⦌) (topOpenVertex X) =
      opLiftVertex (opensNerveTop X) := by
  rw [← nerveOpensOpIsoUlift_inv_top X]
  exact ConcreteCategory.congr_hom (congr_app (nerveOpensOpIsoUlift X).inv_hom_id (op ⦋0⦌)) _

/-- Canonical isomorphism between `Fun(N(Opens X)ᵒᵖ, Z)` and `presheavesWith Z (opensNerve X)`. -/
def presheavesOnSpaceIso (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] (Z : SSet.{u + 1}) :
    (ihom (nerve (Opens X)ᵒᵖ)).obj Z ≅ presheavesWith.{u + 1, u} Z (opensNerve X) where
  hom := (pre (nerveOpensOpIsoUlift X).inv).app Z
  inv := (pre (nerveOpensOpIsoUlift X).hom).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
    rfl

@[reassoc]
theorem presheavesOnSpaceIso_hom_evalAtFinal (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (Z : SSet.{u + 1}) :
    (presheavesOnSpaceIso X Z).hom ≫ evalAtFinal (opensNerve X) (opensNerveTop X) Z =
      evalAtVertex (topOpenVertex X) Z := by
  dsimp only [presheavesOnSpaceIso, evalAtFinal]
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hL : lift (SSet.const (opLiftVertex (opensNerveTop X)))
        (𝟙 ((ihom (nerve (Opens X)ᵒᵖ)).obj Z)) ≫
      ((nerveOpensOpIsoUlift X).inv ▷ (ihom (nerve (Opens X)ᵒᵖ)).obj Z) =
      lift (SSet.const (topOpenVertex X))
        (𝟙 ((ihom (nerve (Opens X)ᵒᵖ)).obj Z)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      congr 1
      rw [← nerveOpensOpIsoUlift_hom_top X]
      exact ConcreteCategory.congr_hom (congr_app (nerveOpensOpIsoUlift X).hom_inv_id (op ⦋0⦌)) _
    · simp
  rw [hL, ← Category.id_comp (evalAtVertex _ Z), comp_evalAtVertex, uncurry_id_eq_ev]

@[reassoc]
theorem presheavesOnSpaceIso_hom_map (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B : SSet.{u + 1}} (f : A ⟶ B) :
    (presheavesOnSpaceIso X A).hom ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (opensNerve X).op)).map f =
      (ihom (nerve (Opens X)ᵒᵖ)).map f ≫ (presheavesOnSpaceIso X B).hom :=
  ((pre (nerveOpensOpIsoUlift X).inv).naturality f).symm

/-- For an ∞-topos `Z`, `Fun(N(Opens X)ᵒᵖ, Z)` is an ∞-topos. -/
theorem isInfinityTopos_presheavesOnSpace (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    IsInfinityTopos.{u, u + 1} ((ihom (nerve (Opens X)ᵒᵖ)).obj Z) := by
  have := hZ.quasicategory_ambient
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheavesWith.{u + 1, u} Z (opensNerve X)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact isInfinityTopos_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso (presheavesOnSpaceIso X Z).inv)
    (isInfinityTopos_presheavesWith hZ (opensNerve X))

/-- `op (⊤ : Opens X)` is initial in `nerve (Opens X)ᵒᵖ`. -/
theorem isInitial_top_nerveOpensOp (X : Type (u + 1)) [TopologicalSpace X] :
    IsInitial (nerve (Opens X)ᵒᵖ) (topOpenVertex X) := by
  rw [topOpenVertex, isInitial_nerve_iff_nonempty_isInitial]
  exact ⟨IsInitial.ofUniqueHom (fun U ↦ (homOfLE (le_top : U.unop ≤ ⊤)).op)
    (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- Evaluation at `⊤ : Opens X` on `Fun(N(Opens X)ᵒᵖ, Z)` is a geometric pushforward whenever
`Z` admits finite limits. -/
theorem isGeometricPushforward_evalAtTop (X : Type (u + 1)) [TopologicalSpace X]
    {Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : AdmitsFiniteColimits Z.op) :
    IsGeometricPushforward (evalAtVertex (topOpenVertex X) Z) :=
  ⟨FilteredDiagonalBaseChange.diagonalFunctor (nerve (Opens X)ᵒᵖ) Z,
    isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex (isInitial_top_nerveOpensOp X),
    FilteredDiagonalBaseChange.isLeftExact_diagonalFunctor (nerve (Opens X)ᵒᵖ) Z hZ⟩

private theorem subcomplex_eqToIso_hom_ι' {Y : SSet.{v}} {S₁ S₂ : Y.Subcomplex} (h : S₁ = S₂) :
    (Subcomplex.eqToIso h).hom ≫ S₂.ι = S₁.ι := by
  subst h
  exact Category.id_comp _

private theorem subcomplex_eqToIso_inv_ι' {Y : SSet.{v}} {S₁ S₂ : Y.Subcomplex} (h : S₁ = S₂) :
    (Subcomplex.eqToIso h).inv ≫ S₁.ι = S₂.ι := by
  subst h
  exact Category.id_comp _

end Helpers

/-! ### Section 2: Accessibility of sheafification on `Shv(X)` and `Shv(X; 𝒳)` as an ∞-topos -/

section ToposStructure

private theorem small_N_of_small {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] :
    Small.{u} K.N :=
  small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
    refine (SSet.N.ext_iff x y).2 ?_
    exact congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ SSet.S.mk z.2) h

/-- Sheafification on `X` gives a left exact, accessible reflector `a ⊣ (sheavesOfSpace X spaces).ι`
whose endofunctor `a ≫ ι` has essential image `sheafObjects X spaces.{u}`. -/
private theorem exists_accessibleSheafification
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    ∃ (a : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
      (κ : Cardinal.{u}),
      IsQuasicategoryLeftAdjoint a (sheavesOfSpace X spaces.{u}).ι ∧
      IsLeftExact a ∧
      IsKappaContinuousOfSize (a ≫ (sheavesOfSpace X spaces.{u}).ι) κ ∧
      essentialImageProperty (a ≫ (sheavesOfSpace X spaces.{u}).ι) =
        sheafObjects X spaces.{u} := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  let : Small.{u} (LowerSet (Opens X)) :=
    small_of_injective (β := Set (Opens X)) (f := fun S ↦ (S : Set (Opens X))) SetLike.coe_injective
  let U := nerve (Opens X)ᵒᵖ
  let P := (ihom U).obj spaces.{u}
  let : P.Quasicategory := functorSimplicialSet_quasicategory U spaces.{u}
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hEqObj : sheafObjects X spaces.{u} = latticeSheafObjects (Opens X) spaces.{u} :=
    sheafObjects_eq_latticeSheafObjects X spaces.{u}
  obtain ⟨a₀, ha₀Adj, ha₀Lex⟩ := exists_leftAdjoint_latticeSheafObjects_ι (Opens X)
  let eSub : (fullSubcategory P (latticeSheafObjects (Opens X) spaces.{u}) : SSet.{u + 1}) ≅
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.eqToIso (congrArg (fullSubcategory P) hEqObj.symm)
  have heSub_ι : eSub.hom ≫ (sheavesOfSpace X spaces.{u}).ι =
      (fullSubcategory P (latticeSheafObjects (Opens X) spaces.{u})).ι :=
    subcomplex_eqToIso_hom_ι' _
  let a : P ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := a₀ ≫ eSub.hom
  let i : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ P := (sheavesOfSpace X spaces.{u}).ι
  have haAdj : IsQuasicategoryLeftAdjoint a i := by
    have h1 := isQuasicategoryLeftAdjoint_comp a₀ eSub.hom
      (fullSubcategory P (latticeSheafObjects (Opens X) spaces.{u})).ι eSub.inv
      ha₀Adj (isQuasicategoryLeftAdjoint_of_iso eSub)
    have h2 : eSub.inv ≫ (fullSubcategory P (latticeSheafObjects (Opens X) spaces.{u})).ι = i := by
      rw [← heSub_ι, Iso.inv_hom_id_assoc]
    rwa [h2] at h1
  have haLex : IsLeftExact a := ha₀Lex.comp (isLeftExact_of_isIso eSub.hom)
  have hPtopos : IsInfinityTopos.{u, u + 1} P :=
    isInfinityTopos_presheavesOnSpace X isInfinityTopos_spaces.{u}
  let K (S : LowerSet (Opens X)) : SSet.{u + 1} :=
    nerve (posetSubBelow (· ∈ S) (lowerSetSup (Opens X) S))ᵒᵖ
  have hSmallK (S : LowerSet (Opens X)) : Small.{u} (K S).N := by
    let : FunctorToTypes.Small.{u} (K S) :=
      small_nerve_posetSubBelow_of_small (lowerSetSup (Opens X) S) (S : Set (Opens X))
    exact small_N_of_small
  obtain ⟨κ, hκ, hKlt⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u} (fun S ↦ (K S).N)
  have hClosed : ∀ {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
      ∀ q : simplicialRightCone I ⟶ P, IsColimitDiagram q →
        (∀ k : I _⦋0⦌, sheafObjects X spaces.{u} (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) k))) →
        sheafObjects X spaces.{u} (HomotopyCategory.mk (colimitConeApex q)) := by
    intro I _ hI q hq hk
    rw [hEqObj] at hk ⊢
    exact coneLimitObjects_colimitConeApex _ hKlt hI q hq hk
  have hContE : IsKappaContinuousOfSize (a ≫ i) κ :=
    { sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      isRegular := hκ
      exists_colimit := fun _ d ↦ hPtopos.admitsSmallColimits d
      preserves_colimit := fun hI c hc ↦ by
        have hc' : IsColimitDiagram (c ≫ a) := haAdj.isColimitDiagram_comp c hc
        have h1 := isColimitDiagram_comp_fullSubcategory_ι hPtopos.admitsSmallColimits hClosed hI
          (c ≫ a) hc'
        rwa [Category.assoc] at h1 }
  have hCou : AreHomotopic (i ≫ a) (𝟙 _) :=
    haAdj.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
  have hEss : essentialImageProperty (a ≫ i) = sheafObjects X spaces.{u} := by
    ext y
    constructor
    · rintro ⟨x, ⟨iso⟩⟩
      have hmem : sheafObjects X spaces.{u} (HomotopyCategory.mk ((a ≫ i).app (op ⦋0⦌)
          (HomotopyCategory.objEquiv x))) :=
        (mem_fullSubcategory_obj_zero _ _).1 (a.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)).property
      have hEqX : (mapHomotopyCategory (a ≫ i)).obj x =
          HomotopyCategory.mk ((a ≫ i).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) := by
        induction x using HomotopyCategory.rec with
        | mk v => rfl
      rw [hEqObj] at hmem ⊢
      exact coneLimitObjects_of_iso _ (eqToIso hEqX.symm ≪≫ iso) hmem
    · intro hy
      let v : P _⦋0⦌ := HomotopyCategory.objEquiv y
      have hv : v ∈ (sheavesOfSpace X spaces.{u}).obj (op ⦋0⦌) :=
        (mem_fullSubcategory_obj_zero _ v).2 hy
      let v' : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ := ⟨v, hv⟩
      obtain ⟨iso⟩ := iso_homotopyCategory_of_areHomotopic (hCou.comp_right i) v'
      refine ⟨y, ⟨?_⟩⟩
      have h1 : (mapHomotopyCategory (a ≫ i)).obj y =
          HomotopyCategory.mk (((i ≫ a) ≫ i).app (op ⦋0⦌) v') := by
        induction y using HomotopyCategory.rec with
        | mk w => rfl
      have h2 : HomotopyCategory.mk ((𝟙 _ ≫ i).app (op ⦋0⦌) v') = y := by
        induction y using HomotopyCategory.rec with
        | mk w => rfl
      exact eqToIso h1 ≪≫ iso ≪≫ eqToIso h2
  exact ⟨a, κ, haAdj, haLex, hContE, hEss⟩

/-- Essential image of `(ihom K).map (L ≫ G)` when `L ⊣ G` with `G` fully faithful. -/
private theorem essentialImageProperty_ihom_map_localization
    {K A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {G : B ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G) :
    essentialImageProperty ((ihom K).map (L ≫ G)) =
      coefficientDiagramObjects K A (essentialImageProperty (L ≫ G)) := by
  let : ((ihom K).obj A).Quasicategory := functorSimplicialSet_quasicategory K A
  let : ((ihom K).obj B).Quasicategory := functorSimplicialSet_quasicategory K B
  let P : ObjectProperty A.HomotopyCategory := essentialImageProperty (L ≫ G)
  let : (fullSubcategory A P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let L' : A ⟶ (fullSubcategory A P : SSet.{v}) := toEssentialImage (L ≫ G)
  have hLoc : IsLocalizationEndofunctor (L ≫ G) :=
    ⟨B, inferInstance, L, G, hAdj, hG, NaturallyEquivalent.refl _⟩
  have hAdj' : IsQuasicategoryLeftAdjoint L' (fullSubcategory A P).ι :=
    ((localizationUnitCriterion (L ≫ G)).out 1 2).1 hLoc
  have hEqLG : L' ≫ (fullSubcategory A P).ι = L ≫ G := toEssentialImage_ι (L ≫ G)
  ext y
  induction y using HomotopyCategory.rec with
  | mk v =>
    let F : K ⟶ A := (functionSpaceVertexEquiv K A).symm v
    have hv : v = functionSpaceVertexEquiv K A F := (Equiv.apply_symm_apply _ v).symm
    constructor
    · rintro ⟨x, ⟨iso⟩⟩ k
      let H : K ⟶ A := (functionSpaceVertexEquiv K A).symm (HomotopyCategory.objEquiv x)
      have hEvIso : (mapHomotopyCategory (evalAtVertex k A)).obj
            ((mapHomotopyCategory ((ihom K).map (L ≫ G))).obj x) ≅
          HomotopyCategory.mk (F.app (op ⦋0⦌) k) :=
        (mapHomotopyCategory (evalAtVertex k A)).mapIso iso ≪≫ eqToIso (by
          rw [mapHomotopyCategory_obj_mk, hv, evalAtVertex_app_functionSpaceVertexEquiv])
      have hDom : (mapHomotopyCategory (evalAtVertex k A)).obj
            ((mapHomotopyCategory ((ihom K).map (L ≫ G))).obj x) =
          (mapHomotopyCategory (L ≫ G)).obj (HomotopyCategory.mk (H.app (op ⦋0⦌) k)) := by
        induction x using HomotopyCategory.rec with
        | mk u =>
          rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
          congr 1
          change ((ihom K).map (L ≫ G) ≫ evalAtVertex k A).app (op ⦋0⦌) u = _
          rw [ihom_map_comp_evalAtVertex]
          change (L ≫ G).app (op ⦋0⦌) ((evalAtVertex k A).app (op ⦋0⦌) u) = _
          have hu : u = functionSpaceVertexEquiv K A H := (Equiv.apply_symm_apply _ u).symm
          rw [hu, evalAtVertex_app_functionSpaceVertexEquiv]
      exact ⟨HomotopyCategory.mk (H.app (op ⦋0⦌) k), ⟨eqToIso hDom.symm ≪≫ hEvIso⟩⟩
    · intro hF
      have hRange : Subcomplex.range F ≤ fullSubcategory A P :=
        range_le_fullSubcategory_of_vertices P F fun k ↦ hF k
      let F' : K ⟶ (fullSubcategory A P : SSet.{v}) := Subcomplex.lift F hRange
      let v' : ((ihom K).obj (fullSubcategory A P : SSet.{v})) _⦋0⦌ :=
        functionSpaceVertexEquiv K _ F'
      have hAdjK := FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hAdj' K
      have hFFK := FilteredDiagonalBaseChange.isFullyFaithful_ihom_map
        (isFullyFaithful_fullSubcategory_ι P) (K := K)
      have hCou : AreHomotopic ((ihom K).map (fullSubcategory A P).ι ≫ (ihom K).map L') (𝟙 _) :=
        hAdjK.areHomotopic_counit hFFK
      obtain ⟨iso⟩ := iso_homotopyCategory_of_areHomotopic
        (hCou.comp_right ((ihom K).map (fullSubcategory A P).ι)) v'
      have hv' : ((ihom K).map (fullSubcategory A P).ι).app (op ⦋0⦌) v' = v := by
        dsimp only [v']
        rw [SSet.functionSpaceVertexEquiv_post, Subcomplex.lift_ι, ← hv]
      have hLHS : (mapHomotopyCategory ((ihom K).map (L ≫ G))).obj (HomotopyCategory.mk v) =
          HomotopyCategory.mk ((((ihom K).map (fullSubcategory A P).ι ≫ (ihom K).map L') ≫
            (ihom K).map (fullSubcategory A P).ι).app (op ⦋0⦌) v') := by
        rw [mapHomotopyCategory_obj_mk]
        congr 1
        rw [← hEqLG, Functor.map_comp]
        change ((ihom K).map L' ≫ (ihom K).map (fullSubcategory A P).ι).app (op ⦋0⦌) v = _
        rw [← hv']
        rfl
      have hRHS : HomotopyCategory.mk ((𝟙 _ ≫ (ihom K).map (fullSubcategory A P).ι).app (op ⦋0⦌) v') =
          HomotopyCategory.mk v := by
        rw [Category.id_comp, hv']
      exact ⟨HomotopyCategory.mk v, ⟨eqToIso hLHS ≪≫ iso ≪≫ eqToIso hRHS⟩⟩

/-- Essential image of a conjugated endofunctor `e.hom ≫ F ≫ e.inv`. -/
private theorem essentialImageProperty_conj_iso {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {F : D ⟶ D} (e : C ≅ D) (x : C.HomotopyCategory) :
    essentialImageProperty (e.hom ≫ F ≫ e.inv) x ↔
      essentialImageProperty F ((mapHomotopyCategory e.hom).obj x) := by
  constructor
  · rintro ⟨a, ⟨iso⟩⟩
    refine ⟨(mapHomotopyCategory e.hom).obj a, ⟨?_⟩⟩
    have h1 : (mapHomotopyCategory e.hom).obj
          ((mapHomotopyCategory (e.hom ≫ F ≫ e.inv)).obj a) =
        (mapHomotopyCategory F).obj ((mapHomotopyCategory e.hom).obj a) := by
      rw [← mapHomotopyCategory_comp_obj, Category.assoc, Category.assoc, e.inv_hom_id,
        Category.comp_id, mapHomotopyCategory_comp_obj]
    exact eqToIso h1.symm ≪≫ (mapHomotopyCategory e.hom).mapIso iso
  · rintro ⟨b, ⟨iso⟩⟩
    refine ⟨(mapHomotopyCategory e.inv).obj b, ⟨?_⟩⟩
    have h1 : (mapHomotopyCategory (e.hom ≫ F ≫ e.inv)).obj ((mapHomotopyCategory e.inv).obj b) =
        (mapHomotopyCategory e.inv).obj ((mapHomotopyCategory F).obj b) := by
      rw [← mapHomotopyCategory_comp_obj, ← Category.assoc e.inv, e.inv_hom_id, Category.id_comp,
        mapHomotopyCategory_comp_obj]
    have h2 : (mapHomotopyCategory e.inv).obj ((mapHomotopyCategory e.hom).obj x) = x := by
      rw [← mapHomotopyCategory_comp_obj, e.hom_inv_id, mapHomotopyCategory_id_obj]
    exact eqToIso h1 ≪≫ (mapHomotopyCategory e.inv).mapIso iso ≪≫ eqToIso h2

/-- A categorical equivalence `e : A ⟶ B` between quasicategories restricts to a categorical
equivalence `sheavesOfSpace X A ⟶ sheavesOfSpace X B`. -/
private theorem exists_sheavesOfSpace_equivalence_of_categoricalEquivalence
    (X : Type (u + 1)) [TopologicalSpace X] {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : SSet.categoricalEquivalences e) :
    ∃ (f : (sheavesOfSpace X A : SSet.{u + 1}) ⟶ (sheavesOfSpace X B : SSet.{u + 1})),
      f ≫ (sheavesOfSpace X B).ι = (sheavesOfSpace X A).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map e ∧
      SSet.categoricalEquivalences f := by
  let U := nerve (Opens X)ᵒᵖ
  let : ((ihom U).obj A).Quasicategory := functorSimplicialSet_quasicategory U A
  let : ((ihom U).obj B).Quasicategory := functorSimplicialSet_quasicategory U B
  let : (sheavesOfSpace X A : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X B : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse_of_catEquiv he
  have hAdj_es : IsQuasicategoryLeftAdjoint e s := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁ hs₂
  have hAdj_se : IsQuasicategoryLeftAdjoint s e := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₂ hs₁
  have hPres_e : PreservesCoveringSieveLimits X e := preservesCoveringSieveLimits_of_rightAdjoint X hAdj_se
  have hPres_s : PreservesCoveringSieveLimits X s := preservesCoveringSieveLimits_of_rightAdjoint X hAdj_es
  have hRange_e : Subcomplex.range ((sheavesOfSpace X A).ι ≫ (ihom U).map e) ≤ sheavesOfSpace X B := by
    apply range_le_fullSubcategory_of_vertices (sheafObjects X B) _
    intro v
    let F : U ⟶ A := (functionSpaceVertexEquiv U A).symm v.val
    have hv : v.val = functionSpaceVertexEquiv U A F := (Equiv.apply_symm_apply _ v.val).symm
    have hF : IsSheaf F := (mem_sheavesOfSpace_vertex F).1 (hv ▸ v.property)
    change sheafObjects X B (HomotopyCategory.mk (((ihom U).map e).app (op ⦋0⦌) v.val))
    rw [hv, SSet.functionSpaceVertexEquiv_post]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((mem_sheavesOfSpace_vertex (F ≫ e)).2 (isSheaf_comp_of_preservesDiagram (hPres_e F) hF))
  have hRange_s : Subcomplex.range ((sheavesOfSpace X B).ι ≫ (ihom U).map s) ≤ sheavesOfSpace X A := by
    apply range_le_fullSubcategory_of_vertices (sheafObjects X A) _
    intro v
    let F : U ⟶ B := (functionSpaceVertexEquiv U B).symm v.val
    have hv : v.val = functionSpaceVertexEquiv U B F := (Equiv.apply_symm_apply _ v.val).symm
    have hF : IsSheaf F := (mem_sheavesOfSpace_vertex F).1 (hv ▸ v.property)
    change sheafObjects X A (HomotopyCategory.mk (((ihom U).map s).app (op ⦋0⦌) v.val))
    rw [hv, SSet.functionSpaceVertexEquiv_post]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((mem_sheavesOfSpace_vertex (F ≫ s)).2 (isSheaf_comp_of_preservesDiagram (hPres_s F) hF))
  let f : (sheavesOfSpace X A : SSet.{u + 1}) ⟶ (sheavesOfSpace X B : SSet.{u + 1}) :=
    Subcomplex.lift ((sheavesOfSpace X A).ι ≫ (ihom U).map e) hRange_e
  let g : (sheavesOfSpace X B : SSet.{u + 1}) ⟶ (sheavesOfSpace X A : SSet.{u + 1}) :=
    Subcomplex.lift ((sheavesOfSpace X B).ι ≫ (ihom U).map s) hRange_s
  have hf_ι : f ≫ (sheavesOfSpace X B).ι = (sheavesOfSpace X A).ι ≫ (ihom U).map e :=
    Subcomplex.lift_ι _ _
  have hg_ι : g ≫ (sheavesOfSpace X A).ι = (sheavesOfSpace X B).ι ≫ (ihom U).map s :=
    Subcomplex.lift_ι _ _
  have hfg : AreHomotopic (f ≫ g) (𝟙 _) := by
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
      (A := sheavesOfSpace X A) ⟨_, rfl⟩ ?_
    rw [Category.assoc, hg_ι, ← Category.assoc, hf_ι, Category.assoc, ← Functor.map_comp,
      Category.id_comp]
    have h1 := (areHomotopic_ihom_map (I := U) hs₁).comp_left (sheavesOfSpace X A).ι
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1
  have hgf : AreHomotopic (g ≫ f) (𝟙 _) := by
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
      (A := sheavesOfSpace X B) ⟨_, rfl⟩ ?_
    rw [Category.assoc, hf_ι, ← Category.assoc, hg_ι, Category.assoc, ← Functor.map_comp,
      Category.id_comp]
    have h1 := (areHomotopic_ihom_map (I := U) hs₂).comp_left (sheavesOfSpace X B).ι
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1
  exact ⟨f, hf_ι, categoricalEquivalences_of_homotopyInverse' hfg hgf⟩

/-- **First part of HTT Theorem 7.3.3.9 (∞-topos structure and sheafification).**
Let `X` be a small topological space and `𝒳` an ∞-topos. Then `Shv(X; 𝒳)` is an ∞-topos, and its
inclusion `(sheavesOfSpace X 𝒳).ι : Shv(X; 𝒳) ⟶ Fun(N(Opens X)ᵒᵖ, 𝒳)` admits a left exact left
adjoint (sheafification for `𝒳`-valued presheaves). -/
theorem isInfinityTopos_and_exists_sheafification_sheavesOfSpace
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    IsInfinityTopos.{u, u + 1} (sheavesOfSpace X 𝒳 : SSet.{u + 1}) ∧
      ∃ L : (ihom (nerve (Opens X)ᵒᵖ)).obj 𝒳 ⟶ (sheavesOfSpace X 𝒳 : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint L (sheavesOfSpace X 𝒳).ι ∧ IsLeftExact L := by
  have := h𝒳.quasicategory_ambient
  let U := nerve (Opens X)ᵒᵖ
  let : ((ihom U).obj 𝒳).Quasicategory := functorSimplicialSet_quasicategory U 𝒳
  let : (sheavesOfSpace X 𝒳 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  -- Step 1: Present `𝒳` as an accessible left exact localization `L ⊣ G : 𝒳 ⟶ P(D)` (HTT 6.1.5.3).
  obtain ⟨_, hUniv, hDisj, hEff⟩ := SiteSheafUniversalProperty.giraud h𝒳
  have hPres : IsPresentableQuasicategory.{u, u + 1} 𝒳 :=
    InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos h𝒳
  obtain ⟨⟨D, hD_qcat, _, L₀, G₀, hAdj₀, hG₀, hL₀, τ, hCont₀⟩, _⟩ :=
    exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory hPres hUniv hDisj hEff
  let : D.Quasicategory := hD_qcat
  let eD : PresheafAmbient.presheaves.{u, 0} D ≅ presheaves D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)
  let : (PresheafAmbient.presheaves.{u, 0} D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let L : presheaves D ⟶ 𝒳 := eD.inv ≫ L₀
  let G : 𝒳 ⟶ presheaves D := G₀ ≫ eD.hom
  have hLG : IsQuasicategoryLeftAdjoint L G := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eD.symm) hAdj₀
    simpa only [L, G, Iso.symm_hom, Iso.symm_inv] using h
  have hG : SimplicialMap.IsFullyFaithful G :=
    SimplicialMap.IsFullyFaithful.comp hG₀
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eD.hom)).1
  have hL : IsLeftExact L := (isLeftExact_of_isIso eD.inv).comp hL₀
  have hContLG : IsKappaContinuousOfSize (L ≫ G) τ := by
    have hEq : L ≫ G = eD.inv ≫ (L₀ ≫ G₀) ≫ eD.hom := by simp [L, G, Category.assoc]
    rw [hEq]
    exact isKappaContinuousOfSize_conj_iso hCont₀ eD.symm
  have hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  -- Step 2: Identify `𝒳` with its essential image `𝒳' = fullSubcategory (presheaves D) P`.
  let P : ObjectProperty (presheaves D).HomotopyCategory := essentialImageProperty (L ≫ G)
  let 𝒳' : SSet.{u + 1} := (fullSubcategory (presheaves D) P : SSet.{u + 1})
  let : 𝒳'.Quasicategory := fullSubcategory_quasicategory P
  let L' : presheaves D ⟶ 𝒳' := toEssentialImage (L ≫ G)
  have hLocLG : IsLocalizationEndofunctor (L ≫ G) :=
    ⟨𝒳, inferInstance, L, G, hLG, hG, NaturallyEquivalent.refl _⟩
  have hAdj' : IsQuasicategoryLeftAdjoint L' (fullSubcategory (presheaves D) P).ι :=
    ((localizationUnitCriterion (L ≫ G)).out 1 2).1 hLocLG
  have hCouG : AreHomotopic (G ≫ L) (𝟙 𝒳) := hLG.areHomotopic_counit hG
  have hRangeG : Subcomplex.range G ≤ fullSubcategory (presheaves D) P := by
    apply range_le_fullSubcategory_of_vertices P G
    intro x
    obtain ⟨iso⟩ := iso_homotopyCategory_of_areHomotopic (hCouG.comp_right G) x
    refine ⟨HomotopyCategory.mk (G.app (op ⦋0⦌) x), ⟨?_⟩⟩
    have h1 : (mapHomotopyCategory (L ≫ G)).obj (HomotopyCategory.mk (G.app (op ⦋0⦌) x)) =
        HomotopyCategory.mk (((G ≫ L) ≫ G).app (op ⦋0⦌) x) := rfl
    have h2 : HomotopyCategory.mk ((𝟙 𝒳 ≫ G).app (op ⦋0⦌) x) =
        HomotopyCategory.mk (G.app (op ⦋0⦌) x) := by rw [Category.id_comp]
    exact eqToIso h1 ≪≫ iso ≪≫ eqToIso h2
  let eG : 𝒳 ⟶ 𝒳' := Subcomplex.lift G hRangeG
  have heG_ι : eG ≫ (fullSubcategory (presheaves D) P).ι = G := Subcomplex.lift_ι _ _
  have heG_eq : SSet.categoricalEquivalences eG := by
    have hff : SimplicialMap.IsFullyFaithful eG :=
      isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι P) (heG_ι.symm ▸ hG)
    obtain ⟨hffι⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    have hess : (mapHomotopyCategory eG).EssSurj := ⟨fun y ↦ by
      let yV : 𝒳' _⦋0⦌ := HomotopyCategory.objEquiv y
      obtain ⟨z, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero P yV.val).1 yV.property
      let x₀ : 𝒳 _⦋0⦌ := L.app (op ⦋0⦌) (HomotopyCategory.objEquiv z)
      have hιIso : (mapHomotopyCategory (fullSubcategory (presheaves D) P).ι).obj
            ((mapHomotopyCategory eG).obj (HomotopyCategory.mk x₀)) ≅
          (mapHomotopyCategory (fullSubcategory (presheaves D) P).ι).obj y := by
        have h1 : (mapHomotopyCategory (fullSubcategory (presheaves D) P).ι).obj
              ((mapHomotopyCategory eG).obj (HomotopyCategory.mk x₀)) =
            (mapHomotopyCategory (L ≫ G)).obj z := by
          rw [← mapHomotopyCategory_comp_obj, heG_ι]
          induction z using HomotopyCategory.rec with
          | mk w => rfl
        have h2 : (mapHomotopyCategory (fullSubcategory (presheaves D) P).ι).obj y =
            HomotopyCategory.mk yV.val := by
          induction y using HomotopyCategory.rec with
          | mk w => rfl
        exact eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm
      exact ⟨HomotopyCategory.mk x₀, ⟨hffι.preimageIso hιIso⟩⟩⟩
    rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    exact ⟨hess,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap eG).1 hff⟩
  -- Step 3: Build the two accessible left exact localization endofunctors on `A = P(X; P(D))`.
  let A := (ihom U).obj (presheaves D)
  let : A.Quasicategory := functorSimplicialSet_quasicategory U (presheaves D)
  have hA_topos : IsInfinityTopos.{u, u + 1} A := isInfinityTopos_presheavesOnSpace X hPD_topos
  -- First localization: `E₁ = (ihom U).map (L ≫ G)` with essential image `P(X; 𝒳')`.
  let E₁ : A ⟶ A := (ihom U).map (L ≫ G)
  have hE₁ : IsAccessibleLeftExactLocalizationEndofunctor.{u} E₁ := by
    have hEq : E₁ = (ihom U).map L ≫ (ihom U).map G := Functor.map_comp _ _ _
    rw [hEq]
    refine isAccessibleLeftExactLocalizationEndofunctor_of_adj
      (isInfinityTopos_presheavesOnSpace X h𝒳).admitsFiniteColimits_op
      (FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG U)
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hG)
      (FilteredDiagonalBaseChange.isLeftExact_ihom_map hPD_topos.admitsFiniteColimits_op hL)
      (by rw [← hEq]; exact FilteredDiagonalBaseChange.isKappaContinuousOfSize_ihom_map hContLG)
  have hEss₁ : essentialImageProperty E₁ = coefficientDiagramObjects U (presheaves D) P :=
    essentialImageProperty_ihom_map_localization hLG hG
  -- Second localization: `E₂ = swap.hom ≫ (ihom D').map (a_shv ≫ i_shv) ≫ swap.inv`,
  -- with essential image `sheafObjects X (presheaves D)`.
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  obtain ⟨a_shv, κ_shv, ha_shv_adj, ha_shv_lex, ha_shv_cont, ha_shv_ess⟩ :=
    exists_accessibleSheafification X
  have hPX_topos : IsInfinityTopos.{u, u + 1} ((ihom U).obj spaces.{u}) :=
    isInfinityTopos_presheavesOnSpace X isInfinityTopos_spaces.{u}
  let swap : A ≅ (ihom D').obj ((ihom U).obj spaces.{u}) := functorSwapIso U D' spaces.{u}
  let : ((ihom D').obj ((ihom U).obj spaces.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory D' ((ihom U).obj spaces.{u})
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom D').obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory D' _
  let E₂ : A ⟶ A := swap.hom ≫ (ihom D').map (a_shv ≫ (sheavesOfSpace X spaces.{u}).ι) ≫ swap.inv
  have hE₂ : IsAccessibleLeftExactLocalizationEndofunctor.{u} E₂ := by
    let L₂ : A ⟶ (ihom D').obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
      swap.hom ≫ (ihom D').map a_shv
    let R₂ : (ihom D').obj (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ A :=
      (ihom D').map (sheavesOfSpace X spaces.{u}).ι ≫ swap.inv
    have hEq : E₂ = L₂ ≫ R₂ := by
      dsimp only [E₂, L₂, R₂]
      rw [Functor.map_comp, Category.assoc, Category.assoc]
    rw [hEq]
    refine isAccessibleLeftExactLocalizationEndofunctor_of_adj
      (isInfinityTopos_presheavesWith (isInfinityTopos_sheavesOfSpace X) D).admitsFiniteColimits_op
      (isQuasicategoryLeftAdjoint_comp swap.hom ((ihom D').map a_shv) swap.inv
        ((ihom D').map (sheavesOfSpace X spaces.{u}).ι)
        (isQuasicategoryLeftAdjoint_of_iso swap)
        (FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map ha_shv_adj D'))
      (SimplicialMap.IsFullyFaithful.comp
        (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map (isFullyFaithful_fullSubcategory_ι _))
        (isFullyFaithful_and_essSurj_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso swap.inv)).1)
      ((isLeftExact_of_isIso swap.hom).comp
        (FilteredDiagonalBaseChange.isLeftExact_ihom_map hPX_topos.admitsFiniteColimits_op ha_shv_lex))
      (by
        rw [← hEq]
        exact isKappaContinuousOfSize_conj_iso
          (FilteredDiagonalBaseChange.isKappaContinuousOfSize_ihom_map ha_shv_cont) swap)
  have hEss₂ : essentialImageProperty E₂ = sheafObjects X (presheaves D) := by
    have hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
        FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) :=
      fun V S _ ↦ small_nerve_posetSubBelow_of_small V S
    have hEss_ihom : essentialImageProperty ((ihom D').map (a_shv ≫ (sheavesOfSpace X spaces.{u}).ι)) =
        coefficientDiagramObjects D' ((ihom U).obj spaces.{u}) (sheafObjects X spaces.{u}) := by
      rw [essentialImageProperty_ihom_map_localization ha_shv_adj (isFullyFaithful_fullSubcategory_ι _),
        ha_shv_ess]
    ext x
    rw [essentialImageProperty_conj_iso swap x, hEss_ihom]
    induction x using HomotopyCategory.rec with
    | mk v =>
      let H : U ⟶ presheaves D := (functionSpaceVertexEquiv U (presheaves D)).symm v
      have hv : v = functionSpaceVertexEquiv U (presheaves D) H := (Equiv.apply_symm_apply _ v).symm
      rw [mapHomotopyCategory_obj_mk]
      change (∀ d : D' _⦋0⦌, sheafObjects X spaces.{u} (HomotopyCategory.mk
          (((functionSpaceVertexEquiv D' ((ihom U).obj spaces.{u})).symm
            (swap.hom.app (op ⦋0⦌) v)).app (op ⦋0⦌) d))) ↔
        sheafObjects X (presheaves D) (HomotopyCategory.mk v)
      rw [hv]
      have hSwapEval (d : D' _⦋0⦌) :
          ((functionSpaceVertexEquiv D' ((ihom U).obj spaces.{u})).symm
            (swap.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv U (presheaves D) H))).app (op ⦋0⦌) d =
            functionSpaceVertexEquiv U spaces.{u} (H ≫ evalAtVertex d spaces.{u}) :=
        functorSwapIso_hom_vertex_eval H d
      simp_rw [hSwapEval]
      rw [← mem_fullSubcategory_obj_zero (sheafObjects X (presheaves D)), mem_sheavesOfSpace_vertex,
        isSheaf_functor_iff (admitsCoveringSieveLimits_spaces hSmall) H]
      refine forall_congr' fun d ↦ ?_
      rw [← mem_fullSubcategory_obj_zero (sheafObjects X spaces.{u}), mem_sheavesOfSpace_vertex]
  -- Step 4: Apply HTT Lemma 6.3.3.4 to the pair `{E₁, E₂}` on the ∞-topos `A`.
  let fam : ULift.{u} Bool → (A ⟶ A) := fun b ↦ if b.down then E₂ else E₁
  have hfam : ∀ b, IsAccessibleLeftExactLocalizationEndofunctor.{u} (fam b) := by
    rintro ⟨false | true⟩
    · exact hE₁
    · exact hE₂
  obtain ⟨R_int, hR_int, hTop_int⟩ :=
    exists_isAccessibleLeftExactLocalization_localizationIntersection_of_isInfinityTopos
      hA_topos fam hfam
  -- Identify `fullSubcategory A (localizationIntersection fam)` with `sheavesOfSpace X 𝒳'`.
  have hSubEq : fullSubcategory A (localizationIntersection fam) =
      Subcomplex.range ((ihom U).map (fullSubcategory (presheaves D) P).ι) ⊓
        sheavesOfSpace X (presheaves D) := by
    rw [range_ihom_map_fullSubcategory_ι_eq U (presheaves D) P]
    ext ⟨n⟩ σ
    change (∀ v : ⦋0⦌ ⟶ n, ∀ b : ULift.{u} Bool,
        essentialImageProperty (fam b) (HomotopyCategory.mk (A.map v.op σ))) ↔
      (∀ v : ⦋0⦌ ⟶ n, coefficientDiagramObjects U (presheaves D) P
          (HomotopyCategory.mk (A.map v.op σ))) ∧
        (∀ v : ⦋0⦌ ⟶ n, sheafObjects X (presheaves D) (HomotopyCategory.mk (A.map v.op σ)))
    rw [← forall_and]
    refine forall_congr' fun v ↦ ?_
    constructor
    · intro h
      exact ⟨hEss₁ ▸ h ⟨false⟩, hEss₂ ▸ h ⟨true⟩⟩
    · rintro ⟨h1, h2⟩ ⟨false | true⟩
      · exact hEss₁.symm ▸ h1
      · exact hEss₂.symm ▸ h2
  let eInt : (sheavesOfSpace X 𝒳' : SSet.{u + 1}) ≅
      (fullSubcategory A (localizationIntersection fam) : SSet.{u + 1}) :=
    reflectivePresheafSheavesIsoIntersection X P hAdj' ≪≫ (Subcomplex.eqToIso hSubEq).symm
  have heInt_hom_ι : eInt.hom ≫ (fullSubcategory A (localizationIntersection fam)).ι =
      (sheavesOfSpace X 𝒳').ι ≫ (ihom U).map (fullSubcategory (presheaves D) P).ι := by
    dsimp only [eInt, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, subcomplex_eqToIso_inv_ι' hSubEq]
    exact sheavesOfSpaceIsoIntersection_hom_ι P _
  -- Transfer ∞-topos structure and left exact sheafification from `intersection` to `Shv(X; 𝒳')`
  -- and then along the equivalence `eG : 𝒳 ⟶ 𝒳'` to `Shv(X; 𝒳)`.
  let : (fullSubcategory A (localizationIntersection fam) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (sheavesOfSpace X 𝒳' : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom U).obj 𝒳').Quasicategory := functorSimplicialSet_quasicategory U 𝒳'
  have hTop_𝒳' : IsInfinityTopos.{u, u + 1} (sheavesOfSpace X 𝒳' : SSet.{u + 1}) :=
    isInfinityTopos_of_categoricalEquivalence (categoricalEquivalences.of_isIso eInt.inv) hTop_int
  let L_int : A ⟶ (sheavesOfSpace X 𝒳' : SSet.{u + 1}) := R_int ≫ eInt.inv
  have hL_int_adj : IsQuasicategoryLeftAdjoint L_int
      ((sheavesOfSpace X 𝒳').ι ≫ (ihom U).map (fullSubcategory (presheaves D) P).ι) := by
    have h1 := isQuasicategoryLeftAdjoint_comp R_int eInt.inv
      (fullSubcategory A (localizationIntersection fam)).ι eInt.hom
      hR_int.adjunction (isQuasicategoryLeftAdjoint_of_iso eInt.symm)
    rwa [heInt_hom_ι] at h1
  have hL_int_lex : IsLeftExact L_int := hR_int.leftExact.comp (isLeftExact_of_isIso eInt.inv)
  let L_𝒳' : (ihom U).obj 𝒳' ⟶ (sheavesOfSpace X 𝒳' : SSet.{u + 1}) :=
    (ihom U).map (fullSubcategory (presheaves D) P).ι ≫ L_int
  have hL_𝒳'_lex : IsLeftExact L_𝒳' :=
    (FilteredDiagonalBaseChange.isLeftExact_ihom_map
      (isInfinityTopos_of_categoricalEquivalence heG_eq h𝒳).admitsFiniteColimits_op
      (isLeftExact_of_isQuasicategoryLeftAdjoint
        (isInfinityTopos_of_categoricalEquivalence heG_eq h𝒳).admitsFiniteColimits_op hAdj')).comp
      hL_int_lex
  let jP := (ihom U).map (fullSubcategory (presheaves D) P).ι
  have : Mono jP := mono_ihom_map U (fullSubcategory (presheaves D) P).ι
  let eRange : ((ihom U).obj 𝒳') ≅
      (fullSubcategory A (coefficientDiagramObjects U (presheaves D) P) : SSet.{u + 1}) :=
    asIso (Subcomplex.toRange jP) ≪≫
      Subcomplex.eqToIso (range_ihom_map_fullSubcategory_ι_eq U (presheaves D) P)
  have heRange_ι : eRange.hom ≫ (fullSubcategory A (coefficientDiagramObjects U (presheaves D) P)).ι =
      jP := by
    dsimp only [eRange, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, subcomplex_eqToIso_hom_ι', Subcomplex.toRange_ι]
  have hL_𝒳'_adj : IsQuasicategoryLeftAdjoint L_𝒳' (sheavesOfSpace X 𝒳').ι := by
    let : (fullSubcategory A (coefficientDiagramObjects U (presheaves D) P) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hRestr : IsQuasicategoryLeftAdjoint
        ((fullSubcategory A (coefficientDiagramObjects U (presheaves D) P)).ι ≫ L_int)
        ((sheavesOfSpace X 𝒳').ι ≫ eRange.hom) :=
      IsQuasicategoryLeftAdjoint.restrict (by rwa [Category.assoc, heRange_ι])
    have hComp := isQuasicategoryLeftAdjoint_comp eRange.hom
      ((fullSubcategory A (coefficientDiagramObjects U (presheaves D) P)).ι ≫ L_int)
      eRange.inv ((sheavesOfSpace X 𝒳').ι ≫ eRange.hom)
      (isQuasicategoryLeftAdjoint_of_iso eRange) hRestr
    have hL_eq : eRange.hom ≫ (fullSubcategory A (coefficientDiagramObjects U (presheaves D) P)).ι ≫
        L_int = L_𝒳' := by
      rw [← Category.assoc, heRange_ι]
    have hR_eq : ((sheavesOfSpace X 𝒳').ι ≫ eRange.hom) ≫ eRange.inv = (sheavesOfSpace X 𝒳').ι := by
      rw [Category.assoc, eRange.hom_inv_id, Category.comp_id]
    rwa [hL_eq, hR_eq] at hComp
  -- Step 5: Transfer along the equivalence `eG : 𝒳 ⟶ 𝒳'` to `Shv(X; 𝒳)`.
  obtain ⟨fShv, hfShv_ι, hfShv_eq⟩ := exists_sheavesOfSpace_equivalence_of_categoricalEquivalence X heG_eq
  obtain ⟨gShv, hgShv₁, hgShv₂⟩ := exists_homotopyInverse_of_catEquiv hfShv_eq
  have hTop_𝒳 : IsInfinityTopos.{u, u + 1} (sheavesOfSpace X 𝒳 : SSet.{u + 1}) :=
    isInfinityTopos_of_categoricalEquivalence
      (categoricalEquivalences_of_homotopyInverse' hgShv₂ hgShv₁) hTop_𝒳'
  obtain ⟨sG, hsG₁, hsG₂⟩ := exists_homotopyInverse_of_catEquiv heG_eq
  have hIhom_eG : SSet.categoricalEquivalences ((ihom U).map eG) := by
    have h1 : AreHomotopic ((ihom U).map eG ≫ (ihom U).map sG) (𝟙 _) := by
      rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact areHomotopic_ihom_map hsG₁
    have h2 : AreHomotopic ((ihom U).map sG ≫ (ihom U).map eG) (𝟙 _) := by
      rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact areHomotopic_ihom_map hsG₂
    exact categoricalEquivalences_of_homotopyInverse' h1 h2
  let L_𝒳 : (ihom U).obj 𝒳 ⟶ (sheavesOfSpace X 𝒳 : SSet.{u + 1}) :=
    (ihom U).map eG ≫ L_𝒳' ≫ gShv
  have hL_𝒳_lex : IsLeftExact L_𝒳 :=
    (isLeftExact_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hIhom_eG)).comp
      (hL_𝒳'_lex.comp (isLeftExact_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_of_homotopyInverse' hgShv₂ hgShv₁))))
  have hL_𝒳_adj : IsQuasicategoryLeftAdjoint L_𝒳 (sheavesOfSpace X 𝒳).ι := by
    have hAdj1 : IsQuasicategoryLeftAdjoint ((ihom U).map eG) ((ihom U).map sG) := by
      apply isQuasicategoryLeftAdjoint_of_areHomotopic_id
      · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact areHomotopic_ihom_map hsG₁
      · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact areHomotopic_ihom_map hsG₂
    have hAdj2 : IsQuasicategoryLeftAdjoint gShv fShv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id hgShv₂ hgShv₁
    have hComp := isQuasicategoryLeftAdjoint_comp ((ihom U).map eG) (L_𝒳' ≫ gShv)
      ((ihom U).map sG) (fShv ≫ (sheavesOfSpace X 𝒳').ι)
      hAdj1 (isQuasicategoryLeftAdjoint_comp L_𝒳' gShv (sheavesOfSpace X 𝒳').ι fShv hL_𝒳'_adj hAdj2)
    refine hComp.of_areHomotopic_right ?_
    rw [hfShv_ι, Category.assoc, ← Functor.map_comp]
    have h1 := (areHomotopic_ihom_map (I := U) hsG₁).comp_left (sheavesOfSpace X 𝒳).ι
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1
  exact ⟨hTop_𝒳, L_𝒳, hL_𝒳_adj, hL_𝒳_lex⟩

/-- **HTT Theorem 7.3.3.9 (first claim).**
For every small topological space `X` and every ∞-topos `𝒳`, `Shv(X; 𝒳)` is an ∞-topos. -/
theorem isInfinityTopos_sheavesOfSpace_with_topos
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    IsInfinityTopos.{u, u + 1} (sheavesOfSpace X 𝒳 : SSet.{u + 1}) :=
  (isInfinityTopos_and_exists_sheafification_sheavesOfSpace X h𝒳).1

/-- Existence of a left exact sheafification left adjoint `Fun(N(Opens X)ᵒᵖ, 𝒳) ⟶ Shv(X; 𝒳)`. -/
theorem exists_leftExact_leftAdjoint_sheavesOfSpace_ι
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    ∃ L : (ihom (nerve (Opens X)ᵒᵖ)).obj 𝒳 ⟶ (sheavesOfSpace X 𝒳 : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheavesOfSpace X 𝒳).ι ∧ IsLeftExact L :=
  (isInfinityTopos_and_exists_sheafification_sheavesOfSpace X h𝒳).2

/-- The inclusion `(sheavesOfSpace X 𝒳).ι : Shv(X; 𝒳) ⟶ Fun(N(Opens X)ᵒᵖ, 𝒳)` is a geometric
pushforward. -/
theorem isGeometricPushforward_sheavesOfSpace_ι
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    IsGeometricPushforward (sheavesOfSpace X 𝒳).ι :=
  exists_leftExact_leftAdjoint_sheavesOfSpace_ι X h𝒳

/-- Global sections `Γ = sheafEvaluation 𝒳 (⊤ : Opens X) : Shv(X; 𝒳) ⟶ 𝒳` is a geometric
pushforward. -/
theorem isGeometricPushforward_sheafGlobalSections
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    IsGeometricPushforward (sheafEvaluation 𝒳 (⊤ : Opens X)) := by
  have := h𝒳.quasicategory_ambient
  obtain ⟨L₁, hAdj₁, hLex₁⟩ := isGeometricPushforward_evalAtTop X h𝒳.admitsFiniteColimits_op
  obtain ⟨L₂, hAdj₂, hLex₂⟩ := isGeometricPushforward_sheavesOfSpace_ι X h𝒳
  exact ⟨L₁ ≫ L₂, isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj₁ hAdj₂, hLex₁.comp hLex₂⟩

/-- Global sections `Γ : Shv(X; 𝒳) ⟶ 𝒳` packaged as a `GeometricMorphism`. -/
def sheafGlobalSectionsGeometricMorphism
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace X 𝒳 : SSet.{u + 1}) 𝒳 :=
  let h := isGeometricPushforward_sheafGlobalSections X h𝒳
  ⟨isInfinityTopos_sheavesOfSpace_with_topos X h𝒳, h𝒳, sheafEvaluation 𝒳 (⊤ : Opens X),
    h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- Postcomposition on sheaves induced by a right adjoint `f : A ⟶ B` between quasicategories
(in particular any geometric pushforward `π_* : 𝒳 ⟶ spaces.{u}`). -/
def sheavesPostcomp (X : Type (u + 1)) [TopologicalSpace X] {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (hf : ∃ L : B ⟶ A, IsQuasicategoryLeftAdjoint L f) :
    (sheavesOfSpace X A : SSet.{u + 1}) ⟶ (sheavesOfSpace X B : SSet.{u + 1}) :=
  Subcomplex.lift ((sheavesOfSpace X A).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map f) (by
    let U := nerve (Opens X)ᵒᵖ
    obtain ⟨L, hAdj⟩ := hf
    have hPres := preservesCoveringSieveLimits_of_rightAdjoint X hAdj
    apply range_le_fullSubcategory_of_vertices (sheafObjects X B) _
    intro v
    let F : U ⟶ A := (functionSpaceVertexEquiv U A).symm v.val
    have hv : v.val = functionSpaceVertexEquiv U A F := (Equiv.apply_symm_apply _ v.val).symm
    have hF : IsSheaf F := (mem_sheavesOfSpace_vertex F).1 (hv ▸ v.property)
    change sheafObjects X B (HomotopyCategory.mk (((ihom U).map f).app (op ⦋0⦌) v.val))
    rw [hv, SSet.functionSpaceVertexEquiv_post]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((mem_sheavesOfSpace_vertex (F ≫ f)).2 (isSheaf_comp_of_preservesDiagram (hPres F) hF)))

@[reassoc (attr := simp)]
theorem sheavesPostcomp_ι (X : Type (u + 1)) [TopologicalSpace X] {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (hf : ∃ L : B ⟶ A, IsQuasicategoryLeftAdjoint L f) :
    sheavesPostcomp X f hf ≫ (sheavesOfSpace X B).ι =
      (sheavesOfSpace X A).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map f :=
  Subcomplex.lift_ι _ _

/-- Postcomposition on sheaves induced by a geometric pushforward `f : A ⟶ B` between ∞-topoi is
a geometric pushforward. -/
theorem isGeometricPushforward_sheavesPostcomp
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {A B : SSet.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A) (hB : IsInfinityTopos.{u, u + 1} B)
    {f : A ⟶ B} (hf : IsGeometricPushforward f) :
    have := hA.quasicategory_ambient
    have := hB.quasicategory_ambient
    IsGeometricPushforward (sheavesPostcomp X f ⟨hf.choose, hf.choose_spec.1⟩) := by
  have := hA.quasicategory_ambient
  have := hB.quasicategory_ambient
  let U := nerve (Opens X)ᵒᵖ
  let : ((ihom U).obj A).Quasicategory := functorSimplicialSet_quasicategory U A
  let : ((ihom U).obj B).Quasicategory := functorSimplicialSet_quasicategory U B
  let : (sheavesOfSpace X A : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X B : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let fL := hf.choose
  have hfAdj : IsQuasicategoryLeftAdjoint fL f := hf.choose_spec.1
  have hfLex : IsLeftExact fL := hf.choose_spec.2
  obtain ⟨L_A, hAdj_A, hLex_A⟩ := isGeometricPushforward_sheavesOfSpace_ι X hA
  obtain ⟨L_B, hAdj_B, _⟩ := isGeometricPushforward_sheavesOfSpace_ι X hB
  have hAdj_comp : IsQuasicategoryLeftAdjoint
      ((ihom U).map fL ≫ L_A)
      (sheavesPostcomp X f ⟨fL, hfAdj⟩ ≫ (sheavesOfSpace X B).ι) := by
    rw [sheavesPostcomp_ι]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _
      (FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hfAdj U) hAdj_A
  have hAdj_restr : IsQuasicategoryLeftAdjoint
      ((sheavesOfSpace X B).ι ≫ (ihom U).map fL ≫ L_A)
      (sheavesPostcomp X f ⟨fL, hfAdj⟩) :=
    hAdj_comp.restrict
  have hιB_lex : IsLeftExact (sheavesOfSpace X B).ι :=
    isLeftExact_of_isQuasicategoryLeftAdjoint
      (admitsFiniteColimits_op_sheavesOfSpace X hB.admitsFiniteColimits_op) hAdj_B
  have hLex : IsLeftExact ((sheavesOfSpace X B).ι ≫ (ihom U).map fL ≫ L_A) :=
    hιB_lex.comp ((FilteredDiagonalBaseChange.isLeftExact_ihom_map hB.admitsFiniteColimits_op hfLex).comp hLex_A)
  exact ⟨_, hAdj_restr, hLex⟩

/-- Postcomposition `π_* : Shv(X; 𝒳) ⟶ Shv(X)` packaged as a `GeometricMorphism`. -/
def sheavesPostcompGeometricMorphism
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace X 𝒳 : SSet.{u + 1})
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  have := h𝒳.quasicategory_ambient
  let h := isGeometricPushforward_sheavesPostcomp X h𝒳 isInfinityTopos_spaces.{u} hπR
  ⟨isInfinityTopos_sheavesOfSpace_with_topos X h𝒳,
    isInfinityTopos_sheavesOfSpace X,
    sheavesPostcomp X πR ⟨hπR.choose, hπR.choose_spec.1⟩,
    h.choose, h.choose_spec.1, h.choose_spec.2⟩

end ToposStructure

/-! ### Section 3: Product universal property on `Fun_*` (HTT Theorem 7.3.3.9) -/

section ProductComparison

/-- **The comparison functor of HTT Theorem 7.3.3.9.**
Composition with global sections `Γ : Shv(X; 𝒳) ⟶ 𝒳` and postcomposition
`π_* : Shv(X; 𝒳) ⟶ Shv(X)` defines
`Fun_*(𝒴, Shv(X; 𝒳)) ⟶ Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Shv(X))`. -/
def sheafToposProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    (𝒴 : SSet.{u + 1}) :
    (geometricMorphisms 𝒴 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  have := h𝒳.quasicategory_ambient
  lift
    (geometricPushforwardPostcomposition (sheafEvaluation 𝒳 (⊤ : Opens X))
      (isGeometricPushforward_sheafGlobalSections X h𝒳) 𝒴)
    (geometricPushforwardPostcomposition
      (sheavesPostcomp X πR ⟨hπR.choose, hπR.choose_spec.1⟩)
      (isGeometricPushforward_sheavesPostcomp X h𝒳 isInfinityTopos_spaces.{u} hπR) 𝒴)

/-- On vertices, `sheafToposProductComparison` is `f_* ↦ (Γ ∘ f_*, π_* ∘ f_*)`. -/
theorem sheafToposProductComparison_vertex
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    {𝒴 : SSet.{u + 1}}
    (f : (geometricMorphisms 𝒴 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌) :
    have := h𝒳.quasicategory_ambient
    geometricVertexFunctor ((sheafToposProductComparison X h𝒳 hπR 𝒴).app (op ⦋0⦌) f).1 =
        geometricVertexFunctor f ≫ sheafEvaluation 𝒳 (⊤ : Opens X) ∧
      geometricVertexFunctor ((sheafToposProductComparison X h𝒳 hπR 𝒴).app (op ⦋0⦌) f).2 =
        geometricVertexFunctor f ≫ sheavesPostcomp X πR ⟨hπR.choose, hπR.choose_spec.1⟩ := by
  have := h𝒳.quasicategory_ambient
  exact ⟨geometricPushforwardPostcomposition_vertex _ _ f,
    geometricPushforwardPostcomposition_vertex _ _ f⟩

private theorem isGeometricPushforward_ihom_map_opens (X : Type (u + 1)) [TopologicalSpace X]
    {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] (hB : AdmitsFiniteColimits B.op)
    {f : A ⟶ B} (hf : IsGeometricPushforward f) :
    IsGeometricPushforward ((ihom (nerve (Opens X)ᵒᵖ)).map f) :=
  ⟨(ihom (nerve (Opens X)ᵒᵖ)).map hf.choose,
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hf.choose_spec.1 _,
    FilteredDiagonalBaseChange.isLeftExact_ihom_map hB hf.choose_spec.2⟩

/-- Ambient presheaf-on-space comparison functor
`Fun_*(𝒴, Fun(N(Opens X)ᵒᵖ, 𝒳)) ⟶ Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Fun(N(Opens X)ᵒᵖ, spaces))`. -/
private def presheafOnSpaceProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    (𝒴 : SSet.{u + 1}) :
    (geometricMorphisms 𝒴 ((ihom (nerve (Opens X)ᵒᵖ)).obj 𝒳) : SSet.{u + 1}) ⟶
      (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) : SSet.{u + 1}) :=
  have := h𝒳.quasicategory_ambient
  lift
    (geometricPushforwardPostcomposition
      (evalAtVertex (topOpenVertex X) 𝒳)
      (isGeometricPushforward_evalAtTop X h𝒳.admitsFiniteColimits_op) 𝒴)
    (geometricPushforwardPostcomposition
      ((ihom (nerve (Opens X)ᵒᵖ)).map πR)
      (isGeometricPushforward_ihom_map_opens X isInfinityTopos_spaces.{u}.admitsFiniteColimits_op hπR) 𝒴)

/-- By HTT Lemma 7.3.3.8 (transported along `presheavesOnSpaceIso`),
`presheafOnSpaceProductComparison` is a categorical equivalence. -/
private theorem categoricalEquivalences_presheafOnSpaceProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 𝒴 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    SSet.categoricalEquivalences (presheafOnSpaceProductComparison X h𝒳 hπR 𝒴) := by
  have := h𝒳.quasicategory_ambient
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj 𝒳).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheavesWith.{u + 1, u} 𝒳 (opensNerve X)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (presheaves (opensNerve X)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let eL := geometricPushforwardPostcompositionIso (Y := 𝒴) (presheavesOnSpaceIso X 𝒳)
  let eSpace : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) ≅ presheaves (opensNerve X) :=
    presheavesOnSpaceIso X spaces.{u}
  let eR : ((geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) : SSet.{u + 1})) ≅
      ((geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 (presheaves (opensNerve X)) : SSet.{u + 1})) :=
    Iso.refl (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗ᵢ
      geometricPushforwardPostcompositionIso (Y := 𝒴) eSpace
  have hSq : presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 ≫ eR.hom =
      eL.hom ≫ presheafToposProductComparison (opensNerve X) (isFinal_opensNerveTop X) h𝒳 hπR 𝒴 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      change presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 ≫
          (𝟙 _ ⊗ₘ (geometricPushforwardPostcompositionIso (Y := 𝒴) eSpace).hom) ≫ fst _ _ =
        eL.hom ≫ presheafToposProductComparison (opensNerve X) (isFinal_opensNerveTop X) h𝒳 hπR 𝒴 ≫ fst _ _
      rw [tensorHom_fst, Category.comp_id, presheafOnSpaceProductComparison, lift_fst,
        presheafToposProductComparison, lift_fst]
      apply (cancel_mono (geometricMorphisms 𝒴 𝒳).ι).1
      dsimp only [eL, geometricPushforwardPostcompositionIso]
      rw [geometricPushforwardPostcomposition_ι, Category.assoc,
        geometricPushforwardPostcomposition_ι, ← Category.assoc,
        geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
        presheavesOnSpaceIso_hom_evalAtFinal]
    · rw [Category.assoc, Category.assoc]
      change presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 ≫
          (𝟙 _ ⊗ₘ (geometricPushforwardPostcompositionIso (Y := 𝒴) eSpace).hom) ≫ snd _ _ =
        eL.hom ≫ presheafToposProductComparison (opensNerve X) (isFinal_opensNerveTop X) h𝒳 hπR 𝒴 ≫ snd _ _
      rw [tensorHom_snd, presheafOnSpaceProductComparison, lift_snd_assoc,
        presheafToposProductComparison, lift_snd]
      have hCompEq : (ihom (nerve (Opens X)ᵒᵖ)).map πR ≫ eSpace.hom =
          (presheavesOnSpaceIso X 𝒳).hom ≫ presheavesPostcomp (opensNerve X) πR :=
        (presheavesOnSpaceIso_hom_map X πR).symm
      apply (cancel_mono (geometricMorphisms 𝒴 (presheaves (opensNerve X))).ι).1
      dsimp only [eL, geometricPushforwardPostcompositionIso]
      rw [Category.assoc, geometricPushforwardPostcomposition_ι,
        ← Category.assoc, geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
        Category.assoc, geometricPushforwardPostcomposition_ι,
        ← Category.assoc, geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
        hCompEq]
  have hMain := categoricalEquivalences_presheafToposProductComparison
    (admitsFiniteColimits_op_opensNerve X) (isFinal_opensNerveTop X) h𝒳 h𝒴 hπR
  have hRHS : SSet.categoricalEquivalences (presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 ≫ eR.hom) := by
    rw [hSq]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eL.hom) hMain
  have hInv : SSet.categoricalEquivalences
      ((presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 ≫ eR.hom) ≫ eR.inv) :=
    categoricalEquivalences.comp_mem _ _ hRHS (categoricalEquivalences.of_isIso eR.inv)
  rwa [Category.assoc, eR.hom_inv_id, Category.comp_id] at hInv

/-- For `𝒳 = presheaves D` (`D` admitting finite limits with final object `d₀`), the sheaf product
comparison functor for `evalAtFinal D d₀ spaces.{u}` is a categorical equivalence (via
`presheafSheafCurryingIso` and HTT Lemma 7.3.3.8 applied to `D` and `Shv(X)`). -/
private theorem categoricalEquivalences_sheafToposProductComparison_presheaves
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {D : SSet.{u}} [D.Quasicategory] (hD : AdmitsFiniteColimits D.op)
    {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {𝒴 : SSet.{u + 1}} (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴) :
    SSet.categoricalEquivalences
      (sheafToposProductComparison X
        (isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D :
          IsInfinityTopos.{u, u + 1} (presheaves D))
        (isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op :
          IsGeometricPushforward (evalAtFinal D d₀ spaces.{u} : presheaves D ⟶ spaces.{u}))
        𝒴) := by
  have hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  have hShvX_topos : IsInfinityTopos.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    isInfinityTopos_sheavesOfSpace X
  have hSmall : ∀ (V : Opens X) (S : Set (Opens X)), IsCoveringSieve V S →
      FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ S) V)ᵒᵖ) :=
    fun V S _ ↦ small_nerve_posetSubBelow_of_small V S
  let cur : (sheavesOfSpace X (presheaves D) : SSet.{u + 1}) ≅
      presheavesWith.{u + 1, u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) D :=
    presheafSheafCurryingIso hSmall D
  let : (sheavesOfSpace X (presheaves D) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (presheavesWith.{u + 1, u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let evD : presheaves D ⟶ spaces.{u} := evalAtFinal D d₀ spaces.{u}
  let hevD : IsGeometricPushforward evD :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  let hΓS := isGeometricPushforward_sheafGlobalSections X isInfinityTopos_spaces.{u}
  have hComp1 : cur.hom ≫ presheavesPostcomp D (sheafEvaluation spaces.{u} (⊤ : Opens X)) =
      sheafEvaluation (presheaves D) (⊤ : Opens X) :=
    sheafCurryingIso_hom_ihom_map_sheafEvaluation X _ spaces.{u}
      (admitsCoveringSieveLimits_spaces hSmall) (⊤ : Opens X)
  have hComp2 : cur.hom ≫ evalAtFinal D d₀ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) =
      sheavesPostcomp X evD ⟨hevD.choose, hevD.choose_spec.1⟩ := by
    apply (cancel_mono (sheavesOfSpace X spaces.{u}).ι).1
    rw [Category.assoc, sheavesPostcomp_ι]
    exact sheafCurryingIso_hom_evalAtVertex_ι X ((SSet.uliftFunctor.{u + 1, u}).obj D.op)
      spaces.{u} (admitsCoveringSieveLimits_spaces hSmall) (opLiftVertex d₀)
  let eL := geometricPushforwardPostcompositionIso (Y := 𝒴) cur
  let br := (β_ (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})
    (geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}))
  have hSq : sheafToposProductComparison X hPD_topos hevD 𝒴 =
      eL.hom ≫ presheafToposProductComparison D hd₀ hShvX_topos hΓS 𝒴 ≫ br.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [sheafToposProductComparison, lift_fst, Category.assoc, Category.assoc,
        braiding_hom_fst, presheafToposProductComparison, lift_snd]
      apply (cancel_mono (geometricMorphisms 𝒴 (presheaves D)).ι).1
      dsimp only [eL, geometricPushforwardPostcompositionIso]
      rw [geometricPushforwardPostcomposition_ι, Category.assoc,
        geometricPushforwardPostcomposition_ι, ← Category.assoc,
        geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp, hComp1]
    · rw [sheafToposProductComparison, lift_snd, Category.assoc, Category.assoc,
        braiding_hom_snd, presheafToposProductComparison, lift_fst]
      apply (cancel_mono (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι).1
      dsimp only [eL, geometricPushforwardPostcompositionIso]
      rw [geometricPushforwardPostcomposition_ι, Category.assoc,
        geometricPushforwardPostcomposition_ι, ← Category.assoc,
        geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp, hComp2]
  rw [hSq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eL.hom)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_presheafToposProductComparison hD hd₀ hShvX_topos h𝒴 hΓS)
      (categoricalEquivalences.of_isIso br.hom))

/-- The square comparing `Shv(X; 𝒳)` to `P(X; 𝒳)` commutes strictly. -/
private theorem sheafToposProductComparison_inclusion_sq
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    (𝒴 : SSet.{u + 1}) :
    sheafToposProductComparison X h𝒳 hπR 𝒴 ≫
        (𝟙 (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗ₘ
          geometricPushforwardPostcomposition (sheavesOfSpace X spaces.{u}).ι
            (isGeometricPushforward_sheavesOfSpace_ι X isInfinityTopos_spaces.{u}) 𝒴) =
      geometricPushforwardPostcomposition (sheavesOfSpace X 𝒳).ι
          (isGeometricPushforward_sheavesOfSpace_ι X h𝒳) 𝒴 ≫
        presheafOnSpaceProductComparison X h𝒳 hπR 𝒴 := by
  have := h𝒳.quasicategory_ambient
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, Category.comp_id, sheafToposProductComparison, lift_fst,
      Category.assoc, presheafOnSpaceProductComparison, lift_fst]
    apply (cancel_mono (geometricMorphisms 𝒴 𝒳).ι).1
    rw [geometricPushforwardPostcomposition_ι, Category.assoc,
      geometricPushforwardPostcomposition_ι, ← Category.assoc,
      geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp]
    rfl
  · rw [Category.assoc, tensorHom_snd, sheafToposProductComparison, lift_snd_assoc,
      Category.assoc, presheafOnSpaceProductComparison, lift_snd]
    apply (cancel_mono (geometricMorphisms 𝒴 ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u})).ι).1
    rw [Category.assoc, geometricPushforwardPostcomposition_ι,
      ← Category.assoc (geometricPushforwardPostcomposition _ _ 𝒴),
      geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
      Category.assoc, geometricPushforwardPostcomposition_ι,
      ← Category.assoc (geometricPushforwardPostcomposition _ _ 𝒴),
      geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp, sheavesPostcomp_ι]

/-- **HTT Theorem 7.3.3.9 (categorical equivalence on `Fun_*`).**
Let `X` be a small topological space, `𝒳` and `𝒴` ∞-topoi, and `π_* : 𝒳 ⟶ spaces.{u}` a geometric
morphism. Then composition with `Γ : Shv(X; 𝒳) ⟶ 𝒳` and `π_* : Shv(X; 𝒳) ⟶ Shv(X)` induces a
categorical equivalence `Fun_*(𝒴, Shv(X; 𝒳)) ⟶ Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Shv(X))`. -/
theorem categoricalEquivalences_sheafToposProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 𝒴 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    SSet.categoricalEquivalences (sheafToposProductComparison X h𝒳 hπR 𝒴) := by
  have := h𝒳.quasicategory_ambient
  have := h𝒴.quasicategory_ambient
  let U := nerve (Opens X)ᵒᵖ
  let : (sheavesOfSpace X 𝒳 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom U).obj 𝒳).Quasicategory := functorSimplicialSet_quasicategory U 𝒳
  let : ((ihom U).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory U spaces.{u}
  let : (geometricMorphisms 𝒴 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let : (geometricMorphisms 𝒴 ((ihom U).obj 𝒳) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  -- Step 1: Present `𝒳` as `L ⊣ G : 𝒳 ⟶ P(D)` with `D` admitting finite limits and final `d₀`.
  obtain ⟨_, hUniv, hDisj, hEff⟩ := SiteSheafUniversalProperty.giraud h𝒳
  have hPres : IsPresentableQuasicategory.{u, u + 1} 𝒳 :=
    InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos h𝒳
  obtain ⟨⟨D, hD_qcat, hD, L₀, G₀, hAdj₀, hG₀, hL₀, _⟩, _⟩ :=
    exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory hPres hUniv hDisj hEff
  let : D.Quasicategory := hD_qcat
  let eD : PresheafAmbient.presheaves.{u, 0} D ≅ presheaves D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)
  let : (PresheafAmbient.presheaves.{u, 0} D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let L : presheaves D ⟶ 𝒳 := eD.inv ≫ L₀
  let G : 𝒳 ⟶ presheaves D := G₀ ≫ eD.hom
  have hLG : IsQuasicategoryLeftAdjoint L G := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eD.symm) hAdj₀
    simpa only [L, G, Iso.symm_hom, Iso.symm_inv] using h
  have hG : SimplicialMap.IsFullyFaithful G :=
    SimplicialMap.IsFullyFaithful.comp hG₀
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eD.hom)).1
  have hL : IsLeftExact L := (isLeftExact_of_isIso eD.inv).comp hL₀
  obtain ⟨d₀, hd₀⟩ := exists_isFinal_of_admitsFiniteColimits_op hD
  -- Step 2: By HTT Prop 6.3.4.1, replace `πR` up to homotopy by `πR' = G ≫ evalAtFinal D d₀ S`.
  let evD : presheaves D ⟶ spaces.{u} := evalAtFinal D d₀ spaces.{u}
  have hevD : IsGeometricPushforward evD :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  let πR' : 𝒳 ⟶ spaces.{u} := G ≫ evD
  have hπR' : IsGeometricPushforward πR' := by
    obtain ⟨gL, hgAdj, hgLex⟩ := hevD
    exact ⟨gL ≫ L, isQuasicategoryLeftAdjoint_comp _ _ _ _ hgAdj hLG, hgLex.comp hL⟩
  have hπHom : AreHomotopic πR πR' := by
    obtain ⟨pL, hpAdj, hpLex⟩ := hπR
    obtain ⟨pL', hpAdj', hpLex'⟩ := hπR'
    exact areHomotopic_pushforward_to_spaces
      ⟨h𝒳, isInfinityTopos_spaces.{u}, πR, pL, hpAdj, hpLex⟩
      ⟨h𝒳, isInfinityTopos_spaces.{u}, πR', pL', hpAdj', hpLex'⟩
  have hShvPostHom : AreHomotopic
      (sheavesPostcomp X πR ⟨hπR.choose, hπR.choose_spec.1⟩)
      (sheavesPostcomp X πR' ⟨hπR'.choose, hπR'.choose_spec.1⟩) := by
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
      (A := sheavesOfSpace X spaces.{u}) ⟨_, rfl⟩ ?_
    rw [sheavesPostcomp_ι, sheavesPostcomp_ι]
    exact (areHomotopic_ihom_map (I := U) hπHom).comp_left _
  have hCompHom : AreHomotopic
      (sheafToposProductComparison X h𝒳 hπR 𝒴)
      (sheafToposProductComparison X h𝒳 hπR' 𝒴) :=
    AreHomotopic.lift (AreHomotopic.refl _)
      (areHomotopic_geometricPushforwardPostcomposition _ _ hShvPostHom)
  rw [categoricalEquivalences_iff_of_areHomotopic hCompHom]
  -- Step 3: Prove `sheafToposProductComparison X h𝒳 hπR' 𝒴` is fully faithful and essentially surjective.
  have hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  let : (sheavesOfSpace X (presheaves D) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : ((ihom U).obj (presheaves D)).Quasicategory := functorSimplicialSet_quasicategory U (presheaves D)
  let : (geometricMorphisms 𝒴 (sheavesOfSpace X (presheaves D) : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms 𝒴 ((ihom U).obj (presheaves D)) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let : ((geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}) ⊗
      (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let Φ := sheafToposProductComparison X h𝒳 hπR' 𝒴
  let Ψ := presheafOnSpaceProductComparison X h𝒳 hπR' 𝒴
  let vL := geometricPushforwardPostcomposition (sheavesOfSpace X 𝒳).ι
    (isGeometricPushforward_sheavesOfSpace_ι X h𝒳) 𝒴
  let vR := 𝟙 (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗ₘ
    geometricPushforwardPostcomposition (sheavesOfSpace X spaces.{u}).ι
      (isGeometricPushforward_sheavesOfSpace_ι X isInfinityTopos_spaces.{u}) 𝒴
  have hSq : Φ ≫ vR = vL ≫ Ψ := sheafToposProductComparison_inclusion_sq X h𝒳 hπR' 𝒴
  have hΨ_eq : SSet.categoricalEquivalences Ψ :=
    categoricalEquivalences_presheafOnSpaceProductComparison X h𝒳 h𝒴 hπR'
  have ⟨hΨ_ff, hΨ_ess⟩ := isFullyFaithful_and_essSurj_of_categoricalEquivalences hΨ_eq
  have hvL_ff : SimplicialMap.IsFullyFaithful vL :=
    isFullyFaithful_geometricPushforwardPostcomposition _ (isFullyFaithful_fullSubcategory_ι _)
  have hvR_ff : SimplicialMap.IsFullyFaithful vR :=
    isFullyFaithful_tensorHom
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (𝟙 _))).1
      (isFullyFaithful_geometricPushforwardPostcomposition _ (isFullyFaithful_fullSubcategory_ι _))
  have hΦ_ff : SimplicialMap.IsFullyFaithful Φ :=
    isFullyFaithful_of_comp_right hvR_ff (hSq.symm ▸ SimplicialMap.IsFullyFaithful.comp hvL_ff hΨ_ff)
  obtain ⟨hvR_ord⟩ := hvR_ff.ordinary
  -- Essential surjectivity of `Φ`:
  have hΦ_ess : (mapHomotopyCategory Φ).EssSurj := ⟨fun z ↦ by
    obtain ⟨h₀, ⟨ih₀⟩⟩ := hΨ_ess.mem_essImage ((mapHomotopyCategory vR).obj z)
    let hV := HomotopyCategory.objEquiv h₀
    let h : 𝒴 ⟶ (ihom U).obj 𝒳 := geometricVertexFunctor hV
    obtain ⟨hLeft, hhAdj, hhLex⟩ := (mem_geometricMorphisms_vertex hV.val).1 hV.property
    have hG_geom : IsGeometricPushforward G := ⟨L, hLG, hL⟩
    have hGU_geom : IsGeometricPushforward ((ihom U).map G) :=
      ⟨(ihom U).map L,
        FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG U,
        FilteredDiagonalBaseChange.isLeftExact_ihom_map hPD_topos.admitsFiniteColimits_op hL⟩
    let ΦD := sheafToposProductComparison X hPD_topos hevD 𝒴
    let ΨD := presheafOnSpaceProductComparison X hPD_topos hevD 𝒴
    let gMap : (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶
        (geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
      geometricPushforwardPostcomposition G hG_geom 𝒴 ⊗ₘ
        𝟙 (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})
    let gMapP : (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1}) ⟶
        (geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}) ⊗
        (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1}) :=
      geometricPushforwardPostcomposition G hG_geom 𝒴 ⊗ₘ
        𝟙 (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u}) : SSet.{u + 1})
    let vLD := geometricPushforwardPostcomposition (sheavesOfSpace X (presheaves D)).ι
      (isGeometricPushforward_sheavesOfSpace_ι X hPD_topos) 𝒴
    let vRD := 𝟙 (geometricMorphisms 𝒴 (presheaves D) : SSet.{u + 1}) ⊗ₘ
      geometricPushforwardPostcomposition (sheavesOfSpace X spaces.{u}).ι
        (isGeometricPushforward_sheavesOfSpace_ι X isInfinityTopos_spaces.{u}) 𝒴
    have hΦD_ess : (mapHomotopyCategory ΦD).EssSurj :=
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (f := ΦD) (categoricalEquivalences_sheafToposProductComparison_presheaves X hD hd₀ h𝒴)).2
    have hΨD_ff : SimplicialMap.IsFullyFaithful ΨD :=
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (f := ΨD) (categoricalEquivalences_presheafOnSpaceProductComparison X hPD_topos h𝒴 hevD)).1
    obtain ⟨hΨD_ord⟩ := hΨD_ff.ordinary
    obtain ⟨k₀, ⟨ik₀⟩⟩ := hΦD_ess.mem_essImage ((mapHomotopyCategory gMap).obj z)
    have hCommG : Ψ ≫ gMapP = geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴 ≫ ΨD := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [Ψ, ΨD, gMapP]
        rw [Category.assoc, tensorHom_fst, presheafOnSpaceProductComparison, lift_fst_assoc,
          Category.assoc, presheafOnSpaceProductComparison, lift_fst]
        apply (cancel_mono (geometricMorphisms 𝒴 (presheaves D)).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι,
          ← Category.assoc, geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
          Category.assoc, geometricPushforwardPostcomposition_ι,
          ← Category.assoc (geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴),
          geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
          ihom_map_comp_evalAtVertex]
      · dsimp only [Ψ, ΨD, gMapP]
        rw [Category.assoc, tensorHom_snd, Category.comp_id,
          presheafOnSpaceProductComparison, lift_snd, Category.assoc,
          presheafOnSpaceProductComparison, lift_snd]
        apply (cancel_mono (geometricMorphisms 𝒴 ((ihom U).obj spaces.{u})).ι).1
        rw [geometricPushforwardPostcomposition_ι, Category.assoc,
          geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp]
    have hCommVR : vR ≫ gMapP = gMap ≫ vRD := by
      dsimp only [vR, gMapP, gMap, vRD]
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
    have hSqD : ΦD ≫ vRD = vLD ≫ ΨD :=
      sheafToposProductComparison_inclusion_sq X hPD_topos hevD 𝒴
    have hΨD_iso : (mapHomotopyCategory ΨD).obj
          ((mapHomotopyCategory (geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴)).obj h₀) ≅
        (mapHomotopyCategory ΨD).obj ((mapHomotopyCategory vLD).obj k₀) :=
      eqToIso (by
        rw [← mapHomotopyCategory_comp_obj, ← hCommG, mapHomotopyCategory_comp_obj]) ≪≫
      (mapHomotopyCategory gMapP).mapIso ih₀ ≪≫
      eqToIso (by
        rw [← mapHomotopyCategory_comp_obj, hCommVR, mapHomotopyCategory_comp_obj]) ≪≫
      (mapHomotopyCategory vRD).mapIso ik₀.symm ≪≫
      eqToIso (by
        rw [← mapHomotopyCategory_comp_obj, hSqD, mapHomotopyCategory_comp_obj])
    have hPreIso : (mapHomotopyCategory (geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴)).obj h₀ ≅
        (mapHomotopyCategory vLD).obj k₀ :=
      hΨD_ord.preimageIso hΨD_iso
    have hRange_h : Subcomplex.range h ≤ sheavesOfSpace X 𝒳 := by
      apply range_le_fullSubcategory_of_vertices (sheafObjects X 𝒳) h
      intro y
      let evY := (geometricMorphisms 𝒴 ((ihom U).obj (presheaves D))).ι ≫
        evalAtVertex y ((ihom U).obj (presheaves D))
      let isoY := (mapHomotopyCategory evY).mapIso hPreIso
      have hLHS : (mapHomotopyCategory evY).obj
            ((mapHomotopyCategory (geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴)).obj h₀) =
          HomotopyCategory.mk (((ihom U).map G).app (op ⦋0⦌) (h.app (op ⦋0⦌) y)) := by
        rw [← mapHomotopyCategory_comp_obj]
        have h1 : geometricPushforwardPostcomposition ((ihom U).map G) hGU_geom 𝒴 ≫ evY =
            (geometricMorphisms 𝒴 ((ihom U).obj 𝒳)).ι ≫
              evalAtVertex y ((ihom U).obj 𝒳) ≫ (ihom U).map G := by
          dsimp only [evY]
          rw [← Category.assoc, geometricPushforwardPostcomposition_ι, Category.assoc,
            ihom_map_comp_evalAtVertex]
        rw [h1]
        have hh₀ : h₀ = HomotopyCategory.mk hV := by
          induction h₀ using HomotopyCategory.rec with
          | mk w => rfl
        rw [hh₀, mapHomotopyCategory_obj_mk]
        congr 1
        change ((ihom U).map G).app (op ⦋0⦌) ((evalAtVertex y ((ihom U).obj 𝒳)).app (op ⦋0⦌) hV.val) = _
        have hev : (evalAtVertex y ((ihom U).obj 𝒳)).app (op ⦋0⦌) hV.val = h.app (op ⦋0⦌) y := by
          have h1' := evalAtVertex_app_functionSpaceVertexEquiv h y
          have h2' : functionSpaceVertexEquiv 𝒴 ((ihom U).obj 𝒳) h = hV.val := by
            dsimp only [h, geometricVertexFunctor]
            rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
              Equiv.symm_apply_apply]
          rwa [h2'] at h1'
        rw [hev]
      let kV := HomotopyCategory.objEquiv k₀
      let k : 𝒴 ⟶ (sheavesOfSpace X (presheaves D) : SSet.{u + 1}) := geometricVertexFunctor kV
      have hRHS : (mapHomotopyCategory evY).obj ((mapHomotopyCategory vLD).obj k₀) =
          HomotopyCategory.mk ((sheavesOfSpace X (presheaves D)).ι.app (op ⦋0⦌) (k.app (op ⦋0⦌) y)) := by
        rw [← mapHomotopyCategory_comp_obj]
        have h1 : vLD ≫ evY = (geometricMorphisms 𝒴 (sheavesOfSpace X (presheaves D) : SSet.{u + 1})).ι ≫
            evalAtVertex y (sheavesOfSpace X (presheaves D) : SSet.{u + 1}) ≫
              (sheavesOfSpace X (presheaves D)).ι := by
          dsimp only [vLD, evY]
          rw [← Category.assoc, geometricPushforwardPostcomposition_ι, Category.assoc,
            ihom_map_comp_evalAtVertex]
        rw [h1]
        have hk₀ : k₀ = HomotopyCategory.mk kV := by
          induction k₀ using HomotopyCategory.rec with
          | mk w => rfl
        rw [hk₀, mapHomotopyCategory_obj_mk]
        congr 1
        change (sheavesOfSpace X (presheaves D)).ι.app (op ⦋0⦌)
          ((evalAtVertex y _).app (op ⦋0⦌) kV.val) = _
        have hev : (evalAtVertex y (sheavesOfSpace X (presheaves D) : SSet.{u + 1})).app (op ⦋0⦌) kV.val =
            k.app (op ⦋0⦌) y := by
          have h1' := evalAtVertex_app_functionSpaceVertexEquiv k y
          have h2' : functionSpaceVertexEquiv 𝒴 (sheavesOfSpace X (presheaves D) : SSet.{u + 1}) k =
              kV.val := by
            dsimp only [k, geometricVertexFunctor]
            rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
              Equiv.symm_apply_apply]
          rwa [h2'] at h1'
        rw [hev]
      have hIsoAtY : HomotopyCategory.mk (((ihom U).map G).app (op ⦋0⦌) (h.app (op ⦋0⦌) y)) ≅
          HomotopyCategory.mk ((sheavesOfSpace X (presheaves D)).ι.app (op ⦋0⦌) (k.app (op ⦋0⦌) y)) :=
        eqToIso hLHS.symm ≪≫ isoY ≪≫ eqToIso hRHS
      have hKySheaf : sheafObjects X (presheaves D)
          (HomotopyCategory.mk ((sheavesOfSpace X (presheaves D)).ι.app (op ⦋0⦌) (k.app (op ⦋0⦌) y))) :=
        (mem_fullSubcategory_obj_zero _ _).1 (k.app (op ⦋0⦌) y).property
      have hHyGSheaf : sheafObjects X (presheaves D)
          (HomotopyCategory.mk (((ihom U).map G).app (op ⦋0⦌) (h.app (op ⦋0⦌) y))) := by
        rw [sheafObjects_eq_latticeSheafObjects] at hKySheaf ⊢
        exact coneLimitObjects_of_iso _ hIsoAtY.symm hKySheaf
      let Fy : U ⟶ 𝒳 := (functionSpaceVertexEquiv U 𝒳).symm (h.app (op ⦋0⦌) y)
      have hFyEq : h.app (op ⦋0⦌) y = functionSpaceVertexEquiv U 𝒳 Fy :=
        (Equiv.apply_symm_apply _ _).symm
      have hFyG : IsSheaf (Fy ≫ G) := by
        rw [hFyEq, SSet.functionSpaceVertexEquiv_post] at hHyGSheaf
        exact (mem_sheavesOfSpace_vertex (Fy ≫ G)).1
          ((mem_fullSubcategory_obj_zero _ _).2 hHyGSheaf)
      have hFy : IsSheaf Fy := isSheaf_of_comp_fullyFaithful hG hFyG
      rw [hFyEq]
      exact (mem_fullSubcategory_obj_zero _ _).1 ((mem_sheavesOfSpace_vertex Fy).2 hFy)
    let h' : 𝒴 ⟶ (sheavesOfSpace X 𝒳 : SSet.{u + 1}) := Subcomplex.lift h hRange_h
    have hh'_ι : h' ≫ (sheavesOfSpace X 𝒳).ι = h := Subcomplex.lift_ι _ _
    obtain ⟨L_𝒳, hAdj_𝒳, _⟩ := isGeometricPushforward_sheavesOfSpace_ι X h𝒳
    have hhAdj' : IsQuasicategoryLeftAdjoint hLeft (h' ≫ (sheavesOfSpace X 𝒳).ι) := by
      rw [hh'_ι]; exact hhAdj
    have hh'_geom : IsGeometricPushforward h' :=
      ⟨(sheavesOfSpace X 𝒳).ι ≫ hLeft,
        hhAdj'.restrict,
        (isLeftExact_of_isQuasicategoryLeftAdjoint
          (admitsFiniteColimits_op_sheavesOfSpace X h𝒳.admitsFiniteColimits_op) hAdj_𝒳).comp hhLex⟩
    let h'V := geometricPushforwardVertex h' hh'_geom
    have hvL_eq : vL.app (op ⦋0⦌) h'V = hV := by
      apply Subtype.ext
      change ((ihom 𝒴).map (sheavesOfSpace X 𝒳).ι).app (op ⦋0⦌) (functionSpaceVertexEquiv 𝒴 _ h') = _
      rw [SSet.functionSpaceVertexEquiv_post, hh'_ι]
      dsimp only [h, geometricVertexFunctor]
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.symm_apply_apply]
    have hImgIso : (mapHomotopyCategory vR).obj
          ((mapHomotopyCategory Φ).obj (HomotopyCategory.mk h'V)) ≅
        (mapHomotopyCategory vR).obj z :=
      eqToIso (by
        rw [← mapHomotopyCategory_comp_obj, hSq, mapHomotopyCategory_comp_obj,
          mapHomotopyCategory_obj_mk, hvL_eq]
        induction h₀ using HomotopyCategory.rec with
        | mk w => rfl) ≪≫ ih₀
    exact ⟨HomotopyCategory.mk h'V, ⟨hvR_ord.preimageIso hImgIso⟩⟩⟩
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  exact ⟨hΦ_ess,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap Φ).1 hΦ_ff⟩

/-- **HTT Theorem 7.3.3.9 (mapping spaces / `RTop` product).**
On the largest Kan complexes, which compute mapping spaces in `RTop`, the comparison functor
induces a simplicial homotopy equivalence
`Map(𝒴, Shv(X; 𝒳)) ≃ (Fun_*(𝒴, 𝒳) × Fun_*(𝒴, Shv(X)))^≃`. -/
theorem hasSimplicialHomotopyInverse_equivalenceCoreMap_sheafToposProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 𝒴 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    HasSimplicialHomotopyInverse
      (equivalenceCoreMap (sheafToposProductComparison X h𝒳 hπR 𝒴)) := by
  have := h𝒳.quasicategory_ambient
  have := h𝒴.quasicategory_ambient
  let : (sheavesOfSpace X 𝒳 : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (geometricMorphisms 𝒴 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let GX := (geometricMorphisms 𝒴 𝒳 : SSet.{u + 1})
  let GS := (geometricMorphisms 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})
  let : GX.Quasicategory := geometricMorphisms_quasicategory _ _
  let : GS.Quasicategory := geometricMorphisms_quasicategory _ _
  let : (GX ⊗ GS).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    (categoricalEquivalences_sheafToposProductComparison X h𝒳 h𝒴 hπR)

/-- **HTT Theorem 7.3.3.9 for `funGeometricMorphisms`.**
The same categorical equivalence stated directly on `funGeometricMorphisms.{u, u + 1}`, the
`Fun_*(𝒴, -)` subcomplexes of HTT Definition 6.3.1.10. -/
def funGeometricMorphismsSheafProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 𝒴 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    (funGeometricMorphisms.{u, u + 1} 𝒴 (sheavesOfSpace X 𝒳 : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (funGeometricMorphisms.{u, u + 1} 𝒴 𝒳 : SSet.{u + 1}) ⊗
        (funGeometricMorphisms.{u, u + 1} 𝒴 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  (funGeometricMorphismsIsoClosedComplement h𝒴
      (isInfinityTopos_sheavesOfSpace_with_topos X h𝒳)).hom ≫
    sheafToposProductComparison X h𝒳 hπR 𝒴 ≫
    ((funGeometricMorphismsIsoClosedComplement h𝒴 h𝒳).inv ⊗ₘ
      (funGeometricMorphismsIsoClosedComplement h𝒴 (isInfinityTopos_sheavesOfSpace X)).inv)

theorem categoricalEquivalences_funGeometricMorphismsSheafProductComparison
    (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    {𝒳 𝒴 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    (h𝒴 : IsInfinityTopos.{u, u + 1} 𝒴)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR) :
    SSet.categoricalEquivalences
      (funGeometricMorphismsSheafProductComparison X h𝒳 h𝒴 hπR) := by
  unfold funGeometricMorphismsSheafProductComparison
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_sheafToposProductComparison X h𝒳 h𝒴 hπR)
      (SSet.categoricalEquivalences.of_isIso _))

end ProductComparison

end

end HigherToposTheory.SheafToposProducts
