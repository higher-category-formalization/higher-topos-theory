module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GerbeDeloopingReduction

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.CategoricalInverses
import all HigherToposTheory.Chapter6.LocalicTopoi

/-!
# Geometric morphisms with fully faithful inverse image into a localic ∞-topos

[HTT Corollary 6.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656): let
`f : X → Y` be a geometric morphism of ∞-topoi such that `f^*` is fully faithful and essentially
surjective on `1`-truncated objects, and such that `X` is `n`-localic. Then `f` is an equivalence
of ∞-topoi.

The printed proof combines Proposition 6.3.6.6 (`f^*` is then essentially surjective on
`k`-truncated objects for every `k`) with the definition of `n`-localic ∞-topoi. We prove the second
step unconditionally (`GeometricMorphism.categoricalEquivalences_of_isLocalic_of_essSurj`): if `f^*`
is fully faithful and essentially surjective on `(n-1)`-truncated objects and `X` is `n`-localic,
then `f^*` and `f_*` are categorical equivalences. The argument is the following.

1. The restriction `τ≤n-1 f^* : τ≤n-1 Y ⟶ τ≤n-1 X` is fully faithful and essentially surjective,
   so it is an equivalence. Its homotopy inverse is homotopic to `τ≤n-1 f_*`, because
   `f^* ≫ f_*` is homotopic to the identity.
2. Since `X` is `n`-localic, restriction `Fun_*(Y, X) ⟶ Fun_*(τ≤n-1 Y, τ≤n-1 X)` is essentially
   surjective: there is a geometric pushforward `h : Y ⟶ X` with `τ≤n-1 h` homotopic to
   `τ≤n-1 f^*`.
3. Then `τ≤n-1 (f_* ≫ h)` is homotopic to the identity. Restriction
   `Fun_*(X, X) ⟶ Fun_*(τ≤n-1 X, τ≤n-1 X)` is fully faithful, so `f_* ≫ h` is homotopic to the
   identity of `X`.
4. So `f_*` has the left homotopy inverse `h` and the right homotopy inverse `f^*`; hence `f^*` is
   homotopic to `h` and is a two-sided homotopy inverse of `f_*`.

Proposition 6.3.6.6 is not proved in the Book. Its exact statement is
`TruncatedEssentialSurjectivity`, and Corollary 6.3.6.7 is
`GeometricMorphism.categoricalEquivalences_of_isLocalic`, with that statement as a hypothesis.
The Book proves Proposition 6.3.6.6 relative to the gerbe-delooping boundary `HasGerbeDelooping X`
(`GeometricMorphism.essSurj_truncated_of_hasGerbeDelooping`, for `X` in `SSet.{u + 1}`), so
Corollary 6.3.6.7 also holds relative to that boundary alone
(`GeometricMorphism.categoricalEquivalences_of_isLocalic_of_hasGerbeDelooping`).
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem exists_homotopyCategory_mk_eq {A : SSet.{w}} (x : A.HomotopyCategory) :
    ∃ a : A _⦋0⦌, HomotopyCategory.mk a = x :=
  ⟨_, HomotopyCategory.objEquiv.symm_apply_apply x⟩

/-- Two geometric pushforwards are isomorphic as vertices of `Fun_*(A, B)` if and only if they are
homotopic: `Fun_*(A, B)` is a full subcategory of `Fun(A, B)`. -/
theorem nonempty_iso_geometricVertex_iff {A B : SSet.{w}} [B.Quasicategory] {f g : A ⟶ B}
    (hf : IsGeometricPushforward f) (hg : IsGeometricPushforward g) :
    Nonempty (HomotopyCategory.mk (geometricVertex f hf) ≅
      HomotopyCategory.mk (geometricVertex g hg)) ↔ AreHomotopic f g := by
  let : ((ihom A).obj B).Quasicategory := quasicategory_ihom A B
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := (ihom A).obj B) fun x ↦
    IsGeometricPushforward ((functionSpaceVertexEquiv A B).symm
      (HomotopyCategory.objEquiv x))).ordinary
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨fun ⟨e⟩ ↦ ⟨(mapHomotopyCategory (geometricMorphisms A B).ι).mapIso e⟩,
    fun ⟨e⟩ ↦ ⟨ff.preimageIso e⟩⟩

section

variable {X Y : SSet.{max (u + 1) v}}

/-- **The localic step of HTT Corollary 6.3.6.7.** Let `f : X → Y` be a geometric morphism of
∞-topoi whose inverse image `f^*` is fully faithful and essentially surjective on
`(n-1)`-truncated objects, and let `X` be `n`-localic. Then `f^*` and `f_*` are categorical
equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocalic_of_essSurj
    (f : GeometricMorphism.{u, v} X Y) {n : ℕ} (hX : IsLocalic.{u, v} n X)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  obtain ⟨hX', hR⟩ := hX
  have : Y.Quasicategory := f.leftExact.1
  have : X.Quasicategory := f.leftExact.2.1
  have hYop := f.targetTopos.admitsFiniteColimits_op
  have hXop := hX'.admitsFiniteColimits_op
  have hgG : IsGeometricPushforward f.pushforward := ⟨f.inverseImage, f.adjunction, f.leftExact⟩
  have hunit : AreHomotopic (f.inverseImage ≫ f.pushforward) (𝟙 Y) :=
    f.adjunction.areHomotopic_id_of_isFullyFaithful hFF
  have hFt : ∀ y : Y _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) y →
      IsTruncatedObject ((n : ℤ) - 1) (f.inverseImage.app (op ⦋0⦌) y) := fun y hy ↦
    f.leftExact.isTruncatedObject_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hYop K p) _ hy
  have hgt := hgG.isTruncatedObject_map hXop ((n : ℤ) - 1)
  let : (truncatedObjects ((n : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet).Quasicategory := fullSubcategory_quasicategory _
  let Fk := truncatedObjectsMap f.inverseImage ((n : ℤ) - 1) hFt
  let gk := truncatedObjectsMap f.pushforward ((n : ℤ) - 1) hgt
  have hFkι : Fk ≫ (truncatedObjects ((n : ℤ) - 1) X).ι =
      (truncatedObjects ((n : ℤ) - 1) Y).ι ≫ f.inverseImage := truncatedObjectsMap_ι _ _ _
  have hgkι : gk ≫ (truncatedObjects ((n : ℤ) - 1) Y).ι =
      (truncatedObjects ((n : ℤ) - 1) X).ι ≫ f.pushforward := truncatedObjectsMap_ι _ _ _
  -- Step 1: `τ≤n-1 f^*` is an equivalence, with homotopy inverse `τ≤n-1 f_*`.
  have hFkFF : SimplicialMap.IsFullyFaithful Fk :=
    isFullyFaithful_restrict_fullSubcategories hFF hFkι
  have hFkES : (mapHomotopyCategory Fk).EssSurj := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_homotopyCategory_mk_eq x
    obtain ⟨y, ⟨a⟩⟩ := hEss x.val (isTruncatedObject_val x)
    obtain ⟨y, rfl⟩ := exists_homotopyCategory_mk_eq y
    obtain ⟨e⟩ := hunit.nonempty_mapHomotopyCategory_iso
    obtain ⟨ffX⟩ := (isFullyFaithful_fullSubcategory_ι
      (truncatedObjectProperty ((n : ℤ) - 1) X)).ordinary
    let y' : (truncatedObjects ((n : ℤ) - 1) Y : SSet) _⦋0⦌ :=
      ⟨f.pushforward.app (op ⦋0⦌) x.val,
        (mem_fullSubcategory_obj_zero _ _).2 (hgt _ (isTruncatedObject_val x))⟩
    have hv : (Fk ≫ (truncatedObjects ((n : ℤ) - 1) X).ι).app (op ⦋0⦌) y' =
        f.inverseImage.app (op ⦋0⦌) (f.pushforward.app (op ⦋0⦌) x.val) := by
      rw [hFkι]; rfl
    refine ⟨HomotopyCategory.mk y',
      ⟨ffX.preimageIso (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫ ?_)⟩⟩
    exact (mapHomotopyCategory f.inverseImage).mapIso
        ((mapHomotopyCategory f.pushforward).mapIso a.symm) ≪≫
      (mapHomotopyCategory f.inverseImage).mapIso (e.app (HomotopyCategory.mk y)) ≪≫ a
  have hFkEq : categoricalEquivalences Fk := categoricalEquivalences_of_isFullyFaithful hFkFF hFkES
  obtain ⟨s, -, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse Fk).1 hFkEq
  have hs₂' : AreHomotopic (s ≫ Fk) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hunitk : AreHomotopic (Fk ≫ gk) (𝟙 _) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    rw [Category.assoc, hgkι, ← Category.assoc, hFkι, Category.assoc, Category.id_comp]
    have := hunit.comp_left (truncatedObjects ((n : ℤ) - 1) Y).ι
    rwa [Category.comp_id] at this
  have hgs : AreHomotopic gk s := by
    have h₁ := hs₂'.comp_right gk
    have h₂ := hunitk.comp_left s
    rw [Category.id_comp] at h₁
    rw [Category.comp_id, ← Category.assoc] at h₂
    exact h₁.symm.trans h₂
  have hcounitk : AreHomotopic (gk ≫ Fk) (𝟙 _) := (hgs.comp_right Fk).trans hs₂'
  -- Step 2: a geometric pushforward `h : Y ⟶ X` with `τ≤n-1 h` homotopic to `τ≤n-1 f^*`.
  have hFkG : IsGeometricPushforward Fk := isGeometricPushforward_of_categoricalEquivalences hFkEq
  have hRY := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hR Y f.targetTopos))
  have hesY : (mapHomotopyCategory (truncationRestriction hYop hXop ((n : ℤ) - 1))).EssSurj :=
    hRY.2
  obtain ⟨w, ⟨b⟩⟩ := hesY.mem_essImage (HomotopyCategory.mk (geometricVertex Fk hFkG))
  obtain ⟨v, rfl⟩ := exists_homotopyCategory_mk_eq w
  obtain ⟨h, hhG, rfl⟩ : ∃ (h : Y ⟶ X) (hhG : IsGeometricPushforward h),
      v = geometricVertex h hhG :=
    ⟨_, isGeometricPushforward_vertex v, Subtype.ext (Equiv.apply_symm_apply _ _).symm⟩
  rw [mapHomotopyCategory_obj_mk, truncationRestriction_vertex] at b
  have hht := hhG.isTruncatedObject_map hYop ((n : ℤ) - 1)
  let hk := truncatedObjectsMap h ((n : ℤ) - 1) hht
  have hhkι : hk ≫ (truncatedObjects ((n : ℤ) - 1) X).ι =
      (truncatedObjects ((n : ℤ) - 1) Y).ι ≫ h := truncatedObjectsMap_ι _ _ _
  have hhkF : AreHomotopic hk Fk := (nonempty_iso_geometricVertex_iff _ _).1 ⟨b⟩
  -- Step 3: `f_* ≫ h` is homotopic to the identity of `X`.
  have hghk : AreHomotopic (gk ≫ hk) (𝟙 _) := (hhkF.comp_left gk).trans hcounitk
  have hghG : IsGeometricPushforward (f.pushforward ≫ h) := hgG.comp hhG
  have hidG : IsGeometricPushforward (𝟙 X) :=
    isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  have hτ : truncatedObjectsMap (f.pushforward ≫ h) ((n : ℤ) - 1)
      (hghG.isTruncatedObject_map hXop _) = gk ≫ hk := by
    apply (cancel_mono (truncatedObjects ((n : ℤ) - 1) X).ι).1
    rw [truncatedObjectsMap_ι, Category.assoc, hhkι, ← Category.assoc gk, hgkι, Category.assoc]
  have hτid : truncatedObjectsMap (𝟙 X) ((n : ℤ) - 1) (hidG.isTruncatedObject_map hXop _) =
      𝟙 _ := by
    apply (cancel_mono (truncatedObjects ((n : ℤ) - 1) X).ι).1
    rw [truncatedObjectsMap_ι, Category.id_comp, Category.comp_id]
  have hiso := (nonempty_iso_geometricVertex_iff (hghG.restrict_truncatedObjects hXop hXop _)
    (hidG.restrict_truncatedObjects hXop hXop _)).2 (by rw [hτ, hτid]; exact hghk)
  obtain ⟨ffR⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hR X hX'))).1.ordinary
  have hghid : AreHomotopic (f.pushforward ≫ h) (𝟙 X) := by
    refine (nonempty_iso_geometricVertex_iff hghG hidG).1 ⟨ffR.preimageIso ?_⟩
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, truncationRestriction_vertex,
      truncationRestriction_vertex]
    exact hiso.some
  -- Step 4: `f^*` is a two-sided homotopy inverse of `f_*`.
  have hFh : AreHomotopic f.inverseImage h := by
    have a₁ := hghid.comp_left f.inverseImage
    have a₂ := hunit.comp_right h
    rw [Category.comp_id] at a₁
    rw [Category.id_comp, Category.assoc] at a₂
    exact a₁.symm.trans a₂
  have hgF : AreHomotopic (f.pushforward ≫ f.inverseImage) (𝟙 X) :=
    (hFh.comp_left f.pushforward).trans hghid
  have hgF' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hgF
  have hunit' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hunit
  exact ⟨(categoricalEquivalences_iff_exists_inverse _).2 ⟨_, hunit', hgF'⟩,
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨_, hgF', hunit'⟩⟩

set_option linter.checkUnivs false in
/-- **The statement of HTT Proposition 6.3.6.6.** Let `f : X → Y` be a geometric morphism of
∞-topoi such that `f^*` is fully faithful and essentially surjective on `1`-truncated objects. Then
`f^*` is essentially surjective on `n`-truncated objects for every `n`. -/
@[expose] def TruncatedEssentialSurjectivity : Prop :=
  ∀ ⦃X Y : SSet.{max (u + 1) v}⦄ (f : GeometricMorphism.{u, v} X Y),
    SimplicialMap.IsFullyFaithful f.inverseImage →
    (∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) →
    ∀ (n : ℤ) (x : X _⦋0⦌), IsTruncatedObject n x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)

/-- **HTT Corollary 6.3.6.7, conditional form**: relative to Proposition 6.3.6.6
(`TruncatedEssentialSurjectivity`).
Let `f : X → Y` be a geometric morphism of ∞-topoi such that `f^*` is fully faithful and
essentially surjective on `1`-truncated objects, and such that `X` is `n`-localic. Then `f` is an
equivalence of ∞-topoi: `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocalic
    (h6366 : TruncatedEssentialSurjectivity.{u, v}) (f : GeometricMorphism.{u, v} X Y) {n : ℕ}
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hX : IsLocalic.{u, v} n X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocalic_of_essSurj hX hFF fun x hx ↦ h6366 f hFF hEss _ x hx

end

/-- **HTT Corollary 6.3.6.7, conditional form**: relative to the gerbe-delooping boundary of the
Book's proof of Proposition 6.3.6.6. Let `f : X → Y` be a geometric morphism of ∞-topoi in
`SSet.{u + 1}` such that `f^*` is fully faithful and essentially surjective on `1`-truncated
objects, and such that `X` is `n`-localic and satisfies `HasGerbeDelooping`. Then `f^*` and `f_*`
are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_isLocalic_of_hasGerbeDelooping
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y) {n : ℕ}
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hDeloop : HasGerbeDelooping X) (hX : IsLocalic.{u, u + 1} n X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocalic_of_essSurj hX hFF fun x hx ↦
    f.essSurj_truncated_of_hasGerbeDelooping hFF hEss hDeloop _ x hx

end

end HigherToposTheory
