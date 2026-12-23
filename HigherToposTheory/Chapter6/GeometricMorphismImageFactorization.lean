module

public import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms

import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts

/-!
# The factorization of a geometric morphism through its image

Let `f : X ⟶ Z` be a geometric morphism of ∞-topoi and let `Y ⊆ X` be its image. By [HTT
Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653), `Y` is an ∞-topos
and `f` factors as `X ⟶ Y ⟶ Z`, where the inverse image of the first morphism is the inclusion
`Y ⊆ X` and the second morphism is algebraic.

This file proves the parts of the proposition which do not use that `Y` is presentable:

* `GeometricMorphism.admitsSmallColimits_image`, `GeometricMorphism.admitsFiniteColimits_op_image`:
  the image has small colimits and finite limits.
* `GeometricMorphism.preservesSmallColimits_image_ι`, `GeometricMorphism.isLeftExact_image_ι`: the
  inclusion of the image preserves them.
* `GeometricMorphism.toImage`: the inverse image `f^*` as a functor to the image, which again
  preserves small colimits and finite limits.
* `GeometricMorphism.exists_factorization_of_isInfinityTopos`: *if* the image is an ∞-topos, then
  `f` factors as in the proposition. The hypothesis is the missing part of the proposition: the
  source proves that the image is presentable, and deduces the hypothesis from the characterization
  of ∞-topoi in [HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547).

The uniqueness of [HTT Remark
6.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654) needs no such hypothesis. Let `f`
be homotopic to a composite of `g : X ⟶ Y` and `h : Y ⟶ Z`, where `g^*` is fully faithful and `h` is
algebraic. Then the image of `f` is the essential image of `g^*`
(`GeometricMorphism.imageObjects_eq_essentialImageProperty`), and `g^*` is an equivalence from `Y`
to the image of `f` which is compatible with the functors from `Z` and to `X`, and unique with this
property up to homotopy (`GeometricMorphism.exists_equivalence_image`). In particular, the image of
`f` is an ∞-topos as soon as there is such a factorization
(`GeometricMorphism.isInfinityTopos_image`), and a geometric morphism with fully faithful
inverse image is algebraic only if its inverse image is an equivalence
(`GeometricMorphism.isAlgebraic_iff_categoricalEquivalences`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Homotopies in a full subcategory -/

/-- The inclusion of a full subcategory which is closed under equivalence reflects homotopies of
functors. -/
private theorem areHomotopic_of_comp_ι {A C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b : A ⟶ (fullSubcategory C P : SSet.{u})}
    (h : AreHomotopic (a ≫ (fullSubcategory C P).ι) (b ≫ (fullSubcategory C P).ι)) :
    AreHomotopic a b := by
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : Subcomplex.range H ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices P H fun ⟨x, v⟩ ↦ ?_
    have hv : v = coherentIso.x₀ ∨ v = coherentIso.x₁ := by
      have hw : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
        rintro ⟨⟨_ | _⟩⟩
        exacts [.inl rfl, .inr rfl]
      exact (hw (nerveEquiv v)).imp (fun h ↦ nerveEquiv.injective h)
        fun h ↦ nerveEquiv.injective h
    rcases hv with rfl | rfl
    · have h := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x
      exact (congrArg (fun c ↦ P (HomotopyCategory.mk c)) h).mpr
        ((mem_fullSubcategory_obj_zero P _).1 (a.app (op ⦋0⦌) x).property)
    · have h := ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x
      exact (congrArg (fun c ↦ P (HomotopyCategory.mk c)) h).mpr
        ((mem_fullSubcategory_obj_zero P _).1 (b.app (op ⦋0⦌) x).property)
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
       (Subcomplex.lift H hH) ?_ ?_)
  · rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, h₁]

/-! ### Stable subcategories of a stable subcategory -/

section Transitivity

variable {C : SSet.{u + 1}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}
  {Q : ObjectProperty (fullSubcategory C P : SSet.{u + 1}).HomotopyCategory}

omit [C.Quasicategory] in
/-- A property of the objects of a full subcategory of `C`, as a property of the objects of `C`. -/
private def extendProperty (Q : ObjectProperty
    (fullSubcategory C P : SSet.{u + 1}).HomotopyCategory) :
    ObjectProperty C.HomotopyCategory := fun x ↦
  ∃ y : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌,
    HomotopyCategory.mk ((fullSubcategory C P).ι.app (op ⦋0⦌) y) = x ∧ Q (HomotopyCategory.mk y)

omit [C.Quasicategory] in
private theorem prop_iff_extendProperty (Q : ObjectProperty
    (fullSubcategory C P : SSet.{u + 1}).HomotopyCategory)
    (x : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌) :
    Q (HomotopyCategory.mk x) ↔ extendProperty Q
      (HomotopyCategory.mk ((fullSubcategory C P).ι.app (op ⦋0⦌) x)) := by
  refine ⟨fun h ↦ ⟨x, rfl, h⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  obtain rfl : y = x := Subtype.ext (HomotopyCategory.objEquiv.symm.injective hy)
  exact h

omit [C.Quasicategory] in
private theorem isStableUnderSmallColimits_extendProperty (hP : IsStableUnderSmallColimits.{u} P)
    (hQ : IsStableUnderSmallColimits.{u} Q) :
    IsStableUnderSmallColimits.{u} (extendProperty Q) := by
  refine isStableUnderSmallColimits_iff.2 fun K _ c hc hb ↦ ?_
  have hb' (k : K _⦋0⦌) :
      P (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    obtain ⟨y, hy, -⟩ := hb k
    exact hy ▸ (mem_fullSubcategory_obj_zero P _).1 y.property
  obtain ⟨c, hc', rfl⟩ := hP (Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hb')) c
    (Subcomplex.lift_ι _ _).symm hc
  exact (prop_iff_extendProperty Q _).1 (isStableUnderSmallColimits_iff.1 hQ c
    (isColimitDiagram_of_fullSubcategory P c hc) fun k ↦ (prop_iff_extendProperty Q _).2 (hb k))

private theorem isStableUnderFiniteLimits_extendProperty (hP : IsStableUnderFiniteLimits P)
    (hQ : IsStableUnderFiniteLimits Q) :
    IsStableUnderFiniteLimits (extendProperty Q) := by
  intro K _ q hq hb
  have hb' (k : K _⦋0⦌) :
      P (HomotopyCategory.mk ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) := by
    obtain ⟨y, hy, -⟩ := hb k
    exact hy ▸ (mem_fullSubcategory_obj_zero P _).1 y.property
  obtain ⟨q, hq', rfl⟩ := hP.exists_lift
    (Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hb')) q
      (Subcomplex.lift_ι _ _).symm hq
  exact (prop_iff_extendProperty Q _).1 (hQ q
    (isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) q hq)
      fun k ↦ (prop_iff_extendProperty Q _).2 (hb k))

end Transitivity

namespace GeometricMorphism

variable {X Y Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Z)

/-! ### The image as an ∞-category -/

/-- The image of a geometric morphism is a quasicategory. -/
theorem quasicategory_image : (f.image : SSet.{u + 1}).Quasicategory := by
  have := f.sourceTopos.quasicategory_ambient
  infer_instance

/-- The inclusion of the image is fully faithful. -/
theorem isFullyFaithful_image_ι : SimplicialMap.IsFullyFaithful f.image.ι := by
  have := f.sourceTopos.quasicategory_ambient
  exact isFullyFaithful_fullSubcategory_ι _

/-- The image has small colimits. -/
theorem admitsSmallColimits_image : AdmitsSmallColimits.{u} (f.image : SSet.{u + 1}) :=
  IsStableUnderSmallColimits.admitsSmallColimits f.isStableUnderSmallColimits_imageObjects
    f.sourceTopos.admitsSmallColimits

/-- The image has finite limits. -/
theorem admitsFiniteColimits_op_image : AdmitsFiniteColimits (f.image : SSet.{u + 1}).op := by
  have := f.sourceTopos.quasicategory_ambient
  exact f.isStableUnderFiniteLimits_imageObjects.admitsFiniteColimits_op
    f.sourceTopos.admitsFiniteColimits_op

/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** The
inclusion of the image preserves small colimits. -/
theorem preservesSmallColimits_image_ι : PreservesSmallColimits.{u} f.image.ι := by
  have := f.sourceTopos.quasicategory_ambient
  exact fun {_} _ q hq ↦ (IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff
    f.isStableUnderSmallColimits_imageObjects f.sourceTopos.admitsSmallColimits q).2 hq

/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** The
inclusion of the image is left exact. -/
theorem isLeftExact_image_ι : IsLeftExact f.image.ι := by
  have := f.sourceTopos.quasicategory_ambient
  exact f.isStableUnderFiniteLimits_imageObjects.isLeftExact_ι
    f.sourceTopos.admitsFiniteColimits_op

/-- The inverse image functor `f^* : Z ⟶ X` as a functor to the image. -/
def toImage : Z ⟶ (f.image : SSet.{u + 1}) :=
  Subcomplex.lift f.inverseImage
    (range_le_fullSubcategory_of_vertices _ _ f.imageObjects_inverseImage)

/-- The inverse image functor factors through the image. -/
@[reassoc (attr := simp)]
theorem toImage_ι : f.toImage ≫ f.image.ι = f.inverseImage :=
  Subcomplex.lift_ι _ _

/-- The functor from the target to the image preserves small colimits. -/
theorem preservesSmallColimits_toImage : PreservesSmallColimits.{u} f.toImage := fun {_} _ q hq ↦ by
  have := f.sourceTopos.quasicategory_ambient
  refine isColimitDiagram_of_fullSubcategory f.imageObjects (q ≫ f.toImage) ?_
  exact (congrArg (fun k ↦ IsColimitDiagram (q ≫ k)) f.toImage_ι).mpr
    (f.preservesSmallColimits_inverseImage q hq)

/-- The functor from the target to the image is left exact. -/
theorem isLeftExact_toImage : IsLeftExact f.toImage := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    f.targetTopos.admitsFiniteColimits_op _).2 fun K hK q hq ↦ ?_
  refine isLimitDiagram_of_fullyFaithful f.isFullyFaithful_image_ι _ ?_
  exact (congrArg (fun k ↦ IsLimitDiagram (q ≫ k)) f.toImage_ι).mpr
    (f.leftExact.isLimitDiagram_postcomp hK hq)

/-! ### Uniqueness of the factorization -/

variable {f}

variable (f) in
/-- If the inverse image `f^*` is fully faithful, then the image of `f` is the essential image of
`f^*`. -/
theorem imageObjects_eq_of_isFullyFaithful (hf : SimplicialMap.IsFullyFaithful f.inverseImage) :
    f.imageObjects = essentialImageProperty f.inverseImage := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  refine le_antisymm (imageObjects_le (fun z ↦ ?_) ?_ ?_) f.essentialImageProperty_le_imageObjects
  · exact (mapHomotopyCategory f.inverseImage).obj_mem_essImage (HomotopyCategory.mk z)
  · exact isStableUnderSmallColimits_essentialImageProperty f.targetTopos.admitsSmallColimits
      f.preservesSmallColimits_inverseImage hf
  · exact isStableUnderFiniteLimits_essentialImageProperty f.targetTopos.admitsFiniteColimits_op
      f.leftExact hf

/-- **[HTT Remark 6.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654).** Let `f` be
homotopic to the composite of `g : X ⟶ Y` and `h : Y ⟶ Z`, where `g^*` is fully faithful and `h` is
algebraic. Then the image of `f` is the essential image of `g^*`. -/
theorem imageObjects_eq_essentialImageProperty {g : GeometricMorphism.{u, u + 1} X Y}
    {h : GeometricMorphism.{u, u + 1} Y Z}
    (hfac : AreHomotopic f.inverseImage (g.comp h).inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) (hh : h.IsAlgebraic) :
    f.imageObjects = essentialImageProperty g.inverseImage := by
  rw [imageObjects_eq_of_areHomotopic hfac]
  refine le_antisymm ((imageObjects_comp_le g h).trans
    (g.imageObjects_eq_of_isFullyFaithful hg).le) ?_
  rintro x ⟨y, ⟨i⟩⟩
  induction y using HomotopyCategory.rec with | mk y => ?_
  exact (g.comp h).imageObjects.prop_of_iso i (h.isAlgebraic_iff_forall.1 hh
    ((g.comp h).imageObjects.inverseImage (mapHomotopyCategory g.inverseImage))
    (g.comp h).imageObjects_inverseImage
    (IsStableUnderSmallColimits.comap (g.comp h).isStableUnderSmallColimits_imageObjects
      g.preservesSmallColimits_inverseImage)
    ((g.comp h).isStableUnderFiniteLimits_imageObjects.comap g.leftExact) y)

/-- **[HTT Remark 6.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654).** The
factorization is unique up to equivalence. Let `f` be homotopic to the composite of `g : X ⟶ Y` and
`h : Y ⟶ Z`, where `g^*` is fully faithful and `h` is algebraic. Then `g^*` is the composite of an
equivalence `k` from `Y` to the image of `f` with the inclusion of the image, and `h^*` followed by
`k` is homotopic to the functor `toImage` induced by `f^*`. The functor `k` is determined up to
homotopy by its composite with the inclusion. -/
theorem exists_equivalence_image {g : GeometricMorphism.{u, u + 1} X Y}
    {h : GeometricMorphism.{u, u + 1} Y Z}
    (hfac : AreHomotopic f.inverseImage (g.comp h).inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) (hh : h.IsAlgebraic) :
    ∃ k : Y ⟶ (f.image : SSet.{u + 1}), categoricalEquivalences k ∧
      k ≫ f.image.ι = g.inverseImage ∧ AreHomotopic (h.inverseImage ≫ k) f.toImage ∧
        ∀ k' : Y ⟶ (f.image : SSet.{u + 1}),
          AreHomotopic (k' ≫ f.image.ι) g.inverseImage → AreHomotopic k' k := by
  have := f.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  obtain ⟨k, hk, hkι⟩ : ∃ k : Y ⟶ (f.image : SSet.{u + 1}), categoricalEquivalences k ∧
      k ≫ f.image.ι = g.inverseImage := by
    have key (P : ObjectProperty X.HomotopyCategory)
        (hP : P = essentialImageProperty g.inverseImage) :
        ∃ k : Y ⟶ (fullSubcategory X P : SSet.{u + 1}), categoricalEquivalences k ∧
          k ≫ (fullSubcategory X P).ι = g.inverseImage := by
      subst hP
      exact ⟨_, categoricalEquivalences_toEssentialImage hg, toEssentialImage_ι _⟩
    exact key _ (imageObjects_eq_essentialImageProperty hfac hg hh)
  refine ⟨k, hk, hkι, areHomotopic_of_comp_ι _ ?_,
    fun k' hk' ↦ areHomotopic_of_comp_ι _ (hkι.symm ▸ hk')⟩
  rw [Category.assoc]
  exact (congrArg (fun a ↦ AreHomotopic (h.inverseImage ≫ a) _) hkι).mpr
    (f.toImage_ι.symm ▸ hfac.symm)

/-- If `f` is homotopic to a composite of `g : X ⟶ Y` and `h : Y ⟶ Z`, where `g^*` is fully faithful
and `h` is algebraic, then the image of `f` is an ∞-topos, because it is equivalent to `Y`. -/
theorem isInfinityTopos_image {g : GeometricMorphism.{u, u + 1} X Y}
    {h : GeometricMorphism.{u, u + 1} Y Z}
    (hfac : AreHomotopic f.inverseImage (g.comp h).inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) (hh : h.IsAlgebraic) :
    IsInfinityTopos.{u, u + 1} (f.image : SSet.{u + 1}) := by
  have := f.quasicategory_image
  obtain ⟨k, hk, -⟩ := exists_equivalence_image hfac hg hh
  exact g.targetTopos.of_categoricalEquivalences hk

variable (f) in
/-- Let the inverse image of `f` be fully faithful. Then `f` is algebraic if and only if its inverse
image is an equivalence. -/
theorem isAlgebraic_iff_categoricalEquivalences
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage) :
    f.IsAlgebraic ↔ categoricalEquivalences f.inverseImage := by
  refine ⟨fun h ↦ categoricalEquivalences_of_isFullyFaithful hf ⟨fun x ↦ ?_⟩,
    isAlgebraic_of_categoricalEquivalences⟩
  induction x using HomotopyCategory.rec with | mk x => ?_
  exact (f.imageObjects_eq_of_isFullyFaithful hf).le _ (f.isAlgebraic_iff.1 h x)

/-! ### Existence of the factorization -/

variable (f) in
/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653), if the
image is an ∞-topos.** If the image of `f : X ⟶ Z` is an ∞-topos, then `f` is a composite of
geometric morphisms `g` from `X` to the image and `h` from the image to `Z`, where `g^*` is the
inclusion of the image, which is fully faithful, and `h` is algebraic. The source proves that the
hypothesis always holds. -/
theorem exists_factorization_of_isInfinityTopos
    (hY : IsInfinityTopos.{u, u + 1} (f.image : SSet.{u + 1})) :
    ∃ (g : GeometricMorphism.{u, u + 1} X f.image) (h : GeometricMorphism.{u, u + 1} f.image Z),
      g.inverseImage = f.image.ι ∧ h.inverseImage = f.toImage ∧
        (g.comp h).inverseImage = f.inverseImage ∧
          AreHomotopic (g.comp h).pushforward f.pushforward ∧ h.IsAlgebraic := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  obtain ⟨G, hG⟩ := hY.exists_rightAdjoint f.sourceTopos f.preservesSmallColimits_image_ι
  obtain ⟨H, hH⟩ := f.targetTopos.exists_rightAdjoint hY f.preservesSmallColimits_toImage
  let g : GeometricMorphism.{u, u + 1} X f.image :=
    ⟨f.sourceTopos, hY, G, f.image.ι, hG, f.isLeftExact_image_ι⟩
  let h : GeometricMorphism.{u, u + 1} f.image Z :=
    ⟨hY, f.targetTopos, H, f.toImage, hH, f.isLeftExact_toImage⟩
  have hgh : (g.comp h).inverseImage = f.inverseImage := f.toImage_ι
  refine ⟨g, h, rfl, rfl, hgh, ?_, ?_⟩
  · exact IsQuasicategoryLeftAdjoint.areHomotopic_rightAdjoint (hgh ▸ (g.comp h).adjunction)
      f.adjunction
  · -- A stable full subcategory of the image is also a stable full subcategory of `X`.
    refine h.isAlgebraic_iff_forall.2 fun P hP hc hl y ↦ ?_
    have hy := (mem_fullSubcategory_obj_zero f.imageObjects _).1 y.property
    refine (prop_iff_extendProperty P y).2 (hy (extendProperty P) (fun z ↦ ⟨_, rfl, hP z⟩) ?_ ?_)
    · exact isStableUnderSmallColimits_extendProperty f.isStableUnderSmallColimits_imageObjects hc
    · exact isStableUnderFiniteLimits_extendProperty f.isStableUnderFiniteLimits_imageObjects hl

end GeometricMorphism

end

end HigherToposTheory
