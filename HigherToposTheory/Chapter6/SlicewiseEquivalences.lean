module

public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms

import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Slicewise equivalences and composites of étale inverse images

A functor `f : C ⟶ D` of ∞-categories is a *slicewise equivalence* if the induced functor
`C_{/z} ⟶ D_{/f(z)}` is an equivalence for every object `z` of `C`. Equivalences and right
fibrations are slicewise equivalences. If `g` is a slicewise equivalence, then `f ≫ g` is a
slicewise equivalence if and only if `f` is.

If `C` has a final object `t`, then a slicewise equivalence `f` is, up to the equivalence
`C ≃ C_{/t} ≃ D_{/f(t)}`, the projection of an overcategory. So a functor `g : D ⟶ C` is an étale
inverse image if and only if it has a left adjoint which is a slicewise equivalence
(`isEtaleInverseImage_iff_exists_slicewiseEquivalence`). It follows that étale inverse images are
closed under composition. This is the first half of [HTT Corollary
6.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637), where it is called obvious.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Slicewise equivalences -/

section Slicewise

variable {C D E : SSet.{u}} {f : C ⟶ D} {g : D ⟶ E}

/-- A functor `f : C ⟶ D` is a *slicewise equivalence* if `C_{/z} ⟶ D_{/f(z)}` is an equivalence
for every object `z` of `C`. -/
@[expose] def IsSlicewiseEquivalence (f : C ⟶ D) : Prop :=
  ∀ z : (Δ[0] : SSet.{u}) ⟶ C, categoricalEquivalences (simplicialOvercategoryPostcomp z f)

theorem IsSlicewiseEquivalence.of_categoricalEquivalences [C.Quasicategory] [D.Quasicategory]
    (hf : categoricalEquivalences f) : IsSlicewiseEquivalence f :=
  fun z ↦ categoricalEquivalences_simplicialOvercategoryPostcomp z f hf

theorem IsSlicewiseEquivalence.of_isRightFibration (hf : IsRightFibration f) :
    IsSlicewiseEquivalence f := fun z ↦ by
  have h := hf.trivialKanFibrations_simplicialOvercategoryPostcomp_point z
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

/-- The projection of an overcategory is a slicewise equivalence: `(D_{/U})_{/z}` is equivalent to
the slice of `D` over the image of `z`. -/
theorem isSlicewiseEquivalence_simplicialOvercategoryProjection [D.Quasicategory]
    (U : (Δ[0] : SSet.{u}) ⟶ D) : IsSlicewiseEquivalence (simplicialOvercategoryProjection U) :=
  .of_isRightFibration (isRightFibration_simplicialOvercategoryProjection U)

private theorem categoricalEquivalences_change_iff {z : (Δ[0] : SSet.{u}) ⟶ D}
    {r : (Δ[0] : SSet.{u}) ⟶ E} (h : 𝟙 _ ≫ z ≫ g = r) :
    categoricalEquivalences (simplicialOvercategoryChange z (𝟙 _) g h) ↔
      categoricalEquivalences (simplicialOvercategoryPostcomp z g) := by
  obtain rfl : z ≫ g = r := by rw [← h, Category.id_comp]
  rfl

private theorem postcomp_comp_change (z : (Δ[0] : SSet.{u}) ⟶ C) (f : C ⟶ D) (g : D ⟶ E) :
    simplicialOvercategoryPostcomp z f ≫ simplicialOvercategoryChange (z ≫ f) (𝟙 _) g
      (by rw [Category.id_comp, Category.assoc]) = simplicialOvercategoryPostcomp z (f ≫ g) := by
  apply (simplicialOvercategoryHomEquiv (z ≫ f ≫ g) _).injective
  apply Subtype.ext
  have h := simplicialOvercategoryHomEquiv_postcomp z (f ≫ g) (𝟙 _)
  rw [Category.id_comp] at h
  have h' := simplicialOvercategoryHomEquiv_postcomp z f (𝟙 _)
  rw [Category.id_comp] at h'
  rw [simplicialOvercategoryHomEquiv_change, h, h', ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]

/-- If `g` is a slicewise equivalence, then `f ≫ g` is a slicewise equivalence if and only if `f` is
a slicewise equivalence. -/
theorem IsSlicewiseEquivalence.comp_iff (hg : IsSlicewiseEquivalence g) :
    IsSlicewiseEquivalence (f ≫ g) ↔ IsSlicewiseEquivalence f := by
  refine forall_congr' fun z ↦ ?_
  rw [← postcomp_comp_change]
  have h := (categoricalEquivalences_change_iff (z := z ≫ f) (g := g)
    (by rw [Category.id_comp, Category.assoc])).2 (hg (z ≫ f))
  exact ⟨fun h' ↦ categoricalEquivalences.of_postcomp _ _ h h',
    fun h' ↦ categoricalEquivalences.comp_mem _ _ h' h⟩

theorem IsSlicewiseEquivalence.comp (hf : IsSlicewiseEquivalence f)
    (hg : IsSlicewiseEquivalence g) : IsSlicewiseEquivalence (f ≫ g) :=
  hg.comp_iff.2 hf

/-- A slicewise equivalence `f` whose source has a final object `t` is an equivalence
`C ≃ D_{/f(t)}` followed by the projection. -/
theorem IsSlicewiseEquivalence.exists_equivalence_overcategory [C.Quasicategory]
    (hf : IsSlicewiseEquivalence f) {t : C _⦋0⦌} (ht : IsFinal C t) :
    ∃ e : C ⟶ simplicialOvercategory
        (SSet.const (f.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u}) ⟶ D), categoricalEquivalences e ∧
      e ≫ simplicialOvercategoryProjection _ = f := by
  rw [← SSet.const_comp]
  have hπ := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hπ' : categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) := by
    have := hπ
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at this
    exact categoricalEquivalence_of_rlp_monomorphisms this
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hπ
  refine ⟨s ≫ simplicialOvercategoryPostcomp _ f, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_postcomp _ _ hπ' (hs ▸ categoricalEquivalences.id_mem _))
    (hf _), ?_⟩
  rw [Category.assoc, simplicialOvercategoryPostcomp_projection, ← Category.assoc, hs,
    Category.id_comp]

end Slicewise

/-! ### Étale inverse images -/

section Etale

variable {B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- An étale inverse image has a left adjoint which is a slicewise equivalence. -/
theorem IsEtaleInverseImage.exists_slicewiseEquivalence {g : D ⟶ C} (hg : IsEtaleInverseImage g) :
    ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g ∧ IsSlicewiseEquivalence f := by
  obtain ⟨U, e, he, hU⟩ := hg
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  refine ⟨e ≫ simplicialOvercategoryProjection U, (isQuasicategoryLeftAdjoint_comp e _ e' _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) hU).of_areHomotopic_right ?_,
    (IsSlicewiseEquivalence.of_categoricalEquivalences he).comp
      (isSlicewiseEquivalence_simplicialOvercategoryProjection U)⟩
  have := h₁.comp_left g
  rwa [Category.comp_id, ← Category.assoc] at this

/-- A right adjoint of a slicewise equivalence `f : C ⟶ D` is an étale inverse image, if `C` has a
final object. -/
theorem IsSlicewiseEquivalence.isEtaleInverseImage {f : C ⟶ D} {g : D ⟶ C}
    (hf : IsSlicewiseEquivalence f) (hfg : IsQuasicategoryLeftAdjoint f g) {t : C _⦋0⦌}
    (ht : IsFinal C t) : IsEtaleInverseImage g := by
  obtain ⟨e, he, hef⟩ := hf.exists_equivalence_overcategory ht
  let U : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (f.app (op ⦋0⦌) t)
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  refine ⟨_, e, he, (isQuasicategoryLeftAdjoint_comp e' f e g
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) hfg).of_areHomotopic_left ?_⟩
  have := h₂.comp_right (simplicialOvercategoryProjection U)
  rwa [Category.assoc, hef, Category.id_comp] at this

/-- **Étale inverse images and slices.** Let `C` have a final object. A functor `g : D ⟶ C` is an
étale inverse image if and only if it has a left adjoint `f` such that `C_{/z} ⟶ D_{/f(z)}` is an
equivalence for all `z`. -/
theorem isEtaleInverseImage_iff_exists_slicewiseEquivalence (g : D ⟶ C) {t : C _⦋0⦌}
    (ht : IsFinal C t) : IsEtaleInverseImage g ↔
      ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g ∧ IsSlicewiseEquivalence f :=
  ⟨fun hg ↦ hg.exists_slicewiseEquivalence, fun ⟨_, hfg, hf⟩ ↦ hf.isEtaleInverseImage hfg ht⟩

/-- **Composites of étale inverse images are étale inverse images.** -/
theorem IsEtaleInverseImage.comp [B.Quasicategory] {g : D ⟶ C} {g' : C ⟶ B}
    (hg : IsEtaleInverseImage g) (hg' : IsEtaleInverseImage g') {t : B _⦋0⦌} (ht : IsFinal B t) :
    IsEtaleInverseImage (g ≫ g') := by
  obtain ⟨f, hfg, hf⟩ := hg.exists_slicewiseEquivalence
  obtain ⟨f', hfg', hf'⟩ := hg'.exists_slicewiseEquivalence
  exact (hf'.comp hf).isEtaleInverseImage (isQuasicategoryLeftAdjoint_comp _ _ _ _ hfg' hfg) ht

omit [C.Quasicategory] in
/-- Being an étale inverse image is invariant under homotopy. -/
theorem IsEtaleInverseImage.of_areHomotopic {g g' : D ⟶ C} (hg : IsEtaleInverseImage g)
    (h : AreHomotopic g g') : IsEtaleInverseImage g' := by
  obtain ⟨U, e, he, hU⟩ := hg
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  exact ⟨U, e, he, hU.of_areHomotopic_right (h.comp_right e)⟩

end Etale

end

end HigherToposTheory
