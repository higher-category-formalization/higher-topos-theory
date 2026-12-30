module

public import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

/-!
# Bousfield localizations from accessible localizations of the underlying ∞-category

[HTT Proposition A.3.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930), April 9, 2017,
printed p. 912: for a left proper combinatorial simplicial model category `A`, every accessible
localization of `N(A°)` comes from a localization of `A`.

`exists_bousfieldLocalization_of_reflective` (`Chapter5/ReflectiveBousfieldLocalizations`) proves
this for the localization of `N(A°)` at a small family of edges. HTT Proposition 5.5.4.2 supplies
such a family for every accessible localization of an accessible ∞-category
(`exists_small_family_isLocal_iff_of_isAccessibleLocalization`). Together they give
`exists_bousfieldLocalization_of_isAccessibleLocalization`.

The remaining difference from the printed proposition is the hypothesis `hacc` that `N(A°)` is
accessible, in the sense of HTT Definition 5.4.2.1. In the book it is part of HTT Proposition
A.3.7.6, which is not proved here.

A localization `L : C ⟶ C₀` of an accessible ∞-category onto a full subcategory is called accessible
if `C₀` is accessible or if `L`, as a functor from `C` to itself, is accessible. By HTT Proposition
5.5.1.2 the two conditions are equivalent. The theorems accept either of them.

The model category has its objects in `Type (u + 1)` and its morphisms and simplicial mapping
spaces in the universe `u`, so that `N(A°)` lies in `SSet.{u + 1}`, where Definition 5.4.2.1 is
formulated. Small means `u`-small.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory.BifibrantNerve
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Proposition 5.5.4.2, for full subcategories.** Let `C` be an accessible ∞-category and let
`L` be left adjoint to the inclusion of the full subcategory `C₀` on the objects satisfying `P`. If
`C₀` is accessible, or if `L` is accessible as a functor from `C` to itself, then there is a small
family `S` of arrows inverted by `L` such that `C₀` consists of the `S`-local objects. -/
theorem exists_small_family_isLocal_iff_of_isAccessibleLocalization {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsIndAccessible.{u} C) (P : ObjectProperty C.HomotopyCategory)
    [P.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C P : SSet.{u + 1})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    (h : IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ (fullSubcategory C P).ι) κ) :
    ∃ (J : Type u) (S : J → ((Δ[1] : SSet.{u + 1}) ⟶ C)),
      (∀ j, S j ∈ invertedArrows L) ∧
        ∀ z, P (SSet.HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal S z := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  have hι := isFullyFaithful_fullSubcategory_ι P
  have key := (isIndAccessible_essentialImageSubcategory_tfae hC (L ≫ (fullSubcategory C P).ι)
    ⟨_, inferInstance, L, _, hadj, hι, .refl _⟩).out 2 3
  have hκ := h.elim (fun h₀ ↦ key.1 ⟨_, inferInstance, L, _, hadj, hι, h₀, .refl _⟩) id
  exact exists_small_family_isLocal_iff_of_reflective P hadj (isIndAccessible_iff.1 hC)
    (hκ.imp fun _ h ↦ ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular,
      h.domain.exists_colimit, h.preserves_colimit⟩)

noncomputable section

/-- **HTT Proposition A.3.7.8**, when `N(A°)` is accessible. Let `A` be a left proper combinatorial
simplicial model category, let `C₀` be the full subcategory of `N(A°)` on the objects satisfying
`P`, and let `L : N(A°) ⟶ C₀` be left adjoint to the inclusion. Assume that this localization is
accessible: `C₀` is accessible, or `L` is accessible as a functor from `N(A°)` to itself.

Then `A` has a Bousfield localization `A'` such that

1. an object `X` is fibrant in `A'` if and only if it is fibrant in `A` and its object of
   `hN(A°) ≃ hA` lies in `C₀`;
2. a morphism `f` is a weak equivalence in `A'` if and only if `L` sends its morphism of
   `hN(A°) ≃ hA` to an isomorphism.

Moreover, `A'` is again combinatorial, simplicial and left proper. By HTT Proposition A.3.7.6 the
hypothesis `hacc` always holds. That proposition is not proved here. -/
theorem exists_bousfieldLocalization_of_isAccessibleLocalization
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A) (hleft : IsLeftProper A)
    (hA : IsSimplicialModelCategory.{u} A)
    (hacc : IsIndAccessible.{u} (bifibrantNerve A))
    (P : ObjectProperty (bifibrantNerve A).HomotopyCategory) [P.IsClosedUnderIsomorphisms]
    {L : bifibrantNerve A ⟶ (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve A) P).ι)
    (h : IsIndAccessible.{u} (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1}) ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u}
        (L ≫ (fullSubcategory (bifibrantNerve A) P).ι) κ) :
    ∃ A' : LeftBousfieldLocalization A,
      (letI := A'.model; IsCombinatorialModelCategory.{u} A) ∧
      (letI := A'.model; IsSimplicialModelCategory.{u} A) ∧
      (letI := A'.model; IsLeftProper A) ∧
      (∀ X : A, modelIsFibrant A'.model X ↔
        IsFibrant X ∧ P ((toLocalization hA).inv.obj ((weakEquivalences A).Q.obj X))) ∧
      ∀ ⦃X Y : A⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
        IsIso ((mapHomotopyCategory L).map
          ((toLocalization hA).inv.map ((weakEquivalences A).Q.map f))) := by
  have : (bifibrantNerve A).Quasicategory := quasicategory hA
  obtain ⟨J, S, -, hS⟩ :=
    exists_small_family_isLocal_iff_of_isAccessibleLocalization hacc P hadj h
  exact exists_bousfieldLocalization_of_reflective hcomb hleft hA P hadj S hS

end

end HigherToposTheory
