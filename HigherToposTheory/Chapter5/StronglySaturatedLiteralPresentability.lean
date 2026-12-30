module

public import HigherToposTheory.Chapter5.StronglySaturatedPresentability
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# HTT Lemma 5.5.4.14 with Definitions 5.4.2.1 and 5.5.0.1

**HTT Lemma 5.5.4.14** (April 9, 2017 edition, printed p. 480 / PDF p. 498). Let `C` be a
presentable ∞-category, let `S` be a strongly saturated collection of morphisms in `C`, and let
`D ⊆ Fun(Δ[1], C)` be the full subcategory spanned by `S`. Then the following are equivalent:

1. `D` is accessible;
2. `D` is presentable;
3. `S` is of small generation as a strongly saturated class.

Here accessibility is `IsIndAccessible`, that is, an equivalence with `Ind_κ` of a small
∞-category (HTT Definition 5.4.2.1). Presentability is `IsPresentableQuasicategory`, which holds
exactly when the ∞-category is accessible in this sense and has small colimits (HTT Definition
5.5.0.1, `isPresentableQuasicategory_iff_isIndAccessible`). Small means `u`-small, and `C` lives in
`SSet.{u + 1}`.

The mathematical content is in `Chapter5/StronglySaturatedPresentability`, which works with the
characterization of accessibility in HTT Proposition 5.4.2.2 (3). This file converts it to
Definition 5.4.2.1 by `isIndAccessible_iff`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u + 1}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)}

/-- The full subcategory of `Fun(Δ[1], C)` spanned by a collection of morphisms of an ∞-category
`C` is an ∞-category. -/
instance quasicategory_saturatedArrowSubcategory :
    (saturatedArrowSubcategory S : SSet.{u + 1}).Quasicategory :=
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory := quasicategory_ihom _ _
  (inferInstance : (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj C)
    (saturatedArrowProperty S)).toSSet.Quasicategory)

/-- **HTT Lemma 5.5.4.14.** Let `C` be a presentable ∞-category and `S` a strongly saturated
collection of morphisms of `C`. For the full subcategory `saturatedArrowSubcategory S` of
`Fun(Δ[1], C)` spanned by `S`, the following are equivalent: it is accessible (Definition 5.4.2.1);
it is presentable (Definition 5.5.0.1); `S` is of small generation. -/
theorem LocalEquivalences.IsStronglySaturated.isIndAccessible_isPresentable_isSmallGenerated_tfae
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S) :
    List.TFAE
      [IsIndAccessible.{u} (saturatedArrowSubcategory S : SSet.{u + 1}),
       IsPresentableQuasicategory.{u, u + 1} (saturatedArrowSubcategory S : SSet.{u + 1}),
       IsSmallGeneratedStronglySaturated.{u + 1, u} S] := by
  tfae_have 1 ↔ 2 := isIndAccessible_iff.trans (hS.isAccessible_iff_isPresentable hC.2)
  tfae_have 1 ↔ 3 := isIndAccessible_iff.trans (hS.isAccessible_iff_isSmallGenerated hC)
  tfae_finish

end HigherToposTheory
