module

public import HigherToposTheory.Chapter5.CompactRankLimitClosure
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Compact objects of a larger rank and small limits: the literal form

[HTT Proposition 5.4.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=468)
(April 9, 2017, printed p. 450). Let `C` be a `κ`-accessible ∞-category and let `τ ≫ κ` be an
uncountable regular cardinal such that `Cκ` is essentially `τ`-small. Then the full subcategory
`Cτ ⊆ C` is stable under all `κ`-small limits which exist in `C`.

Here every hypothesis is in the form of its printed definition:

* `κ`-accessibility is HTT Definition 5.4.2.1, `IsIndKappaAccessible C κ`: an equivalence
  `Ind_κ(C₀) ⟶ C` from a small ∞-category `C₀`;
* `τ ≫ κ` is `HasSharpCardinalBound κ τ` (HTT Definition 5.4.2.8);
* "`Cκ` is essentially `τ`-small" is HTT Definition 5.4.1.3,
  `EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall (kappaCompactObjects C κ) τ`, for the
  full subcategory `kappaCompactObjects C κ` of `κ`-compact objects.

The conclusion says that the apex of a limit cone over a `κ`-small simplicial set whose base
vertices are `τ`-compact is `τ`-compact.

## Proof

The comparison `isIndKappaAccessible_iff` turns Definition 5.4.2.1 into the compact-generation
predicate `IsKappaAccessibleQuasicategory` of HTT Proposition 5.4.2.2 (3). A categorical equivalence
from a `τ`-small quasicategory in the sense of Definition 5.4.1.3 is a weak categorical equivalence
(`SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences`, HTT Proposition 2.2.5.8). The
statement is then `IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Proposition 5.4.7.4.** Let `X` be a `κ`-accessible quasicategory in the sense of HTT
Definition 5.4.2.1 and let `τ ≫ κ` be an uncountable regular cardinal such that the full
subcategory `Xκ` of `κ`-compact objects is essentially `τ`-small (HTT Definition 5.4.1.3). Then
the full subcategory `Xτ` of `τ`-compact objects is stable under every `κ`-small limit which exists
in `X`: the apex of a limit cone over a `κ`-small simplicial set whose base vertices are
`τ`-compact is `τ`-compact. -/
theorem IsKappaCompactObject.of_isLimitDiagram_of_isIndKappaAccessible
    {X K : SSet.{u + 1}} [X.Quasicategory] {κ τ : Cardinal.{u}}
    (hAcc : IsIndKappaAccessible.{u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hSmall : EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall
      (kappaCompactObjects.{u + 1, u, u} X κ : SSet.{u + 1}) τ)
    (hK : IsKappaSmall K κ) (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  obtain ⟨M, e, hMq, hMτ, he⟩ := hSmall
  exact IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory
    (isIndKappaAccessible_iff.1 hAcc) hτ hτ₀ hκτ
    ⟨M, hMq, e, hMτ, he.categoricalEquivalences⟩ hK c hc hBase

end HigherToposTheory
