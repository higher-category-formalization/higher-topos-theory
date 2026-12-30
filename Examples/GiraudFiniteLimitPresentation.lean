module

import HigherToposTheory.Chapter6.GiraudFiniteLimitPresentation
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresheafGiraudPointwise
import HigherToposTheory.Chapter6.PresheafGiraudUniversality
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits

open CategoryTheory SSet
open HigherToposTheory
open scoped Simplicial

/-! HTT Proposition 6.1.5.3 for the ∞-category `X = P(Δ¹)` of presheaves of small spaces on the
walking arrow, in the universe `SSet.{1}` of the printed statement (small means `0`-small). The
four Giraud axioms are discharged by the Book's results on presheaves: presentability in the sense
of HTT Definition 5.5.0.1, universal colimits, disjoint coproducts and effective groupoid objects.
The proposition then gives a small site with finite limits, an accessible left exact localization
onto `X`, and that `X` is an ∞-topos. -/

namespace HigherToposTheory.Examples.GiraudFiniteLimitPresentation

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev X : SSet.{1} := printedPresheaves A

private instance : X.Quasicategory := functorSimplicialSet_quasicategory _ _

private theorem giraud :
    (∃ (C : SSet.{0}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (L : PresheafAmbient.presheaves.{0, 0} C ⟶ X)
        (G : X ⟶ PresheafAmbient.presheaves.{0, 0} C),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{0}, IsKappaContinuousOfSize (L ≫ G) τ) ∧
      IsInfinityTopos.{0, 0} X :=
  exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory
    (isPresentableQuasicategory_printedPresheaves A)
    (printedPresheaves_hasSmallUniversalColimits A)
    (hasDisjointCoproducts_printedPresheaves_original A)
    (isEffectiveGroupoid_printedPresheaves_original A)

/-- `P(Δ¹)` is an accessible left exact localization of presheaves on a small ∞-category with
finite limits, and the localization functor is accessible at a regular cardinal. -/
example : ∃ (C : SSet.{0}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
    ∃ (L : PresheafAmbient.presheaves.{0, 0} C ⟶ X)
      (G : X ⟶ PresheafAmbient.presheaves.{0, 0} C),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
        ∃ τ : Cardinal.{0}, τ.IsRegular ∧ IsKappaContinuousOfSize (L ≫ G) τ := by
  obtain ⟨C, hC, hFin, L, G, hAdj, hG, hLex, τ, hτ⟩ := giraud.1
  exact ⟨C, hC, hFin, L, G, hAdj, hG, hLex, τ, hτ.isRegular, hτ⟩

/-- "In particular, `X` is an ∞-topos": `P(Δ¹)` is an ∞-topos in the sense of HTT
Definition 6.1.0.4, obtained from the Giraud axioms alone. -/
example : IsInfinityTopos.{0, 0} X := giraud.2

end

end HigherToposTheory.Examples.GiraudFiniteLimitPresentation
