module

public import HigherToposTheory.Chapter6.GiraudTopos
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# HTT Proposition 6.1.5.3 with presentability as in Definition 5.5.0.1

[HTT Proposition 6.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=583) (April 9, 2017,
printed p. 565). Let `X` be an ∞-category satisfying the ∞-categorical Giraud axioms:

1. `X` is presentable;
2. colimits in `X` are universal;
3. coproducts in `X` are disjoint;
4. every groupoid object of `X` is effective.

Then there are a small ∞-category `C` which admits finite limits and an accessible left exact
localization functor `P(C) → X`. In particular, `X` is an ∞-topos.

Here `X : SSet.{u + 1}` and small means `u`-small, so presentability is the Book's
`IsPresentableQuasicategory` (HTT Definition 5.5.0.1). For such `X` it agrees with the literal
definition through `Ind_κ` (HTT Definition 5.4.2.1) by `isPresentableQuasicategory_iff_isIndAccessible`.
That literal form is the hypothesis of the construction `isInfinityTopos_of_giraud` and
`GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization` in `Chapter6/GiraudTopos`, which
follows the printed proof: Proposition 5.4.7.4 chooses the rank `τ` and the small site of
`τ`-compact objects closed under finite limits, the reflector `P(C) → Ind_τ(C)` is the localization,
and Proposition 6.1.5.2 makes it left exact.

## Erratum in the printed proof

The printed proof opens with "Let `X` be an ∞-topos". That is the conclusion. The proof uses only
that `X` satisfies (i)–(iv), and the statement here assumes exactly that. See the
[erratum](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3344).

## Main statements

* `exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory`: HTT Proposition 6.1.5.3,
  both the presentation and "in particular, `X` is an ∞-topos".
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

/-- `IsPresentableQuasicategory` (HTT Definition 5.5.0.1) gives the literal `Ind_κ`-presentation
used by `Chapter6/GiraudTopos`, for `X` in the universe `SSet.{u + 1}`. -/
private theorem isIndPresentableQuasicategory_of_isPresentableQuasicategory {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    IsIndPresentableQuasicategory.{u, 0} X := by
  obtain ⟨⟨κ, hκ, C₀, hC₀, e, he⟩, hColim⟩ := isPresentableQuasicategory_iff_isIndAccessible.1 hX
  exact ⟨⟨κ, hκ, isKappaAccessibleQuasicategoryInAmbient_iff.2 ⟨C₀, hC₀, e, he⟩⟩, hColim⟩

/-- **HTT Proposition 6.1.5.3.** Let `X` be an ∞-category satisfying the ∞-categorical Giraud
axioms: (i) `X` is presentable (HTT Definition 5.5.0.1), (ii) colimits in `X` are universal,
(iii) coproducts in `X` are disjoint, and (iv) every groupoid object of `X` is effective. Then there
are a small ∞-category `C` which admits finite limits (its opposite admits finite colimits) and an
accessible left exact localization `L : P(C) → X`: `L` is left exact and has a fully faithful right
adjoint `G`, and the localization functor `L ≫ G` of `P(C)` preserves small `τ`-filtered colimits
for some small regular cardinal `τ`. In particular, `X` is an ∞-topos (HTT Definition 6.1.0.4).

The printed proof opens with "Let `X` be an ∞-topos", which is the conclusion; as corrected in Hub
erratum #3344, the proof assumes only (i)–(iv), and so does this statement. -/
theorem exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniversal : HasSmallUniversalColimits.{u + 1, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    (∃ (C : SSet.{u}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (L : PresheafAmbient.presheaves.{u, 0} C ⟶ X)
        (G : X ⟶ PresheafAmbient.presheaves.{u, 0} C),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ G) τ) ∧
      IsInfinityTopos.{u, 0} X :=
  have hInd := isIndPresentableQuasicategory_of_isPresentableQuasicategory hX
  ⟨GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization hInd hUniversal hDisjoint
      hEffective,
    isInfinityTopos_of_giraud hInd hUniversal hDisjoint hEffective⟩

end HigherToposTheory
