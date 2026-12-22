module

public import HigherToposTheory.Chapter4.OriginalModelSmallColimits
public import HigherToposTheory.Chapter4.FullSubcategoryLimitDetection

/-!
# Reducing the HTT Theorem 4.2.4.1 tests to small full subcategories

HTT Corollary 4.2.4.8 is derived in `OriginalModelSmallColimits` from the two
named coherent-nerve cone tests `ProjectiveColimitNerveTest A` and
`InjectiveLimitNerveTest A`. The objects of `A` form a large type, so the
coherent nerve `modelBifibrantNerve A` is not the nerve of a small simplicial
category, and HTT Theorem 4.2.4.1 cannot be applied to it directly.

This file reduces both tests to full simplicial subsets of the coherent nerve
with a small set of vertices. Such a subset is spanned by the vertices of the
strict cone and finitely many further bifibrant objects. The reduction is
`isColimitDiagram_of_forall_finite_fullSubcategory` and
`isLimitDiagram_of_forall_finite_fullSubcategory`.

* `SmallFullProjectiveColimitNerveTest A`: the colimit test, asked only for
  the corestriction of the strict cocone to each such full subcategory.
* `SmallFullInjectiveLimitNerveTest A`: the same form of the limit test.
* `projectiveColimitNerveTest_of_smallFull`,
  `injectiveLimitNerveTest_of_smallFull`: the reduced tests imply the
  original tests.
* `exists_small_colimitDiagram_of_smallFullProjectiveColimitNerveTest`,
  `exists_small_limitDiagram_of_smallFullInjectiveLimitNerveTest`: the two
  halves of Corollary 4.2.4.8 from the reduced tests.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory.OriginalOrdinaryStrictModelComparison
open scoped Simplicial

universe u

namespace HigherToposTheory.OriginalModelSmallColimits

section Tests

variable (A : Type (u + 1)) [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The colimit half of HTT Theorem 4.2.4.1, asked on small full subcategories.
For a strict cocone as in `ProjectiveColimitNerveTest A` and a finite set `S` of
bifibrant objects, the cocone corestricted to the full subcategory spanned by
its vertices and `S` is a colimit diagram there. -/
@[expose] def SmallFullProjectiveColimitNerveTest : Prop :=
  ∀ (I : Type u) [SmallCategory I] [HasColimitsOfShape I A] (F : I ⥤ A),
    projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F) →
    ∀ (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cocone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      WeakEquivalence (colimit.desc F c) →
      ∀ S : Set ((modelBifibrantNerve.{u, u + 1, u} A) _⦋0⦌), S.Finite →
      ∀ q' : simplicialJoin ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))
          (Δ[0] : SSet.{u + 1}) ⟶ (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A)
            (vertexObjectProperty (Set.range
              ((bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)).app (op ⦋0⦌)) ∪ S)) :
              SSet.{u + 1}),
        q' ≫ (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A) _).ι =
          bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc) →
        IsColimitDiagram q'

/-- The limit half of HTT Theorem 4.2.4.1, asked on small full subcategories.
For a strict cone as in `InjectiveLimitNerveTest A` and a finite set `S` of
bifibrant objects, the cone corestricted to the full subcategory spanned by its
vertices and `S` is a limit diagram there. -/
@[expose] def SmallFullInjectiveLimitNerveTest : Prop :=
  ∀ (I : Type u) [SmallCategory I] [HasLimitsOfShape I A] (F : I ⥤ A),
    IsInjectivelyFibrant F →
    ∀ (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cone F)
      (hc : IsCofibrant c.pt ∧ IsFibrant c.pt),
      IsHomotopyLimit c →
      ∀ S : Set ((modelBifibrantNerve.{u, u + 1, u} A) _⦋0⦌), S.Finite →
      ∀ q' : simplicialJoin (Δ[0] : SSet.{u + 1})
          ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
            (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A)
              (vertexObjectProperty (Set.range
                ((bifibrantConeNerve (pointwiseBifibrantCone h c hc)).app (op ⦋0⦌)) ∪ S)) :
              SSet.{u + 1}),
        q' ≫ (fullSubcategory (modelBifibrantNerve.{u, u + 1, u} A) _).ι =
          bifibrantConeNerve (pointwiseBifibrantCone h c hc) →
        IsLimitDiagram q'

variable {A}

/-- The colimit test on small full subcategories gives the colimit test. -/
theorem projectiveColimitNerveTest_of_smallFull
    (hA : SmallFullProjectiveColimitNerveTest A) : ProjectiveColimitNerveTest A := by
  intro I _ _ F hF h c hc hw
  exact isColimitDiagram_of_forall_finite_fullSubcategory _
    (fun S hS q' hq' ↦ hA I F hF h c hc hw S hS q' hq')

/-- The limit test on small full subcategories gives the limit test. -/
theorem injectiveLimitNerveTest_of_smallFull
    (hA : SmallFullInjectiveLimitNerveTest A) : InjectiveLimitNerveTest A := by
  intro I _ _ F hF h c hc hl
  exact isLimitDiagram_of_forall_finite_fullSubcategory _
    (fun S hS q' hq' ↦ hA I F hF h c hc hl S hS q' hq')

end Tests

section Corollary

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]

/-- HTT Corollary 4.2.4.8, colimit half, from the colimit test on small full
subcategories: every diagram `K ⟶ N(A°)` on a simplicial set with small
simplices extends to a colimit diagram. -/
theorem exists_small_colimitDiagram_of_smallFullProjectiveColimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : SmallFullProjectiveColimitNerveTest A)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialRightCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q :=
  exists_small_colimitDiagram_of_projectiveColimitNerveTest hA I₀ J₀ hI₀ hJ₀
    (projectiveColimitNerveTest_of_smallFull hTest) p

/-- HTT Corollary 4.2.4.8, limit half, from the limit test on small full
subcategories: every diagram `K ⟶ N(A°)` on a simplicial set with small
simplices extends to a limit diagram. -/
theorem exists_small_limitDiagram_of_smallFullInjectiveLimitNerveTest
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (hTest : SmallFullInjectiveLimitNerveTest A)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve.{u,u+1,u} A) :
    ∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve.{u,u+1,u} A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  exists_small_limitDiagram_of_injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀
    (injectiveLimitNerveTest_of_smallFull hTest) p

end Corollary

end HigherToposTheory.OriginalModelSmallColimits
