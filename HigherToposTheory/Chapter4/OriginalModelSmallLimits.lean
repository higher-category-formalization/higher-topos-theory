module

public import HigherToposTheory.Chapter4.OriginalModelOppositeLimits
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem

/-!
# HTT Corollary 4.2.4.8: small limits in the nerve of the bifibrant objects

Apply (1) → (2) of Theorem 4.2.4.1 to the opposite strict cocones in the
small full subcategories. This recognizes the original bifibrant cone,
without requiring a combinatorial model structure on the opposite category.
The injective diagram comparison then gives an extension of the supplied
simplicial map itself, not just of its strict representative.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

namespace HigherToposTheory.OriginalModelSmallColimits

universe u

section Model

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]
  (hA : IsSimplicialModelCategory.{u} A)
  (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
  (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)

include hA hI₀ hJ₀

/-- An injectively fibrant diagram's strict homotopy limit cone with
bifibrant values and apex gives a limit in the coherent nerve. -/
theorem injectiveLimitNerveTest : InjectiveLimitNerveTest A :=
  injectiveLimitNerveTest_of_forwardCoconeRecognition
    (fun hK d hI ↦ (StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit
      hK d hI).2) hA I₀ J₀ hI₀ hJ₀

/-- The limit half of HTT 4.2.4.8 for the nerve of an ordinary small index. -/
theorem exists_ordinary_limitDiagram (I : Type u) [SmallCategory I]
    (d : (SSet.uliftFunctor.{u+1,u}).obj (nerve I) ⟶ modelBifibrantNerve A) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve I)) ⟶ modelBifibrantNerve A,
      simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q :=
  exists_ordinary_limitDiagram_of_injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀
    (injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀) I d

/-- HTT 4.2.4.8, limit half: every small diagram in the coherent nerve of
bifibrant objects of a combinatorial simplicial model category admits a limit. -/
theorem exists_small_limitDiagram {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ modelBifibrantNerve A) :
    ∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  exists_small_limitDiagram_of_injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀
    (injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀) p

end Model

/-- The absolute marked model gives small limits for the supplied diagrams
in `Cat∞`, without any recognition or model-structure hypothesis. -/
theorem exists_small_limitDiagram_catInfinity
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  exists_small_limitDiagram_catInfinity_of_forwardCoconeRecognition
    (fun hK d hI ↦ (StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit
      hK d hI).2) p

end HigherToposTheory.OriginalModelSmallColimits
