module

public import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
public import HigherToposTheory.Chapter4.OriginalModelOppositeLimits
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import HigherToposTheory.Chapter4.OriginalModelSmallLimits

/-!
# Small limits and colimits in `N(A°)` from HTT Theorem 4.2.4.1

[HTT Corollary 4.2.4.8, p. 260](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=278).
Let `A` be a combinatorial simplicial model category. Then the ∞-category
`N(A°)` admits small limits and small colimits.

The printed proof reduces a diagram `K → N(A°)` to the nerve of an ordinary
small category by Proposition 4.2.3.14. It then represents the diagram by a
strict diagram, using Proposition 4.2.4.4. Finally it recognizes a strict
homotopy (co)limit as a (co)limit in `N(A°)` by Theorem 4.2.4.1.

Proposition 4.2.4.4 is false as printed. Its use is replaced by the ordinary-index
comparison `OriginalOrdinaryStrictModelComparison`. The other steps are in
`OriginalModelSmallColimits`, which proves both halves of the corollary from the
two Theorem 4.2.4.1 tests `ProjectiveColimitNerveTest A` and
`InjectiveLimitNerveTest A`.

Both tests are proved on `main` from Theorem 4.2.4.1
(`StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit`, the
proof of `homotopyColimitRecognition`), at the universe of the morphisms of `A`:
`OriginalModelSmallColimits.projectiveColimitNerveTest` for colimits and
`OriginalModelSmallColimits.injectiveLimitNerveTest`, which applies the theorem to
the opposites of lifted strict cones in small full simplicial subcategories, for
limits. Both uses need only the implication (1) ⇒ (2). This file combines them.
`isColimitDiagram_bifibrantSmallFullCocone_iff` identifies the colimit property of a
corestricted cocone with that of the strict cocone lifted to the full subcategory
spanned by its vertices and finitely many more objects.

## Main results

* `exists_small_limit_and_colimitDiagrams`: HTT Corollary 4.2.4.8 for every
  combinatorial simplicial model category (Definition A.2.6.1 and
  `IsSimplicialModelCategory`).
  Every diagram `p : K → N(A°)` on a simplicial set with small simplices extends
  to a limit diagram on the left cone and to a colimit diagram on the right cone.
  Both extensions restrict to `p` itself.
* `exists_small_limitDiagram_catInfinity`, `exists_small_colimitDiagram_catInfinity`:
  the same for `Cat∞` through its absolute marked simplicial model (§3.3.3).
* `largeCatInfinity_hasSmallLimits`: `\widehat{Cat}_∞` admits small limits, in the
  form used by HTT Theorem 5.5.3.18.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

section SmallFull

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- Postcomposition with an isomorphism preserves and reflects colimit diagrams. -/
private theorem isColimitDiagram_postcomp_iso_iff {K X Y : SSet.{u + 1}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    oppositeCoconeDiagram_postcomp]
  exact (isLimitDiagram_iff_postcomp_iso_aux _ (SSet.opFunctor.mapIso e)).symm

/-- The colimit property of a corestriction of the original cocone to a small
full subcategory is that of the strict enriched cocone lifted to that
subcategory, with the same apex and legs. -/
theorem isColimitDiagram_bifibrantSmallFullCocone_iff {F : I ⥤ BifibrantObject A}
    (c : Cocone F) (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
    (hT : Set.range ((bifibrantCoconeNerve c).app (op ⦋0⦌)) ⊆ T)
    (q' : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T) : SSet.{u + 1}))
    (hq' : q' ≫ (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T)).ι =
      bifibrantCoconeNerve c) :
    IsColimitDiagram q' ↔
      IsColimitDiagram (ordinaryStrictCocone (bifibrantSmallFullCocone c T hT)).nerve := by
  rw [← bifibrantSmallFullCocone_nerve_eq_corestriction c T hT q' hq', ← Category.assoc,
    isColimitDiagram_postcomp_iso_iff, isColimitDiagram_ulift_iff]
  unfold discreteIndexNerveMap
  rw [← discreteSimplicialNerveIso_hom]
  exact (isColimitDiagram_iff_of_iso (discreteSimplicialNerveIso I) _).symm

end SmallFull

open OriginalModelSmallColimits

section Model

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- **HTT Corollary 4.2.4.8.** For a combinatorial simplicial model category `A`,
every small diagram in `N(A°)` has a limit and a colimit. Each extension
restricts to the given diagram. -/
theorem exists_small_limit_and_colimitDiagrams
    (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve A) :
    (∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone K ⟶ modelBifibrantNerve A,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q) := by
  let := hcomb.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := hcomb.exists_generators
  exact ⟨exists_small_limitDiagram_of_injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀
      (injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀) p,
    exists_small_colimitDiagram_of_projectiveColimitNerveTest hA I₀ J₀ hI₀ hJ₀
      (projectiveColimitNerveTest hA I₀ J₀ hI₀ hJ₀) p⟩

end Model

section CatInfinity

open MarkedSSet CatInfinityMarkedModel

noncomputable local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

/-- Small colimits in `Cat∞`: Corollary 4.2.4.8 for the absolute marked
simplicial model. -/
theorem exists_small_colimitDiagram_catInfinity
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialRightCone K ⟶ catInfinity.{u},
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  obtain ⟨M, hC, hW, _, hF, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory SharpEnrichment.{u} := M
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact exists_small_colimitDiagram_catInfinity_of_projectiveColimitNerveTest hC hW hF
    (projectiveColimitNerveTest (absoluteMarked_isSimplicialModelCategory hC hW) I₀ J₀ hI₀ hJ₀) p

/-- Small limits in `Cat∞`: Corollary 4.2.4.8 for the absolute marked simplicial
model. This is `OriginalModelSmallColimits.exists_small_limitDiagram_catInfinity`,
stated next to its colimit counterpart. -/
theorem exists_small_limitDiagram_catInfinity
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  OriginalModelSmallColimits.exists_small_limitDiagram_catInfinity p

/-- `\widehat{Cat}_∞ = Cat∞.{u + 1}` admits limits of `u`-small diagrams. The
statement is the body of the hypothesis `LargeCatInfinityHasSmallLimits` used for
HTT Theorem 5.5.3.18 and Proposition 5.5.7.6. -/
theorem largeCatInfinity_hasSmallLimits
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (p : K ⟶ largeCatInfinity.{u}) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ small_lift.{u + 2, u + 1, u} (K.obj d)
  exact OriginalModelSmallColimits.exists_small_limitDiagram_catInfinity p

end CatInfinity

end HigherToposTheory
