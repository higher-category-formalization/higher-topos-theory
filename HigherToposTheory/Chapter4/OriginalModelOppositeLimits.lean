module

public import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel

/-!
# Limits from the forward cocone implication of HTT 4.2.4.1

For the limit half of Corollary 4.2.4.8 it suffices to recognize colimits
on the actual opposite of each small full lift. Neither the converse
implication nor a model structure on the opposite of the ambient model
category is required.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- Detect the limit property of the original cone using colimits of
opposite enriched cocones. This change of variance needs no local Kan
hypothesis: both change-of-nerve maps are isomorphisms. -/
theorem isLimitDiagram_bifibrantConeNerve_of_opposite {I : Type u} [SmallCategory I]
    {F : I ⥤ BifibrantObject A} (c : Cone F)
    (h : ∀ (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
      (hT : Set.range ((bifibrantConeNerve c).app (op ⦋0⦌)) ⊆ T),
      IsColimitDiagram (ordinaryStrictCone (bifibrantSmallFullCone c T hT)).opposite.nerve) :
    IsLimitDiagram (bifibrantConeNerve c) := by
  apply isLimitDiagram_of_forall_finite_fullSubcategory
  intro S hS q' hq'
  let V := Set.range ((bifibrantConeNerve c).app (op ⦋0⦌))
  let := small_vertices_of_uliftIso (uliftLeftConeIso.{u, u + 1} (nerve I))
  let : Small.{u} V := small_range _
  let : Finite S := hS
  let : Small.{u} (V ∪ S : Set _) := small_union V S
  apply (isLimitDiagram_bifibrantSmallFullCone_iff c (V ∪ S) Set.subset_union_left q' hq').2
  let d := ordinaryStrictCone (bifibrantSmallFullCone c (V ∪ S) Set.subset_union_left)
  let eI := StrictEnrichedCone.nerveDoubleOppositeIso (DiscreteSimplicialIndex I)
  let eC := StrictEnrichedCone.nerveDoubleOppositeIso (BifibrantSmallFull (V ∪ S))
  apply (isLimitDiagram_iff_of_iso eI.symm (oppositeCoconeDiagram d.opposite.nerve ≫ eC.hom)).1
  apply (isLimitDiagram_iff_postcomp_iso_aux _ eC).1
  exact (isColimitDiagram_iff_isLimitDiagram_opposite _).1 (h _ Set.subset_union_left)

namespace OriginalModelSmallColimits

variable (recognize : ∀ {J C : Type u} [SmallCategory J] [SimplicialCategory J]
    [SmallCategory C] [SimplicialCategory C] {G : EnrichedFunctor SSet.{u} J C},
    (∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) → (d : StrictEnrichedCocone G) →
    (∀ x y : J, (x ⟶[SSet.{u}] y).KanComplex) →
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} J)) :=
      hasTerminal_nativePresheaves _
    d.ExhibitsHomotopyColimit → IsColimitDiagram d.nerve)

include recognize

/-- Only the forward implication (1) to (2) on strict cocones is needed
for the injective test. Both local Kan conditions are supplied here. -/
theorem injectiveLimitNerveTest_of_forwardCoconeRecognition [IsLocallyPresentable.{u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A) :
    InjectiveLimitNerveTest A := by
  intro I _ _ F hF h c hc hl
  apply isLimitDiagram_bifibrantConeNerve_of_opposite
  intro T _ hT
  exact recognize (fun x y ↦ kanComplex_bifibrantSmallFull hA y.unop x.unop)
    (ordinaryStrictCone (bifibrantSmallFullCone (pointwiseBifibrantCone h c hc) T hT)).opposite
    (fun x y ↦ kanComplex_discreteSimplicialIndex y.unop x.unop)
    (bifibrantSmallFullCone_exhibitsHomotopyLimit h T hA I₀ J₀ hI₀ hJ₀ hF c hc hl hT)

section AbsoluteMarked

open MarkedSSet CatInfinityMarkedModel

noncomputable local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

/-- Apply the forward cocone theorem to the absolute marked model. The
marked model structure, its generators and the comparison with the
supplied diagram in `Cat∞` are not hypotheses. -/
theorem exists_small_limitDiagram_catInfinity_of_forwardCoconeRecognition
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  obtain ⟨M, hC, hW, _, hF, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory SharpEnrichment.{u} := M
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact exists_small_limitDiagram_catInfinity_of_injectiveLimitNerveTest hC hW hF
    (injectiveLimitNerveTest_of_forwardCoconeRecognition recognize
      (absoluteMarked_isSimplicialModelCategory hC hW) I₀ J₀ hI₀ hJ₀) p

end AbsoluteMarked

end OriginalModelSmallColimits

end HigherToposTheory
