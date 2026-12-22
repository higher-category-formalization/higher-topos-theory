module

public import HigherToposTheory.Chapter4.BifibrantSmallFullHomTests
public import HigherToposTheory.Chapter4.OriginalModelSmallColimitsReduction
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison

/-!
# Limit recognition on the original bifibrant cone

Transport the universal property, not just the cone map, across the index
isomorphism, universe lift and small full subcategory identification. The
only recognition input in the last step is the small, locally Kan statement
of HTT Theorem 4.2.4.1 for strict enriched cones.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The discrete enrichment used for the strict cone is locally Kan. -/
theorem kanComplex_discreteSimplicialIndex (x y : DiscreteSimplicialIndex I) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  let X : discreteSimplicialCategory (Cat.of I) := x
  let Y : discreteSimplicialCategory (Cat.of I) := y
  let hom := (show I from X) ⟶ (show I from Y)
  let e : (X ⟶[SSet.{u}] Y) ≅ (SimplicialObject.const (Type u)).obj hom :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun α ↦ by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      apply ConcreteCategory.hom_ext
      exact DiscreteIndex.restrict α)
  exact LeanFormalizations.Quasicategories.kanComplex_of_iso e.hom

/-- The mapping spaces in the small full subcategory are the model Hom
spaces between actual bifibrant objects. -/
theorem kanComplex_bifibrantSmallFull (hA : IsSimplicialModelCategory.{u} A)
    {T : Set ((modelBifibrantNerve A) _⦋0⦌)} [Small.{u} T] (x y : BifibrantSmallFull T) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  obtain ⟨D, hD⟩ := hA
  exact D.kanComplex_hom hD (smallFullTestObject T x).obj (smallFullTestObject T y).obj

/-- The limit property of the supplied corestriction is precisely that of
the strict enriched cone, with no change of apex or of legs. -/
theorem isLimitDiagram_bifibrantSmallFullCone_iff {F : I ⥤ BifibrantObject A} (c : Cone F)
    (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
    (hT : Set.range ((bifibrantConeNerve c).app (op ⦋0⦌)) ⊆ T)
    (q' : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T) : SSet.{u + 1}))
    (hq' : q' ≫ (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T)).ι =
      bifibrantConeNerve c) :
    IsLimitDiagram q' ↔ IsLimitDiagram (ordinaryStrictCone (bifibrantSmallFullCone c T hT)).nerve := by
  rw [← bifibrantSmallFullCone_nerve_eq_corestriction c T hT q' hq', ← Category.assoc,
    ← isLimitDiagram_iff_postcomp_iso_aux, isLimitDiagram_ulift_iff]
  unfold discreteIndexNerveMap
  rw [← discreteSimplicialNerveIso_hom]
  exact (isLimitDiagram_iff_of_iso (discreteSimplicialNerveIso I) _).symm

namespace OriginalModelSmallColimits

/-- The small locally Kan strict cone theorem suffices for the actual
injective nerve test, including all finite enlargements of the vertex set. -/
theorem injectiveLimitNerveTest_of_strictConeRecognition [IsLocallyPresentable.{u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
    (recognize : ∀ {J C : Type u} [SmallCategory J] [SimplicialCategory J]
      [SmallCategory C] [SimplicialCategory C] {G : EnrichedFunctor SSet.{u} J C}
      (d : StrictEnrichedCone G), (∀ x y : J, (x ⟶[SSet.{u}] y).KanComplex) →
        (∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) →
        letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} Jᵒᵖ)) :=
          hasTerminal_nativePresheaves _
        IsLimitDiagram d.nerve ↔ d.ExhibitsHomotopyLimit) : InjectiveLimitNerveTest A := by
  apply injectiveLimitNerveTest_of_smallFull
  intro I _ _ F hF h c hc hl S hS q' hq'
  let b := pointwiseBifibrantCone h c hc
  let V := Set.range ((bifibrantConeNerve b).app (op ⦋0⦌))
  let := small_vertices_of_uliftIso (uliftLeftConeIso.{u, u + 1} (nerve I))
  let : Small.{u} V := small_range _
  let : Finite S := hS
  let : Small.{u} (V ∪ S : Set _) := small_union V S
  apply (isLimitDiagram_bifibrantSmallFullCone_iff b (V ∪ S) Set.subset_union_left q' hq').2
  apply (recognize _ kanComplex_discreteSimplicialIndex (kanComplex_bifibrantSmallFull hA)).2
  exact bifibrantSmallFullCone_exhibitsHomotopyLimit h (V ∪ S) hA I₀ J₀ hI₀ hJ₀ hF c hc hl
    Set.subset_union_left

end OriginalModelSmallColimits

end HigherToposTheory
