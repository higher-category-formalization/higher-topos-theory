module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativePrismPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereSourceCocone
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! Feed the original sphere cocone legs to the proved marked prism receiver. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison HoyoisDegreeZero LocalModelStructure VerdierClasses

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u})

/-- The raw path chart enters the exact strict marked sphere cocone. -/
def nativePrismSpherePaths
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (A : NativePrismPathCoordinates (K := K) z) :
    MarkedRawSourcePaths K A.point (z := z) :=
  MarkedRawSourcePaths.ofChart K A.point A.paths

/-- Compare the raw sphere cocone with the compact probe in its larger
universe. The only compatibility is the equation on the specified legs. -/
def nativePrismSphereColimit_of_comparedLegs
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (A : NativePrismPathCoordinates (K := K) z) (n : ℕ)
    {D : (Marked (A := HypercoverIndex.ObjectClass.split J X) A.cover)ᵒᵖ ⥤ Type (u + 2)} (T : Cocone D) (hT : IsColimit T) :
    let S := originalMarkedRawSphereCocone K A.point n (nativePrismSpherePaths K A)
    let L := CategoryTheory.uliftFunctor.{u + 2, u + 1}
    ∀ (e : (markedSource (A := HypercoverIndex.ObjectClass.split J X) A.cover (n + 1) A.point ⋙ CategoryTheory.uliftFunctor.{u + 1, u}) ⋙ L ≅ D) (i : (L.mapCocone S).pt ≅ T.pt),
      (∀ j, (L.mapCocone S).ι.app j ≫ i.hom = e.hom.app j ≫ T.ι.app j) →
      IsColimit S := by
  intro S L e i hLeg
  let T' := (Cocone.precompose e.hom).obj T
  have hi : L.mapCocone S ≅ T' := Cocone.ext i hLeg
  exact isColimitOfReflects L
    (((IsColimit.precomposeHomEquiv e T).symm hT).ofIsoColimit hi.symm)

/-- The remaining source input is the colimit of the literal raw
sphere cocone at the selected rectified anchor. -/
abbrev NativePrismSphereColimitProvider : Prop :=
  ∀ (z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) (n : ℕ),
    let A := (exists_nativePrismPathCoordinates (K := K) z).some
    Nonempty (IsColimit (originalMarkedRawSphereCocone K A.point n (nativePrismSpherePaths K A)))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
