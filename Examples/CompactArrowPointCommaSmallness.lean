module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowPointCommaSmallness

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# A common relative compactness rank for two finite display maps

The four-point family and the map from the empty space used as the base
change in the moving compact-arrow example have a common rank.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

/-- The two concrete display maps to the point have a common regular rank
above every requested cutoff. -/
theorem moving_display_maps_commonRank (μ : Cardinal.{0}) :
    let f : Y.Edge V U := spacesEdgeOfHom
      (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ μ ≤ τ ∧
      SSet.yonedaEquiv.symm arrow.edge ∈ relativelyKappaCompactArrows Y τ ∧
      SSet.yonedaEquiv.symm f.edge ∈ relativelyKappaCompactArrows Y τ := by
  intro f
  let q := identityGeometricMorphism isInfinityTopos_spaces.{0}
  have hq : q.inverseImage = 𝟙 Y := identityGeometricMorphism_inverseImage _
  obtain ⟨τ, hτ, hμ, hBound⟩ := exists_common_relativeCompactRank_compactConstants q U μ
  have hA : q.inverseImage.app (op ⦋0⦌) A = A := by rw [hq]; rfl
  have hV : q.inverseImage.app (op ⦋0⦌) V = V := by rw [hq]; rfl
  exact ⟨τ, hτ, hμ,
    hBound A (isCompactObject_of_finite_discreteKan (Fin 4)) (arrow.ofEq hA.symm rfl),
    hBound V (isCompactObject_of_finite_discreteKan PEmpty) (f.ofEq hV.symm rfl)⟩

end HigherToposTheory.Examples.CompactArrowPointComma
