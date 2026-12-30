module

import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Converse
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.EquivalencePullbackSquares

/-! The identity geometric morphism gives a representable universal arrow. -/

open CategoryTheory SSet LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms

universe u

namespace HigherToposTheory

example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    let π := geometricMorphismId hX
    IsUniversalLTopSheafMorphism
      (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)) := by
  intro π
  refine (universal_and_smallFibers_of_representableByEtaleMorphism ?_).1
  exact ⟨X, X, π, isEtale_geometricMorphismId hX, AreHomotopic.refl _⟩

/-- A single mismatch across a base change prevents étale representability.
If the bottom edge is an equivalence, a pullback forces the top edge to be one too. -/
example {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (bottom : IsEquivalenceEdge (SSet.ι₁ ≫ inducedLTopSquare f α))
    (top : ¬ IsEquivalenceEdge (SSet.ι₀ ≫ inducedLTopSquare f α)) :
    ¬ IsUniversalLTopSheafMorphism α ∧ ¬ IsRepresentableByEtaleMorphism α := by
  have fail : ¬ IsUniversalLTopSheafMorphism α := by
    intro h
    exact top ((isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ bottom).mp
      ((isUniversalLTopSheafMorphism_iff α).mp h X Y f))
  exact ⟨fail, fun h ↦ fail (universal_and_smallFibers_of_representableByEtaleMorphism h).1⟩

end HigherToposTheory
