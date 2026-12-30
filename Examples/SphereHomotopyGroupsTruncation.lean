module

import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.SpacesEffectiveEpimorphisms

/-!
# HTT Lemma 6.5.1.9 for the `0`-truncation of `B(ℤ/2)`

The map `p : B(ℤ/2) ⟶ pt` in the ∞-topos of spaces is a `0`-truncation, and it is not an
equivalence. So HTT Lemma 6.5.1.9 applies to it with `k = n = 0`. For every choice of the
homotopy groups `π₀(B(ℤ/2))` and `π₀(pt)` and every pullback of `π₀(pt)` along `p`, the group
`π₀(B(ℤ/2))` is isomorphic to that pullback.
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.SphereHomotopyGroupsTruncation

/-- The `0`-truncation `B(ℤ/2) ⟶ pt` is not an equivalence, yet it identifies `π₀(B(ℤ/2))` with
the pullback of `π₀(pt)`, for all choices of these groups and of the pullback. -/
example (j : (∂Δ[0 + 1] : SSet.{1}) _⦋0⦌) :
    ¬ IsIso (homMk (spacesEdge (toPt B2))) ∧
    ∃ (t : (simplicialOvercategory
        (SSet.const (spaces.ofKan (KanCat.of B2)) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id _)) t) (w : spaces.{0} _⦋0⦌)
      (r : Edge w (spaces.ofKan (KanCat.of pt)))
      (b' : Edge (overcategoryVertex (Edge.id _)) (overcategoryVertex r))
      (z : spaces.{0} _⦋0⦌) (f' : Edge z (spaces.ofKan (KanCat.of B2))) (g' : Edge z w)
      (σ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0}),
      IsSphereHomotopyGroup 0 j b ∧ IsSphereHomotopyGroup 0 j b' ∧ IsPullbackSquare σ ∧
        IsSquareWithSides σ f' g' (spacesEdge (toPt B2)) r ∧
        Nonempty (HomotopyCategory.mk t ≅ HomotopyCategory.mk (overcategoryVertex f')) := by
  have := spacesAmbient.quasicategory
  have hp : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge) := by
    refine (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2 ⟨?_, fun _ hz ↦
      spacesAmbient.isIso_nativePrecomposition (n := 0) _
        ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint) hz⟩
    exact ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)
  refine ⟨fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h), ?_⟩
  obtain ⟨t, b, hb⟩ := spacesTopos.exists_isSphereHomotopyGroup (spaces.ofKan (KanCat.of B2)) 0 j
  obtain ⟨t', b', hb'⟩ := spacesTopos.exists_isSphereHomotopyGroup (spaces.ofKan (KanCat.of pt)) 0 j
  obtain ⟨w, r, rfl⟩ : ∃ (w : spaces.{0} _⦋0⦌) (r : Edge w (spaces.ofKan (KanCat.of pt))),
      t' = overcategoryVertex r := ⟨_, _, (overcategoryVertex_overVertexEdgeStruct _ t').symm⟩
  obtain ⟨z, f', g', σ, hσ, h⟩ := exists_isPullbackSquare_isSquareWithSides
    spacesTopos.connectivityAmbient.isCartesianFibration (spacesEdge (toPt B2)) r
  exact ⟨t, b, w, r, b', z, f', g', σ, hb, hb', hσ, h,
    spacesTopos.nonempty_iso_pullback_of_isLocalizationMorphism_truncated le_rfl hp hb hb' hσ h⟩

end HigherToposTheory.Examples.SphereHomotopyGroupsTruncation
