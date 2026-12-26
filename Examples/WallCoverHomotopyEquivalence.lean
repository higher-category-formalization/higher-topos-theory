module

import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import Mathlib.Data.ZMod.Defs

/-!
# Swapping the vertices of a discrete Kan complex

The transposition of the two vertices induces a homotopy equivalence on the actual normalized
chains of its two-sheeted cover.
-/

open CategoryTheory HigherToposTheory Opposite Simplicial SSet

namespace HigherToposTheory.Examples.WallCoverHomotopyEquivalence

private abbrev X : SSet := (Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)

private def transposition : (Bool : Type) ≅ Bool where
  hom := TypeCat.ofHom Bool.not
  inv := TypeCat.ofHom Bool.not
  hom_inv_id := by ext b; cases b <;> rfl
  inv_hom_id := by ext b; cases b <;> rfl

private def swap : X ≅ X := (Functor.const SimplexCategoryᵒᵖ).mapIso transposition

private abbrev G := Multiplicative (ZMod 2)

private def α : X ⟶ BG G := SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

example :
    swap.hom.app (op ⦋0⦌) true = false ∧
      ∃ e : HomotopyEquiv (coverNormalizedChainComplex (swap.hom ≫ α)) (coverNormalizedChainComplex α),
        e.hom = coverNormalizedChainComplexMap swap.hom α := by
  let : X.KanComplex := kanComplex_const Bool
  have hf : simplicialGeometricWeakEquivalences swap.hom :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map swap.hom).2 inferInstance
  exact ⟨rfl, exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hf α⟩

end HigherToposTheory.Examples.WallCoverHomotopyEquivalence
