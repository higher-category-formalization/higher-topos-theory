module

import HigherToposTheory.Chapter5.WallTerminalActualClosure

/-! Two null triangles on an edge carrying a nonidentity infinite cyclic label. -/

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory HigherToposTheory.NullCellStabilization
open HigherToposTheory.ConnectedWallConverseAssembly
open scoped Simplicial

private abbrev Deck := Multiplicative ℤ

private noncomputable def firstVertex : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.const 1 0 (op ⦋0⦌)

private noncomputable def labeledEdge : (Δ[1] : SSet.{0}) ⟶ BG Deck :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (Multiplicative.ofAdd (1 : ℤ) :
    SingleObj.star Deck ⟶ SingleObj.star Deck))

example : let g := extend (Δ[1] : SSet.{0}) firstVertex 2 (Fin 2) labeledEdge
    let C := homotopyCofiber (coverNormalizedChainComplexMap g (𝟙 (BG Deck)))
    let H := (homotopyCofiber (coverNormalizedChainComplexMap labeledEdge (𝟙 (BG Deck)))).homology 3
    Nonempty (C.homology 3 ≅ H ⊞ (ModuleCat.free (MonoidAlgebra ℤ Deck)).obj (Fin 2)) := by
  dsimp only
  exact ⟨nullCellRelativeConeHomologyIso labeledEdge (𝟙 _) firstVertex 2 (Fin 2) 3 ≪≫
    wallStabilizedConeTerminalHomologyIso (coverNormalizedChainComplexMap labeledEdge (𝟙 _))
      2 ((ModuleCat.free (MonoidAlgebra ℤ Deck)).obj (Fin 2))⟩
