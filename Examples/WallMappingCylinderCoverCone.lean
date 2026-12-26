module

import HigherToposTheory.Chapter5.WallMappingCylinderCoverCone
import Mathlib.Data.ZMod.Defs

/-!
# Folding the two discrete vertices

The original map identifies the two vertices. The cylinder source inclusion
keeps them distinct, and its actual covered cokernel computes the homology of
the normalized covering-chain cone of the fold.
-/

open CategoryTheory Limits HomologicalComplex Opposite Simplicial SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.WallMappingCylinderCoverCone

private abbrev twoPoints : SSet := (Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)

private abbrev point : SSet := (Functor.const SimplexCategoryᵒᵖ).obj (Unit : Type)

private def fold : twoPoints ⟶ point := SSet.const ()

private abbrev G := Multiplicative (ZMod 2)

private def classifier : point ⟶ BG G := SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

example :
    fold.app (op ⦋0⦌) false = fold.app (op ⦋0⦌) true ∧
      (mappingCylinderPair fold).hom.app (op ⦋0⦌) false ≠
        (mappingCylinderPair fold).hom.app (op ⦋0⦌) true ∧
      Nonempty
        ((cokernel (coverNormalizedChainComplexMap (mappingCylinderPair fold).hom
          (cylProj fold ≫ classifier))).homology 1 ≅
            (homotopyCofiber (coverNormalizedChainComplexMap fold classifier)).homology 1) := by
  let : point.KanComplex := kanComplex_const Unit
  refine ⟨rfl, ?_, ⟨mappingCylinderCoverCokernelHomologyIso fold classifier 1⟩⟩
  have hm := (NatTrans.mono_iff_mono_app (mappingCylinderPair fold).hom).1
    inferInstance (op ⦋0⦌)
  intro h
  cases (mono_iff_injective _).1 hm h

end HigherToposTheory.Examples.WallMappingCylinderCoverCone
