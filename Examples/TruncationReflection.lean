module

import HigherToposTheory.Chapter5.TruncationReflectionUnits
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.TruncationReflection
open scoped Simplicial

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev first : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev last : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem interval_subterminal (x : I _⦋0⦌) : IsTruncatedObject (-1) x := by
  intro y
  rw [isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso y x).hom)]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  by_cases h : i ≤ j
  · exact isHomotopyTruncated_of_isTerminal
      (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex h) _
  · let : IsEmpty ((LeanFormalizations.Quasicategories.rightMappingSpace
        (stdSimplex.obj₀Equiv.symm i) (stdSimplex.obj₀Equiv.symm j)) _⦋0⦌) :=
      ⟨fun z ↦ h ((LeanFormalizations.Quasicategories.nonempty_rightMappingSpace_stdSimplex_vertices_iff
        i j).1 ⟨z⟩)⟩
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (stdSimplex.obj₀Equiv.symm i) (stdSimplex.obj₀Equiv.symm j) :
          SSet.{0}).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact isHomotopyTruncated_of_isEmpty (le_refl (-1 : ℤ))

private def movingSource : I ⟶ (truncatedObjects (-1) I : SSet.{0}) :=
  Subcomplex.lift (𝟙 I) (range_le_fullSubcategory_of_vertices _ _ interval_subterminal)

private theorem movingSource_inc :
    movingSource ≫ (truncatedObjects (-1) I).ι = 𝟙 I :=
  Subcomplex.lift_ι _ _

/-- The moving source crosses the original interval. Its distinct vertices both survive
the inclusion, and on the whole interval its restricted unit recovers the original
degree `-2` unit cylinder. -/
example :
    ∃ L : I ⟶ (truncatedObjects (-2) I : SSet.{0}),
      ∃ η : AdjunctionUnitTransformation L (truncatedObjects (-2) I).ι,
        η.IsUnit ∧ (restrictUnit (by decide : (-2 : ℤ) ≤ -1) η).IsUnit ∧
        movingSource.app (op ⦋0⦌) first ≠ movingSource.app (op ⦋0⦌) last ∧
        (movingSource ▷ I) ≫ (restrictUnit (by decide : (-2 : ℤ) ≤ -1) η).h ≫
          (truncatedObjects (-1) I).ι = η.h := by
  let : (truncatedObjects (-1) I : SSet.{0}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, η, hη⟩ := exists_negTwo_unit
    ⟨last, (SimplicialMap.isHFinal_iff_isFinal last).2
      LeanFormalizations.Quasicategories.isFinal_stdSimplexOne_one⟩
  refine ⟨L, η, hη, restrictUnit_isUnit (by decide) η hη, ?_, ?_⟩
  · intro he
    have hd := congrArg ((truncatedObjects (-1) I).ι.app (op ⦋0⦌)) he
    change (movingSource ≫ (truncatedObjects (-1) I).ι).app (op ⦋0⦌) first =
      (movingSource ≫ (truncatedObjects (-1) I).ι).app (op ⦋0⦌) last at hd
    rw [movingSource_inc] at hd
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hd)
  · rw [restrictUnit_along_diagram, movingSource_inc, id_whiskerRight, Category.id_comp]
