module

import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace StrictFilteredRightConeExamples

noncomputable section

private abbrev Two := (SimplicialObject.const Type).obj Bool
private abbrev Point := (SimplicialObject.const Type).obj PUnit

private def collapse : Two ⟶ Point := SSet.const PUnit.unit

private def truncateStage (n : ℕ) : Fin 2 :=
  ⟨min n 1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def stages : ℕ ⥤ SSet.{0} :=
  (show Monotone truncateStage from fun _ _ h ↦ min_le_min_right _ h).functor ⋙
    ComposableArrows.mk₁ collapse

private theorem stages_kan (n : ℕ) : (stages.obj n).KanComplex := by
  change SSet.KanComplex ((ComposableArrows.mk₁ collapse).obj (truncateStage n))
  generalize truncateStage n = j
  fin_cases j
  · exact kanComplex_const Bool
  · exact kanComplex_const PUnit

-- The first stage is a discrete two-point space. The transition to the
-- next stage identifies both vertices in the discrete one-point space.
example : (stages.map (homOfLE (show (0 : ℕ) ≤ 1 by decide))).app (op ⦋0⦌) false = PUnit.unit :=
  rfl

private abbrev c := colimit.cocone stages

example : leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection c)
    (simplicialRightConeDiagram.app (nerve ℕ))) :=
  leftAnodyneExtensions_relativeNerveRightConeBase_colimit stages stages_kan

-- The actual apex fiber is the simplicial colimit, and the map there from
-- the actual base pullback is a geometric weak equivalence.
example : colimit stages ≅ pullback (relativeNerveRightConeProjection c)
    (simplicialRightConePoint.app (nerve ℕ)) :=
  relativeNerveRightConeApexIso c

example : simplicialGeometricWeakEquivalences (relativeNerveRightConeBaseToApex c) :=
  simplicialGeometricWeakEquivalences_relativeNerveRightConeBaseToApex_colimit stages

private abbrev emptyStages : ℕ ⥤ SSet.{0} :=
  (Functor.const ℕ).obj ((SimplicialObject.const Type).obj Empty)

private def pointIsTerminal : IsTerminal Point :=
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const PUnit.unit) fun _ f ↦ by
    ext d x
    exact Subsingleton.elim (_ : PUnit) _

private def emptyToPoint : Cocone emptyStages where
  pt := Point
  ι.app _ := pointIsTerminal.from _
  ι.naturality _ _ _ := pointIsTerminal.hom_ext _ _

-- A cocone from empty stages to a point fails the same right-cone test.
example : ¬ leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection emptyToPoint)
    (simplicialRightConeDiagram.app (nerve ℕ))) := by
  intro h
  have hW := (leftAnodyneExtensions_relativeNerveRightConeBase_iff emptyToPoint
    (fun _ ↦ kanComplex_const Empty) (kanComplex_const PUnit)).1 h
  have hp : HigherToposTheory.IsWeaklyContractible Point :=
    (HigherToposTheory.isWeaklyContractible_iff_of_iso
      (stdSimplex.isTerminalObj₀.uniqueUpToIso pointIsTerminal)).1
        (isWeaklyContractible_stdSimplex ⦋0⦌)
  obtain ⟨x⟩ := ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW).2 hp).nonempty
  let x : RelativeNerve.Simplex emptyStages 0 := x
  exact (SSet.yonedaEquiv (x.value (Fin.last 0)) : Empty).elim

end

end StrictFilteredRightConeExamples
