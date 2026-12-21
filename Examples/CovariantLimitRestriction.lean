module

import HigherToposTheory.Chapter5.CovariantLimitRestriction
import HigherToposTheory.Chapter3.MappingSimplexRelativeNerve
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-! Over the walking arrow, the relative nerve of a point mapping to
true in the discrete two-point space gives a moving left fibration.
Restrict its classified limiting cone to the original initial vertex. -/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.CovariantLimitRestriction HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheoryExamples.CovariantLimitRestriction

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool
private def family : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (SSet.const true : Point ⟶ Two)

private theorem kan_values (j : Fin 2) : (family.obj j).KanComplex := by
  fin_cases j
  · exact kanComplex_const _
  · exact kanComplex_const _

private abbrev walk := (Δ[1] : SSet.{0})
private abbrev first : (Δ[0] : SSet.{0}) ⟶ walk :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
private abbrev last : (Δ[0] : SSet.{0}) ⟶ walk :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
private abbrev p := relativeNerveOrdinalProjection family

private theorem left_p : leftFibrations p := by
  change leftFibrations (relativeNerveProjection (relativeNerveOrdinalDiagram family) ≫
    (stdSimplex.isoNerve 1).inv)
  exact leftFibrations.comp_mem _ _
    (leftFibrations_relativeNerveProjection _ (fun j ↦ kan_values j.down)) (leftFibrations.of_isIso _)

private theorem covariantFirst :
    covariantHEquivalences walk (Over.homMk first rfl :
      Over.mk (first ≫ 𝟙 walk) ⟶ Over.mk (𝟙 walk)) :=
  covariantHEquivalences_of_isLeftAnodyne _
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex 1))

private abbrev l := SSet.uliftFunctor.{1,0}
private def diagram : l.obj walk ⟶ spaces.{0} := smallLeftFibrationDiagram p

/-- The two original vertex fibers differ, and edge transport chooses
the true vertex of the latter. -/
example :
    Nonempty (Point ≅ pullback p first) ∧ Nonempty (Two ≅ pullback p last) ∧
      (family.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app (op ⦋0⦌) PUnit.unit =
        true :=
  ⟨⟨relativeNerveOrdinalFiberIso family 0⟩, ⟨relativeNerveOrdinalFiberIso family 1⟩, rfl⟩

/-- The original section test applies to the moving left fibration. -/
example : HasSimplicialHomotopyInverse (sectionSpaceRestriction first p (𝟙 walk)) :=
  (isSectionEquivalence_homMk_iff first (𝟙 walk)).1
    ((covariantHEquivalences_iff_isSectionEquivalence _).1 covariantFirst) p left_p

/-- The original restriction of the classified limiting cone keeps its
apex and restricts its base along the original first coface. -/
example :
    ∃ q : simplicialLeftCone (l.obj walk) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app (l.obj walk) ≫ q = diagram ∧
      IsLimitDiagram q ∧ IsLimitDiagram (restrictLimitCone (l.map first) q) ∧
      simplicialLeftConePoint.app (l.obj (Δ[0] : SSet.{0})) ≫ restrictLimitCone (l.map first) q =
        simplicialLeftConePoint.app (l.obj walk) ≫ q ∧
      simplicialLeftConeDiagram.app (l.obj (Δ[0] : SSet.{0})) ≫ restrictLimitCone (l.map first) q =
        l.map first ≫ diagram := by
  let : FunctorToTypes.Small.{0} (l.obj walk) := fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces diagram
  have keep := ((covariantHEquivalence_tfae first (𝟙 walk)).out 1 3).1 covariantFirst
  refine ⟨q, hq, hlim, keep diagram q ?_ hlim, restrictLimitCone_apex _ _, ?_⟩
  · rw [hq, l.map_id, Category.id_comp]
  · rw [restrictLimitCone_diagram, hq]

end

end HigherToposTheoryExamples.CovariantLimitRestriction
