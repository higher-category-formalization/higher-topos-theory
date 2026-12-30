module

import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter4.KanQuillenNerveLimits
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
import HigherToposTheory.Chapter3.CatInfinity

/-!
# Moving examples for HTT Corollary 4.2.4.8

* For the Kan–Quillen model structure, the spans `Point ← Point → Two` whose left
  leg selects either point of `Two` give two different diagrams of shape `N(Λ²₀)`
  in `N(A°)`. Each of them extends to a limit diagram and to a colimit diagram
  that restrict to it. No hypothesis is used.
* The general theorem `exists_small_limit_and_colimitDiagrams` is applied at the
  Kan–Quillen model structure with the Cartesian self-enrichment of simplicial sets,
  for which `isSimplicialModelCategory_kanQuillen` proves SM7 and
  `SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory`
  proves combinatoriality. The same two spans have limit and colimit extensions in
  this `N(A°)`. This enrichment is not the default instance used in the first item
  (see `KanQuillenNerveLimits`), so the two nerves are different simplicial sets.
* In `Cat∞` the two point selections `Point → Two` are different edges. Each of
  them extends to a limit diagram and to a colimit diagram that restrict to it.
  This uses HTT Theorem 4.2.4.1 (`homotopyColimitRecognition`) through
  Corollary 4.2.4.8.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.CombinatorialModelNerveLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

/-- The map `Point → Two` selecting `b`. -/
private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private theorem leg_ne : leg false ≠ leg true := fun h ↦
  Bool.noConfusion (congr($(h).app (Opposite.op ⦋0⦌) (PUnit.unit : Point _⦋0⦌)))

/-- The span `Two ← Point → Point` whose left leg selects `b`. -/
private abbrev movingSpan (b : Bool) : WalkingSpan ⥤ SSet.{0} := span (leg b) (𝟙 Point)

private theorem isCofibrant_sset (X : SSet.{0}) : IsCofibrant X :=
  (isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).2
    ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem movingSpan_bifibrant (b : Bool) (j : WalkingSpan) :
    IsCofibrant ((movingSpan b).obj j) ∧ IsFibrant ((movingSpan b).obj j) := by
  refine ⟨isCofibrant_sset _, ?_⟩
  rcases j with (_ | _ | _)
  · exact (kanQuillen_isFibrant_iff_kanComplex Point).2 inferInstance
  · exact (kanQuillen_isFibrant_iff_kanComplex Two).2 inferInstance
  · exact (kanQuillen_isFibrant_iff_kanComplex Point).2 inferInstance

/-- The moving span as a diagram in `N(A°)` for the Kan–Quillen model structure. -/
private abbrev movingDiagram (b : Bool) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve WalkingSpan) ⟶ modelBifibrantNerve SSet.{0} :=
  bifibrantDiagramNerve (pointwiseBifibrantDiagram (movingSpan b) (movingSpan_bifibrant b))

private instance : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1, 0}).obj (nerve WalkingSpan)) :=
  fun d ↦ small_of_injective (ULift.down_injective : Function.Injective
    (ULift.down : ULift.{1} ((nerve WalkingSpan).obj d) → (nerve WalkingSpan).obj d))

/-- Two different spans of Kan complexes. Each nerve diagram in `N(A°)` has a
colimit and a limit extending it, with no hypothesis. -/
theorem moving_kanQuillen : (movingSpan false).map WalkingSpan.Hom.fst ≠
      (movingSpan true).map WalkingSpan.Hom.fst ∧ ∀ b,
    (∃ q : simplicialRightCone _ ⟶ modelBifibrantNerve SSet.{0},
      simplicialRightConeDiagram.app _ ≫ q = movingDiagram b ∧ IsColimitDiagram q) ∧
    (∃ q : simplicialLeftCone _ ⟶ modelBifibrantNerve SSet.{0},
      simplicialLeftConeDiagram.app _ ≫ q = movingDiagram b ∧ IsLimitDiagram q) :=
  ⟨leg_ne, fun b ↦ ⟨exists_small_colimitDiagram_kanQuillen (movingDiagram b),
    exists_small_limitDiagram_kanQuillen (movingDiagram b)⟩⟩

section CartesianEnrichment

/-- The Cartesian self-enrichment of simplicial sets, for which
`isSimplicialModelCategory_kanQuillen` proves SM7. It replaces the default instance
`SimplicialObject.instSimplicialCategorySSet` in this section. -/
local instance (priority := 2000) cartesianSelfEnrichment :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

/-- The moving span as a diagram in `N(A°)` for the Cartesian self-enrichment. -/
private abbrev cartesianMovingDiagram (b : Bool) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve WalkingSpan) ⟶ modelBifibrantNerve SSet.{0} :=
  bifibrantDiagramNerve (pointwiseBifibrantDiagram (movingSpan b) (movingSpan_bifibrant b))

/-- HTT Corollary 4.2.4.8 in general, `exists_small_limit_and_colimitDiagrams`, at the
concrete combinatorial simplicial model category of simplicial sets with the
Kan–Quillen model structure and the Cartesian self-enrichment. Both moving spans
have a limit and a colimit extending them. -/
theorem moving_kanQuillen_general : ∀ b,
    (∃ q : simplicialLeftCone _ ⟶ modelBifibrantNerve SSet.{0},
      simplicialLeftConeDiagram.app _ ≫ q = cartesianMovingDiagram b ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone _ ⟶ modelBifibrantNerve SSet.{0},
      simplicialRightConeDiagram.app _ ≫ q = cartesianMovingDiagram b ∧ IsColimitDiagram q) :=
  fun b ↦ exists_small_limit_and_colimitDiagrams
    SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory.{0}
    isSimplicialModelCategory_kanQuillen.{0} (cartesianMovingDiagram b)

end CartesianEnrichment

/-- The point selection `b` as an edge of `Cat∞`. -/
private def selection (b : Bool) : Δ[1] ⟶ catInfinity.{0} :=
  ((catInfinity.edgeEquiv ⟨Point, inferInstance⟩ ⟨Two, inferInstance⟩).symm (leg b)).val

private instance : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{1}).obj d) := Finite.of_injective _ stdSimplex.objEquiv.injective
  infer_instance

/-- Two different edges of `Cat∞`. Each of them has a limit and a colimit
extending it. -/
theorem moving_catInfinity : selection false ≠ selection true ∧
    ∀ b, (∃ q : simplicialLeftCone Δ[1] ⟶ catInfinity.{0},
      simplicialLeftConeDiagram.app _ ≫ q = selection b ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone Δ[1] ⟶ catInfinity.{0},
      simplicialRightConeDiagram.app _ ≫ q = selection b ∧ IsColimitDiagram q) := by
  refine ⟨fun h ↦ leg_ne ?_, fun b ↦ ⟨exists_small_limitDiagram_catInfinity _,
    exists_small_colimitDiagram_catInfinity _⟩⟩
  exact (catInfinity.edgeEquiv ⟨Point, inferInstance⟩ ⟨Two, inferInstance⟩).symm.injective
    (Subtype.ext h)

end

end HigherToposTheory.Examples.CombinatorialModelNerveLimits
