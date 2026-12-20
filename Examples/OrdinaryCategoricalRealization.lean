import HigherToposTheory.Chapter2.OrdinaryCategoricalRealization

/-!
The lifted walking edge gives a singular simplex. Its comparison in the nerve has the original
nonidentity arrow, and restriction along the zeroth coface gives its target vertex.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

private def walkingEdge : ordinaryOrdinalWeights.{0}.obj ⦋1⦌ ⟶ Cat.of (Fin 2) :=
  AsSmall.down.toCatHom

private def walkingEdgeInNerve : ComposableArrows (Fin 2) 1 :=
  (ordinaryOrdinalSingularIso.hom.app (Cat.of (Fin 2))).app (op ⦋1⦌) (ULift.up walkingEdge)

example : walkingEdgeInNerve = ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) := by
  refine ComposableArrows.ext₁ (F := walkingEdgeInNerve) rfl rfl ?_
  exact Subsingleton.elim _ _

example :
    (ordinaryOrdinalSingularIso.hom.app (Cat.of (Fin 2))).app (op ⦋0⦌)
      (ULift.up (ordinaryOrdinalWeights.map (SimplexCategory.δ (0 : Fin 2)) ≫ walkingEdge)) =
        ComposableArrows.mk₀ (1 : Fin 2) := by
  apply ComposableArrows.ext₀
  rfl

example :
    ordinaryCategoricalRealizationAdjunction.unit.app (Δ[1] : SSet) ≫
      nerveFunctor.map (ordinaryCategoricalRealizationIso.hom.app (Δ[1] : SSet)) =
        nerveAdjunction.unit.app (Δ[1] : SSet) :=
  ordinaryCategoricalRealizationIso_unit (Δ[1] : SSet)
