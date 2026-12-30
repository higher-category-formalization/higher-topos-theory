module

import HigherToposTheory.Chapter5.FiniteLoopIndComparison

/-! For the walking edge `Δ¹ = N(Fin 2)` the comparison of Proposition 5.3.5.15 is an
equivalence. For the loop obtained by identifying its endpoints it exists but is not. -/

open CategoryTheory MonoidalClosed SSet

namespace HigherToposTheory.Examples

open FiniteLoopIndObstruction

/-- On the walking edge, an `ω`-continuous extension of the Yoneda embedding for finitely
generated abelian groups exists and is an equivalence. -/
example : ∃ F : (indObjects ((ihom (nerve (Fin 2))).obj (nerve FG)) Cardinal.aleph0.{1} :
      SSet.{1}) ⟶ (ihom ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)))).obj
        (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}),
    IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1} ∧
      AreHomotopic (indYonedaEmbedding _ Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F)
        (indShapeEmbedding (nerve FG) Cardinal.isRegular_aleph0 (nerve (Fin 2))) ∧
      categoricalEquivalences F :=
  exists_categoricalEquivalence_indObjects_diagrams (nerve FG) Cardinal.isRegular_aleph0 (Fin 2)

/-- On the finite loop, such an extension exists but is not an equivalence. -/
example : ∃ F : (indObjects ((ihom (loop : SSet.{0})).obj (nerve FG)) Cardinal.aleph0.{1} :
      SSet.{1}) ⟶ (ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
        (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}),
    IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1} ∧
      AreHomotopic (indYonedaEmbedding _ Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F)
        (indShapeEmbedding (nerve FG) Cardinal.isRegular_aleph0 (loop : SSet.{0})) ∧
      ¬ categoricalEquivalences F :=
  exists_loopIndComparison_not_categoricalEquivalences

/-- The shape is a finite simplicial set: its universe lift is the finite loop. -/
example : ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0})).Finite :=
  SSet.finite_of_iso loopULiftIso.symm

end HigherToposTheory.Examples
