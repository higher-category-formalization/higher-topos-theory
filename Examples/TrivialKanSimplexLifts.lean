module

import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

/-- Lift the entire nondegenerate triangle through the coherent cylinder projection. -/
example : ∃ t, (fst (Δ[2] : SSet.{u}) coherentIso).app (op ⦋2⦌) t =
    SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) :=
  surjective_app_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst _) (op ⦋2⦌) _
