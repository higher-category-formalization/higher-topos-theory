module

public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Disjoint coproducts in space-valued presheaves

The original space-valued functor quasicategory inherits disjoint coproducts
from spaces: initial objects, pushouts and pullbacks are tested by evaluation
at every original vertex.

Universality of small colimits in presheaves is
`printedPresheaves_hasSmallUniversalColimits`
(`HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory

open DisjointCoproductPullback in
set_option backward.isDefEq.respectTransparency false in
/-- The original space-valued functor quasicategory inherits disjoint
coproducts from spaces. Evaluation uses the same square at every vertex. -/
theorem hasDisjointCoproducts_functorSpaces (S : SSet.{u+1})
    (hSpaces : HasDisjointCoproducts spaces.{u}) : HasDisjointCoproducts ((ihom S).obj spaces.{u}) := by
  intro σ hCorner hPush
  let C := (ihom S).obj spaces.{u}
  let : C.Quasicategory := functorSimplicialSet_quasicategory S spaces.{u}
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u+1}) := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u+1}) := fun _ ↦ inferInstance
  apply limitDiagram_of_pointwise
  intro s
  let v := evalAtVertex s spaces.{u}
  have hVertex : upperLeftCorner (σ ≫ v) = v.app (op ⦋0⦌) (upperLeftCorner σ) := by
    rw [upperLeftCorner, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hI : IsInitial spaces.{u} (upperLeftCorner (σ ≫ v)) := by
    rw [hVertex, isInitial_iff_isColimitDiagram_empty, ← SSet.const_comp, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff (K := (⊥_ SSet.{u+1})) _).1
      ((isInitial_iff_isColimitDiagram_empty _).1 hCorner) s
  have hP : IsPushoutSquare (σ ≫ v) := by
    rw [IsPushoutSquare, ← Category.assoc]
    exact (isColimitDiagram_functorSpaces_iff _).1 hPush s
  have hL := hSpaces (σ ≫ v) hI hP
  rw [IsPullbackSquare, ← Category.assoc] at hL
  exact hL

end HigherToposTheory
