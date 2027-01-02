module

import HigherToposTheory.Chapter1.UniqueHornComparison
import HigherToposTheory.Chapter1.NerveHornFillers

/-!
# A moving two-dimensional nerve comparison

For the nerve of the square poset, swapping coordinates moves both actual
middle vertices of a nondegenerate two-simplex. The public unique
inner-horn comparison theorem gives the isomorphism of the same map
from its degree-zero and degree-one bijectivity.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

namespace ActualUniqueHornSquareExamples

private abbrev Square := Fin 2 × Fin 2
local instance : SmallCategory Square := Preorder.smallCategory Square
private abbrev X := nerve Square

private def swap : X ≅ X :=
  PartOrd.nerveFunctor.mapIso
    (PartOrd.Iso.mk (α := PartOrd.of Square) (β := PartOrd.of Square) OrderIso.prodComm)

private theorem uniqueX : HasUniqueInnerHornFillers X :=
  fun _ _ h₀ hₙ f ↦ existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ f

private noncomputable def horizontal : X _⦋2⦌ :=
  ComposableArrows.mk₂
    (homOfLE (show ((0, 0) : Square) ≤ (1, 0) from ⟨by decide, by decide⟩))
    (homOfLE (show ((1, 0) : Square) ≤ (1, 1) from ⟨by decide, by decide⟩))

private noncomputable def vertical : X _⦋2⦌ :=
  ComposableArrows.mk₂
    (homOfLE (show ((0, 0) : Square) ≤ (0, 1) from ⟨by decide, by decide⟩))
    (homOfLE (show ((0, 1) : Square) ≤ (1, 1) from ⟨by decide, by decide⟩))

-- The actual comparison map is determined by its original degree-zero
-- and degree-one bijections via the public producer.
example : IsIso swap.hom := by
  apply isIso_of_bijective_vertices_edges_of_uniqueInnerHornFillers swap.hom uniqueX uniqueX
  · exact (CategoryTheory.isIso_iff_bijective (swap.hom.app (op ⦋0⦌))).1 inferInstance
  · exact (CategoryTheory.isIso_iff_bijective (swap.hom.app (op ⦋1⦌))).1 inferInstance

-- Endpoints are fixed, but the actual middle vertex changes in each direction.
example : horizontal.obj 1 = ((1, 0) : Square) := rfl
example : vertical.obj 1 = ((0, 1) : Square) := rfl
example : (swap.hom.app (op ⦋2⦌) horizontal).obj 1 = ((0, 1) : Square) := rfl
example : (swap.inv.app (op ⦋2⦌) vertical).obj 1 = ((1, 0) : Square) := rfl

end ActualUniqueHornSquareExamples
