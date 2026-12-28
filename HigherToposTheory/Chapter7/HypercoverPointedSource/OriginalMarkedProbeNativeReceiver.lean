module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRawColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativePrismSourceAdapter

/-! Feed the checked source cocone comparison to the exact native prism
receiver at its selected path coordinates. -/

open CategoryTheory Limits Opposite SSet

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

/-- The exact native prism consumes the original sphere colimit obtained
from the pointed probe on its chosen strict cover and raw point. -/
theorem nativePrismSphereColimit_of_originalMarkedProbe {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} (K : KanCat.{u})
    (h : ∀ {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) (n : ℕ),
      Nonempty (OriginalMarkedProbeComparison K v n)) :
    NativePrismSphereColimitProvider (J := J) (X := X) K := by
  intro z n
  let A := (exists_nativePrismPathCoordinates (K := K) z).some
  obtain ⟨P⟩ := h A.point n
  exact ⟨isColimit_originalMarkedRawSphereCocone_of_probe K A.point n (nativePrismSpherePaths K A) P⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
