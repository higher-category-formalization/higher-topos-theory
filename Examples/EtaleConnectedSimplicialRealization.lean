module

import HigherToposTheory.Chapter7.EtaleConnectedSimplicialRealization
import all Examples.EtaleSplitComponentComparison

/-! Invert the actual Čech fold over `Spec ℤ` and read its two degree-one source words. -/

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.EtaleConnectedSimplicialRealization

open HigherToposTheory.EtaleSchemeComponents
open HigherToposTheory.Examples.EtaleSplitComponentComparison

noncomputable section

private def connectedCech (I : Type) : (connectedFormalDiagrams base).FullSubcategory :=
  ⟨(charts I).cech, fun _ ↦ chartConnected⟩

private def recoveredFold : connectedCech Bool ⟶ connectedCech PUnit :=
  (realizeConnectedDiagramsFullyFaithful base).preimage schemeRefinement

set_option backward.isDefEq.respectTransparency false in
private theorem recoveredFold_eq :
    recoveredFold = ObjectProperty.homMk (FormalCoproduct.cechFunctor.map fold) := by
  apply (realizeConnectedDiagramsFullyFaithful base).map_injective
  exact (realizeConnectedDiagramsFullyFaithful base).map_preimage
    (X := connectedCech Bool) (Y := connectedCech PUnit) schemeRefinement

/-- The original degree-one words distinguish the two source charts. Reading back the
actual simplicial fold recovers the common target word and the original arrows. -/
theorem movingSimplicialFold :
    word false ≠ word true ∧
    ((recoveredFold.hom.app degree).f (word false) =
      (recoveredFold.hom.app degree).f (word true)) ∧
    recoveredFold.hom.app degree = FormalCoproduct.powerMap fold (Fin 2) := by
  refine ⟨fun h ↦ Bool.noConfusion (congrFun h 0), ?_, ?_⟩
  · let : Subsingleton ((connectedCech PUnit).obj.obj degree).I :=
      inferInstanceAs (Subsingleton (Fin 2 → PUnit))
    exact Subsingleton.elim _ _
  · rw [recoveredFold_eq]
    rfl

end

end HigherToposTheory.Examples.EtaleConnectedSimplicialRealization
