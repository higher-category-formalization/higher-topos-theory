module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.RankSuppliers
import all HigherToposTheory.Chapter5.SimpsonPresentability
import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.AccessibleFunctorSmallGeneration

/-!
# Eventual compactness of a given vertex
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private theorem eventualCompact_of_presentable
    {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) (x : C _⦋0⦌) :
    ∃ κ : Cardinal.{u}, IsKappaCompactObject.{u+1,u,u} κ x := by
  obtain ⟨ρ, hρ, _⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, 0} C).1 hC).1
  obtain ⟨κ, _, hκ, _, _, hGen⟩ := exists_commonRank hC hρ
  obtain ⟨K, hSmallK, hK, c, hc, ht, hStage⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  obtain ⟨τ, hτ, hlt, _, hKτ⟩ := FunctorAccessibility.exists_sharpCardinalForSmallShape K hκ
  have hCol : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u+1,u,u} C τ :=
    (hasSmallFilteredColimits hC hτ).exists_colimit
  have ha : IsSmallKappaCompact.{u+1,u,u} (simplicialRightConePoint.app K ≫ c) τ := by
    apply isSmallKappaCompact_colimitConePoint hτ hCol hKτ c hc
    intro k
    rw [SSet.const_comp]
    intro L hLsmall hL q hq
    exact ((isKappaCompactObject_iff κ _).1 (hStage k)).2
      (K := L) (hL.of_le hκ hlt.le) q hq
  rw [ht] at ha
  exact ⟨τ, (isKappaCompactObject_iff τ _).2 ⟨hasSmallFilteredColimits hC hτ, ha⟩⟩

end
end HigherToposTheory.PresentableCorepresentability
