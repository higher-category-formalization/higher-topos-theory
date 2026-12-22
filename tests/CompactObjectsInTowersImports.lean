module

import HigherToposTheory

#check HigherToposTheory.isKappaCompactLeftFibration_limit_of_tower
#check HigherToposTheory.isKappaCompactObject_limit_categoricalFibrationTower
#check HigherToposTheory.hasSmallKappaFilteredColimits_and_isKappaCompactObject_limit_categoricalFibrationTower

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

namespace HigherToposTheory

-- Check the strict inverse limit and its actual projections with strictly
-- increasing indexing, ambient, and cardinal universes.
example (F : ℕᵒᵖ ⥤ SSet.{1}) {κ : Cardinal.{2}} (hκ' : Cardinal.aleph0 < κ)
    (hF : ∀ n : ℕ, HasSmallKappaFilteredColimits.{1, 2, 0} (F.obj (op n)) κ)
    (hfib : ∀ n : ℕ, categoricalFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hpres : ∀ n : ℕ, IsSmallKappaContinuous.{1, 2, 0} (F.map (homOfLE (Nat.le_add_right n 1)).op) κ)
    (x : (limit F) _⦋0⦌)
    (hx : ∀ n : ℕ, IsKappaCompactObject.{1, 2, 0} κ ((limit.π F (op n)).app (op ⦋0⦌) x))
    {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ limit F) (hc : IsColimitDiagram c) :
    IsColimitDiagram (compactTestCone x c) ∧
      ∀ n : ℕ, IsColimitDiagram (c ≫ limit.π F (op n)) := by
  obtain ⟨⟨_, hcont⟩, hcomp⟩ :=
    hasSmallKappaFilteredColimits_and_isKappaCompactObject_limit_categoricalFibrationTower
      F hκ' hF hfib hpres
  exact ⟨(hcomp x hx).2 hK c hc, fun n ↦ (hcont n).preserves_colimit hK c hc⟩

end HigherToposTheory
