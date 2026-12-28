module

import all HigherToposTheory.Chapter7.ClassicalEtaleIndex
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all Examples.ClassicalEtaleCech
import all Examples.ConnectedAffineEtaleBasis

/-! The original strict Čech maps and their span in the actual classical comma category. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents SimplicialCopower VerdierClasses

universe u

noncomputable section

section MovingExample

open HigherToposTheory.Examples.ConnectedAffineEtaleBasis

local instance : IsLocallyNoetherian base :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

private def movingClassicalStage : ClassicalStage base :=
  ⟨movingTarget, cech_classicalCover base _ (Sigma.ι movingCopies false)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two distinct strict Čech maps over Spec ℤ have a span in the actual comma
category, with the original two strict refinement classes as legs. -/
private theorem movingClassicalComparison :
    ∃ (b : ConnectedAffineSplitEtaleIndex base) (f g : splitActual base b ⟶ movingTarget),
      f ≠ g ∧
      ∃ (w : ConnectedAffineSplitEtaleIndex base) (r s : w ⟶ b)
        (l : classicalArrow base (V := movingClassicalStage) w
          ((connectedSplitSchemeDiagram base).map r ≫ f) ⟶ classicalArrow base b f)
        (k : classicalArrow base (V := movingClassicalStage) w
          ((connectedSplitSchemeDiagram base).map r ≫ f) ⟶ classicalArrow base b g),
        l.left = (strictToRefinementClass base).map r ∧
          k.left = (strictToRefinementClass base).map s := by
  obtain ⟨b, f, g, hne, w, r, s, h⟩ := movingCechRefinements
  let o := classicalArrow base (V := movingClassicalStage) w
    ((connectedSplitSchemeDiagram base).map r ≫ f)
  let p := classicalArrow base (V := movingClassicalStage) b f
  let q := classicalArrow base (V := movingClassicalStage) b g
  have hp : (classicalComparison base).map ((strictToRefinementClass base).map r) ≫ p.hom =
      o.hom := by
    rw [classicalComparison_map_strict]
    exact ((classicalClass base).map_comp ((realizeStrict base).map r)
      (ObjectProperty.homMk f : (realizeStrict base).obj b ⟶ movingClassicalStage)).symm
  have hq : (classicalComparison base).map ((strictToRefinementClass base).map s) ≫ q.hom =
      o.hom := by
    rw [classicalComparison_map_strict]
    refine ((classicalClass base).map_comp ((realizeStrict base).map s)
      (ObjectProperty.homMk g : (realizeStrict base).obj b ⟶ movingClassicalStage)).symm.trans ?_
    exact (classicalClass_map_eq_iff_relative base _ _).2 h.symm
  exact ⟨b, f, g, hne, w, r, s, CostructuredArrow.homMk _ hp,
    CostructuredArrow.homMk _ hq, rfl, rfl⟩

end MovingExample

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
