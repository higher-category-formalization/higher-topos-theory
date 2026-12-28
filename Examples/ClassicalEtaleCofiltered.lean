module

import HigherToposTheory.Chapter7.ClassicalEtaleCofiltered
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all Examples.ClassicalEtaleCech
import all Examples.ClassicalEtaleIndex
import all Examples.ConnectedAffineEtaleBasis

/-! A single original strict equalizer for the distinct two-copy Čech maps over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents

noncomputable section

section MovingExample

open HigherToposTheory.Examples.ConnectedAffineEtaleBasis

local instance : IsLocallyNoetherian base :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

set_option backward.isDefEq.respectTransparency false in
/-- The two strict Čech maps over Spec ℤ are distinct and a single original
strict refinement equalizes their parallel arrows in the actual quotient. -/
private theorem movingClassicalEqualizer :
    ∃ (a : ConnectedAffineSplitEtaleIndex base) (f g : splitActual base a ⟶ movingTarget),
      f ≠ g ∧
      ∃ (w : ConnectedAffineSplitEtaleIndex base) (r : w ⟶ a),
        Quotient.mk (relativeSetoid base (splitActual base w) movingTarget)
            ((connectedSplitSchemeDiagram base).map r ≫ f) =
          Quotient.mk (relativeSetoid base (splitActual base w) movingTarget)
            ((connectedSplitSchemeDiagram base).map r ≫ g) := by
  obtain ⟨a, f, g, hne, _⟩ := movingCechRefinements
  exact ⟨a, f, g, hne, exists_actual_strict_equalizer base (V := movingClassicalStage) f g⟩

end MovingExample

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
