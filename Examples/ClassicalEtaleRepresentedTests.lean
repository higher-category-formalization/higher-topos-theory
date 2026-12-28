module

import all HigherToposTheory.Chapter7.ClassicalEtaleRepresentedTests
import all Examples.ClassicalEtaleIndex
import all Examples.ClassicalEtaleCech
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! The comparison on the original two-copy Čech maps over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents

noncomputable section

section MovingExample

private abbrev movingBase : Scheme := Spec (.of ℤ)

local instance : IsLocallyNoetherian movingBase :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

set_option maxHeartbeats 650000 in
/-- The two distinct Čech refinements in the original actual moving example give the
same represented test after the designated common refinement, and hence in the
ordinary colimit and the anchored Postnikov test. -/
private theorem movingActualClassicalTests :
    let Y := discreteKan Bool
    let h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y) :=
      ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    ∃ (b : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase b ⟶ movingTarget),
      f ≠ g ∧
      ∃ (w : (connectedRefinementStages movingBase).FullSubcategory),
        let D := actualClassicalRepresentedTests movingBase Y
        let p := classicalArrow movingBase (V := movingClassicalStage) b f
        let q := classicalArrow movingBase (V := movingClassicalStage) b g
        ∃ (r s : w ⟶ p.left),
        ∀ c : D.obj (op ((classicalClass movingBase).obj movingClassicalStage)),
          D.map (p.hom.op ≫ ((classicalComparison movingBase).map r).op) c =
            D.map (q.hom.op ≫ ((classicalComparison movingBase).map s).op) c ∧
          (actualClassicalColimitIsoPostnikov movingBase Y h).hom
              (ULift.up (colimit.ι D (op ((classicalComparison movingBase).obj p.left)) (D.map p.hom.op c))) =
            (actualClassicalColimitIsoPostnikov movingBase Y h).hom
              (ULift.up (colimit.ι D (op ((classicalComparison movingBase).obj q.left)) (D.map q.hom.op c))) := by
  let Y := discreteKan Bool
  obtain ⟨b, f, g, hne, w, _r, _s, l, k, _, _⟩ := movingClassicalComparison
  refine ⟨b, f, g, hne, _, l.left, k.left, fun c ↦ ⟨?_, ?_⟩⟩
  · have eq := l.w.trans k.w.symm
    exact congrArg (fun e ↦ (actualClassicalRepresentedTests movingBase Y).map e.op c) eq
  · let D := actualClassicalRepresentedTests movingBase Y
    let p := classicalArrow movingBase (V := movingClassicalStage) b f
    let q := classicalArrow movingBase (V := movingClassicalStage) b g
    have heq := (ConcreteCategory.congr_hom (colimit.w D p.hom.op) c).trans
      (ConcreteCategory.congr_hom (colimit.w D q.hom.op) c).symm
    exact congrArg (fun z : colimit D ↦
      (actualClassicalColimitIsoPostnikov movingBase Y
        ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩).hom (ULift.up z)) heq

end MovingExample

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
