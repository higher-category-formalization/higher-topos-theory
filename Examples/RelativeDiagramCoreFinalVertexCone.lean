module

import all HigherToposTheory.Chapter7.RelativeDiagramCoreFinalVertexCone
import all Examples.CompactArrowPointComma

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

/-- At degree two the comparison takes the underlying degree edge to the
last vertex and the other apex leg to the nonidentity time edge. -/
example :
    let j := finalVertexSquareIndex.{0} 2
    let e : WalkingCospan ≌ AsSmall.{0} WalkingCospan := AsSmall.equiv
    let a := WithInitial.starInitial.to (.of (e.functor.obj WalkingCospan.left))
    let b := WithInitial.starInitial.to (.of (e.functor.obj WalkingCospan.right))
    HEq (j.map a).1 (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3))).op ∧
      HEq (j.map b).2 (homOfLE (Fin.zero_le (1 : Fin 2))) := ⟨HEq.rfl, HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual pointed empty-to-point family gives a covariant homotopy-limit
cone in degree one, with a left fibration at the same reindexed apex. -/
example :
    let Q := (Δ[1] : SSet.{1}).op
    let q : Q ⟶ Q := 𝟙 Q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection baseChange)
    ∃ (hg : rightFibrations g) (hT : IsCartesianFibration (g ≫ q)),
      let P := finalVertexSquareIndex 1 ⋙
        relativeDiagramDegreeCoresRightFibrationArrow hg (isCartesianFibration_of_isIso q) hT
      IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P) ∧
        leftFibrations (P.obj WithInitial.star).hom := by
  intro Q q g
  have hg : rightFibrations g :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hT : IsCartesianFibration (g ≫ q) := by
    rw [show q = 𝟙 Q from rfl, Category.comp_id]
    exact (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations g hg)
  obtain ⟨hLim, hValues⟩ :=
    isCovariantHomotopyLimit_finalVertexSquareIndex hg (isCartesianFibration_of_isIso q) hT 1
  exact ⟨hg, hT, hLim, hValues WithInitial.star⟩

end HigherToposTheory
