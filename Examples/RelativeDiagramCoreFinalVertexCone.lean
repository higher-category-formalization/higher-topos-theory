module

import all HigherToposTheory.Chapter7.RelativeDiagramCoreFinalVertexCone

open CategoryTheory Limits Opposite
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

end HigherToposTheory
