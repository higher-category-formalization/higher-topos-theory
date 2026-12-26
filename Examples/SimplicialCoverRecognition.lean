module

import HigherToposTheory.Chapter5.SimplicialCoverRecognition

/-! Two distinct source labels give distinct lifts of the same interval edge. -/

open CategoryTheory HigherToposTheory HigherToposTheory.simplicialCover SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialCoverRecognition

private abbrev P := Equiv.Perm (Fin 2)

private def transposition : P := Equiv.swap 0 1

private def classifying : (Δ[1] : SSet.{0}) ⟶ BG P :=
  yonedaEquiv.symm <| ComposableArrows.mk₁
    (X₀ := SingleObj.star P) (X₁ := SingleObj.star P) transposition

private def intervalSimplex : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The two lifts have distinct source vertices and both project to the original interval edge. -/
example :
    let e := Edge.mk' intervalSimplex
    (liftEdge classifying e (1 : P)).edge ≠ (liftEdge classifying e transposition).edge ∧
    (liftEdge classifying e (1 : P)).map (projection classifying) =
      (liftEdge classifying e transposition).map (projection classifying) := by
  dsimp only
  refine ⟨?_, (liftEdge_map_projection _ _ _).trans (liftEdge_map_projection _ _ _).symm⟩
  intro h
  let e := Edge.mk' intervalSimplex
  have hsrc := congrArg ((simplicialCover classifying).δ 1) h
  have hs := (Edge.src_eq (liftEdge classifying e (1 : P))).symm.trans
    (hsrc.trans (Edge.src_eq (liftEdge classifying e transposition)))
  exact (by decide : (1 : P) ≠ transposition)
    (congrArg (Prod.snd : ((Δ[1] : SSet.{0}) _⦋0⦌ × P) → P) hs)

end HigherToposTheory.Examples.SimplicialCoverRecognition
