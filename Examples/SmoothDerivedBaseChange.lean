module

import HigherToposTheory.Chapter4.SmoothDerivedBaseChange
import HigherToposTheory.Chapter4.SmoothMaps

/-!
A Cartesian rectangle over the interval's map to the terminal simplicial set.
The right-hand square forms the product of two intervals. The left-hand
square restricts that product along the terminal endpoint in the second factor.
-/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.SmoothDerivedBaseChange
open scoped Simplicial

namespace SmoothDerivedBaseChangeExamples

private noncomputable abbrev collapse :=
  terminal.from (Δ[1] : SSet.{0})

private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (0 : Fin 2)

private noncomputable abbrev projection :=
  Limits.pullback.fst collapse collapse

private theorem rightSquare :
    IsPullback (Limits.pullback.snd collapse collapse) projection collapse collapse :=
  (IsPullback.of_hasPullback collapse collapse).flip

private theorem leftSquare :
    IsPullback (Limits.pullback.snd endpoint projection)
      (Limits.pullback.fst endpoint projection) projection endpoint :=
  (IsPullback.of_hasPullback endpoint projection).flip

example : IsIso ((mate leftSquare.w).app ((Q Δ[0]).obj (Over.mk (𝟙 Δ[0])))) := by
  have h : IsIso (mate leftSquare.w) :=
    (isSmooth_iff_isIso_derivedBaseChangeMate collapse).1 (isSmooth_terminal_from Δ[1])
      leftSquare rightSquare
  exact (NatTrans.isIso_iff_isIso_app _).1 h _

end SmoothDerivedBaseChangeExamples
