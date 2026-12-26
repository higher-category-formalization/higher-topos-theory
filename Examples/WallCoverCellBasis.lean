module

import HigherToposTheory.Chapter5.WallCoverCellBasis

/-!
# A moving sheet over an attached triangle

A nontrivial integral deck translation moves the lifted top simplex of an
actual two-dimensional disk attachment to a different lift of the same disk.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeDiskAttachment

private noncomputable def triangleDisks :
    Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{0} 2)) 2 :=
  fun _ ↦ 𝟙 _

private abbrev Deck := Multiplicative ℤ

private noncomputable def triangleClassifyingMap :
    simplicialAttachment triangleDisks ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

example :
    let e := liftedCellNewSimplexEquiv triangleDisks triangleClassifyingMap
    let g := Multiplicative.ofAdd (1 : ℤ)
    (simplicialCover.mulLeft triangleClassifyingMap g).app (op ⦋2⦌) (e (true, 1)).val.val ≠
      (e (true, 1)).val.val := by
  dsimp only
  rw [liftedCellNewSimplex_mulLeft, mul_one]
  intro h
  have h' := congrArg (fun x : (simplicialCover triangleClassifyingMap) _⦋2⦌ ↦
    Multiplicative.toAdd x.2) h
  simp only [liftedCellNewSimplexEquiv_val] at h'
  exact Int.one_ne_zero h'

end HigherToposTheory.RelativeDiskAttachment
