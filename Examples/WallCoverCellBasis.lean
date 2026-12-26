module

import HigherToposTheory.Chapter5.WallCoverAttachmentComparison

/-!
# Two attached triangles in the cover

A nontrivial integral deck translation changes the sheet of one triangle.
The two characteristic disks also give distinct classes in the cover of the
realized attachment.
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

private noncomputable def triangleTargetClassifyingMap :
    TopCat.toSSet.obj (toTop.obj (simplexDiskPair.{0} 2).right) ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

example :
    let C := realizedCoverRelative triangleDisks triangleTargetClassifyingMap
    C.homologyπ 2 (realizedCoverCellCycle triangleDisks triangleTargetClassifyingMap false) ≠
      C.homologyπ 2 (realizedCoverCellCycle triangleDisks triangleTargetClassifyingMap true) := by
  have hX : FiniteCellAssembly.Model (toTop.obj (simplexDiskPair.{0} 2).left) := by
    let A := (SSet.boundary.{0} 2).toSSet
    exact @FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex
      (toTop.obj A) (realizationCW A) (finite_realizationCWCells A)
  obtain ⟨basis, hb⟩ := exists_basis_realizedCoverRelativeHomology
    triangleDisks triangleTargetClassifyingMap hX
  dsimp only
  rw [← hb false, ← hb true]
  exact fun h ↦ Bool.false_ne_true (basis.injective h)

end HigherToposTheory.RelativeDiskAttachment
