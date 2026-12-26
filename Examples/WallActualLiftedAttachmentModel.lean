module

import HigherToposTheory.Chapter5.WallActualLiftedAttachmentModel

open CategoryTheory Limits HomologicalComplex SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeDiskAttachment

private noncomputable def disks :
    Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{0} 2)) 2 :=
  fun _ ↦ 𝟙 _

private abbrev Deck := Multiplicative ℤ

private noncomputable def α : (simplicialAttachmentPair disks).right ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

example :
    let coords := (liftedAttachmentStalkIso disks α).hom.f 2 ≫
      (singleObjXSelf (ComplexShape.down ℕ) 2 ((ModuleCat.free (MonoidAlgebra ℤ Deck)).obj Bool)).hom
    let cell (j : Bool) := coverNormalizedRelativeGenerator (simplicialAttachmentPair disks) α
      (cellNewSimplex disks j)
    let coordinate (j : Bool) : Bool →₀ MonoidAlgebra ℤ Deck := coords (cell j)
    coordinate false false = 1 ∧ coordinate true false = 0 := by
  dsimp only
  rw [liftedAttachmentStalkIso_generator, liftedAttachmentStalkIso_generator]
  simp [ModuleCat.freeMk]

/-- When the old boundary cover has a finite free model through degree one,
the cover of the actual two-disk attachment has zero third homology. -/
example {P : ChainComplex (ModuleCat (MonoidAlgebra ℤ Deck)) ℕ}
    (e : HomotopyEquiv (coverNormalizedChainComplex (simplicialOldIn disks ≫ α)) P)
    (hFin : ∀ k, Module.Finite (MonoidAlgebra ℤ Deck) (P.X k))
    (hFree : ∀ k, Module.Free (MonoidAlgebra ℤ Deck) (P.X k))
    (hBound : ∀ k ≥ 2, Subsingleton (P.X k)) :
    IsZero ((coverNormalizedChainComplex α).homology 3) := by
  obtain ⟨E, _, _, _, _, _, _, hQBound⟩ := liftedAttachmentFiniteFreeModel disks α e hFin hFree hBound
  have := hQBound 3 le_rfl
  exact ((exactAt_iff_isZero_homology _ _).mp
    (.of_isZero (ModuleCat.isZero_of_subsingleton _))).of_iso (E.toHomologyIso 3)

end HigherToposTheory.RelativeDiskAttachment
