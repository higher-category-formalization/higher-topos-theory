module

import HigherToposTheory.Chapter5.WallCoverRelativeHomology
import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeDiskAttachment

private noncomputable def disks :
    Bool → RealizedRelativeDisk (realizedPairArrow (simplexDiskPair.{0} 2)) 2 :=
  fun _ ↦ 𝟙 _

private abbrev Deck := Multiplicative ℤ

private noncomputable def α : simplicialAttachment disks ⟶ BG Deck :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star Deck))

example : liftedAttachmentCellClass disks α false ≠ liftedAttachmentCellClass disks α true := by
  obtain ⟨basis, hb⟩ := exists_basis_liftedAttachmentHomology disks α
  rw [← hb false, ← hb true]
  exact fun h ↦ Bool.false_ne_true (basis.injective h)

private theorem integralTriangleClasses_ne :
    let e := coverNormalizedRelativeIntegralHomologyIso (simplicialAttachmentPair disks) α 2
    e.hom (liftedAttachmentCellClass disks α false) ≠
      e.hom (liftedAttachmentCellClass disks α true) := by
  dsimp only
  intro h
  have h' := (coverNormalizedRelativeIntegralHomologyIso
    (simplicialAttachmentPair disks) α 2).addCommGroupIsoToAddEquiv.injective h
  obtain ⟨basis, hb⟩ := exists_basis_liftedAttachmentHomology disks α
  exact Bool.false_ne_true (basis.injective ((hb false).trans (h'.trans (hb true).symm)))

private noncomputable def liftedTriangle (j : Bool) :
    simplexDiskPair.{0} 2 ⟶ coveredAttachmentPair (simplicialAttachmentPair disks) α := by
  let D := simplexDiskPair.{0} 2
  let Q := coveredAttachmentPair (simplicialAttachmentPair disks) α
  let g := simplicialCellPair disks j
  let r : D.right ⟶ Q.right :=
    SSet.yonedaEquiv.symm (g.right.app (op ⦋2⦌) (topSimplex 2), (1 : Deck))
  let proj : Q.right ⟶ (simplicialAttachmentPair disks).right := simplicialCover.projection α
  have hr : r ≫ proj = g.right := by
    exact (SSet.yonedaEquiv_symm_comp (X := simplicialCover α)
      ((simplicialCell disks j).app (op ⦋2⦌) (topSimplex 2), (1 : Deck))
      (simplicialCover.projection α)).trans (SSet.yonedaEquiv.symm_apply_eq.2 rfl)
  let lApp (k : SimplexCategoryᵒᵖ) (y : D.left.obj k) : Q.left.obj k :=
    (g.left.app k y, (r.app k (D.hom.app k y)).2)
  have hl (k : SimplexCategoryᵒᵖ) (y : D.left.obj k) :
      Q.hom.app k (lApp k y) = r.app k (D.hom.app k y) := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (MorphismProperty.Arrow.w g) k) y
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hr k) (D.hom.app k y)
    exact Prod.ext (h₁.trans h₂.symm) rfl
  let l : D.left ⟶ Q.left :=
    { app := fun k ↦ TypeCat.ofHom (lApp k)
      naturality := fun k m θ ↦ by
        ext y
        have hm := (NatTrans.mono_iff_mono_app Q.hom).1 inferInstance m
        apply (mono_iff_injective _).1 hm
        change Q.hom.app m (lApp m (D.left.map θ y)) =
          Q.hom.app m (Q.left.map θ (lApp k y))
        have hQ : Q.hom.app m (Q.left.map θ (lApp k y)) =
            Q.right.map θ (Q.hom.app k (lApp k y)) := Q.hom.naturality_apply θ (lApp k y)
        have hD : D.hom.app m (D.left.map θ y) =
            D.right.map θ (D.hom.app k y) := D.hom.naturality_apply θ y
        rw [hl, hQ, hl, hD]
        exact r.naturality_apply θ (D.hom.app k y) }
  exact SSetPair.homMk l r (by ext k y; exact hl k y)

private theorem liftedTriangle_top (j : Bool) :
    (liftedTriangle j).right.app (op ⦋2⦌) (topSimplex 2) =
      ((simplicialCell disks j).app (op ⦋2⦌) (topSimplex 2), (1 : Deck)) :=
  (SSet.yonedaEquiv (X := simplicialCover α) (n := ⦋2⦌)).apply_symm_apply _

private abbrev integralCoefficients : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

private noncomputable def triangleClass (j : Bool) :=
  SSetPair.homologyMap (liftedTriangle j) integralCoefficients 2
    ((diskTopHomologyIso 2 integralCoefficients).hom (ULift.up 1))

example : triangleClass false ≠ triangleClass true := by
  unfold triangleClass
  rw [← coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass disks α false
    (liftedTriangle false) (liftedTriangle_top false),
    ← coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass disks α true
      (liftedTriangle true) (liftedTriangle_top true)]
  exact integralTriangleClasses_ne

end HigherToposTheory.RelativeDiskAttachment
