module

import HigherToposTheory.Chapter5.WallCoverRelativeHomology
import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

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

private abbrev integralCoefficients : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

open HomologicalComplex

private abbrev D := simplexDiskPair.{0} 2
private noncomputable abbrev A := simplicialAttachmentPair disks
private noncomputable abbrev triangleInclusion (j : Bool) := simplicialCellPair disks j
private noncomputable abbrev diskClassifier (j : Bool) := (triangleInclusion j).right ≫ α

private noncomputable def coveredCell (j : Bool) :
    coveredAttachmentPair D (diskClassifier j) ⟶ coveredAttachmentPair A α := by
  refine SSetPair.homMk
    (simplicialCover.map (triangleInclusion j).left (A.hom ≫ α))
    (simplicialCover.map (triangleInclusion j).right α) ?_
  ext k ⟨σ, a⟩
  change ((A.hom.app k) ((triangleInclusion j).left.app k σ), a) =
    (((triangleInclusion j).right.app k) (D.hom.app k σ), a)
  exact Prod.ext (ConcreteCategory.congr_hom
    (NatTrans.congr_app (MorphismProperty.Arrow.w (triangleInclusion j)) k) σ) rfl

private theorem coverCellSquare (j : Bool) :
    coverNormalizedChainComplexMap D.hom (diskClassifier j) ≫
        coverNormalizedChainComplexMap (triangleInclusion j).right α =
      coverNormalizedChainComplexMap (triangleInclusion j).left (A.hom ≫ α) ≫
        coverNormalizedChainComplexMap A.hom α := by
  let F := SSet.normalizedChainComplexFunctorObj integralCoefficients
  let i := simplicialCover.map D.hom (diskClassifier j)
  let l := simplicialCover.map (triangleInclusion j).left (A.hom ≫ α)
  let r := simplicialCover.map (triangleInclusion j).right α
  let k := simplicialCover.map A.hom α
  have w : i ≫ r = l ≫ k := (MorphismProperty.Arrow.w (coveredCell j)).symm
  have h : F.map i ≫ F.map r = F.map l ≫ F.map k :=
    ((F.map_comp i r).symm.trans (F.congr_map w)).trans (F.map_comp l k)
  ext m x
  have hm := congrArg (fun f ↦ f.f m) h
  exact ConcreteCategory.congr_hom hm x

private noncomputable def relativeCell (j : Bool) :
    coverNormalizedRelative D (diskClassifier j) ⟶ coverNormalizedRelative A α :=
  cokernel.map _ _ (coverNormalizedChainComplexMap (triangleInclusion j).left (A.hom ≫ α))
    (coverNormalizedChainComplexMap (triangleInclusion j).right α) (coverCellSquare j)

private theorem integralCellMap (j : Bool) :
    (forget₂ (ModuleCat.{0} (MonoidAlgebra ℤ Deck)) AddCommGrpCat.{0}).map
        (homologyMap (relativeCell j) 2) ≫
      (coverNormalizedRelativeIntegralHomologyIso A α 2).hom =
      (coverNormalizedRelativeIntegralHomologyIso D (diskClassifier j) 2).hom ≫
        SSetPair.homologyMap (coveredCell j) integralCoefficients 2 :=
  coverNormalizedRelativeIntegralHomologyIso_naturality (triangleInclusion j) α (coveredCell j) rfl
    (relativeCell j) (cokernel.π_desc _ _ _) 2

private noncomputable def liftTriangleOver {P : SSetPair.{0}} (γ : P.right ⟶ BG Deck)
    (g : D ⟶ P) : D ⟶ coveredAttachmentPair P γ := by
  let Q := coveredAttachmentPair P γ
  let r : D.right ⟶ Q.right :=
    SSet.yonedaEquiv.symm (g.right.app (op ⦋2⦌) (topSimplex 2), (1 : Deck))
  let proj : Q.right ⟶ P.right := simplicialCover.projection γ
  have hr : r ≫ proj = g.right := by
    exact (SSet.yonedaEquiv_symm_comp (X := simplicialCover γ)
      (g.right.app (op ⦋2⦌) (topSimplex 2), (1 : Deck))
      (simplicialCover.projection γ)).trans (SSet.yonedaEquiv.symm_apply_eq.2 rfl)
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

private noncomputable def liftDisk (γ : D.right ⟶ BG Deck) : D ⟶ coveredAttachmentPair D γ :=
  liftTriangleOver γ (𝟙 D)

private theorem liftDisk_top (γ : D.right ⟶ BG Deck) :
    (liftDisk γ).right.app (op ⦋2⦌) (topSimplex 2) = (topSimplex 2, (1 : Deck)) :=
  (SSet.yonedaEquiv (X := simplicialCover γ) (n := ⦋2⦌)).apply_symm_apply _

private noncomputable def liftedTriangle (j : Bool) :
    D ⟶ coveredAttachmentPair A α :=
  liftDisk (diskClassifier j) ≫ coveredCell j

private theorem liftedTriangle_top (j : Bool) :
    (liftedTriangle j).right.app (op ⦋2⦌) (topSimplex 2) =
      ((simplicialCell disks j).app (op ⦋2⦌) (topSimplex 2), (1 : Deck)) := by
  change (coveredCell j).right.app _ ((liftDisk (diskClassifier j)).right.app _
    (topSimplex 2)) = _
  rw [liftDisk_top]
  rfl

private noncomputable def triangleClass (j : Bool) :=
  SSetPair.homologyMap (liftedTriangle j) integralCoefficients 2
    ((diskTopHomologyIso 2 integralCoefficients).hom (ULift.up 1))

private theorem triangleClasses_ne : triangleClass false ≠ triangleClass true := by
  unfold triangleClass
  rw [← coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass disks α false
    (liftedTriangle false) (liftedTriangle_top false),
    ← coverNormalizedRelativeIntegralHomologyIso_liftedAttachmentCellClass disks α true
      (liftedTriangle true) (liftedTriangle_top true)]
  exact integralTriangleClasses_ne

private noncomputable def diskClass (j : Bool) :=
  (coverNormalizedRelativeIntegralHomologyIso D (diskClassifier j) 2).inv
    (SSetPair.homologyMap (liftDisk (diskClassifier j)) integralCoefficients 2
      ((diskTopHomologyIso 2 integralCoefficients).hom (ULift.up 1)))

private noncomputable def comparedClass (j : Bool) :=
  (coverNormalizedRelativeIntegralHomologyIso A α 2).hom
    (homologyMap (relativeCell j) 2 (diskClass j))

example : comparedClass false ≠ comparedClass true := by
  have h (j : Bool) : comparedClass j = triangleClass j := calc
    comparedClass j =
        SSetPair.homologyMap (coveredCell j) integralCoefficients 2
          ((coverNormalizedRelativeIntegralHomologyIso D (diskClassifier j) 2).hom
            (diskClass j)) := ConcreteCategory.congr_hom (integralCellMap j) (diskClass j)
    _ = triangleClass j := by
      unfold diskClass triangleClass liftedTriangle
      rw [Iso.inv_hom_id_apply, SSetPair.homologyMap_comp]
      rfl
  rw [h false, h true]
  exact triangleClasses_ne

end HigherToposTheory.RelativeDiskAttachment
