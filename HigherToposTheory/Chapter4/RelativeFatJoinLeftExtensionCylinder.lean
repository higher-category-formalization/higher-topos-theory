module

public import HigherToposTheory.Chapter4.GeneralLeftExtension
public import HigherToposTheory.Chapter4.RelativeFatJoin

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeFatJoin

noncomputable section

variable {J S : SSet.{u}} (q : J ⟶ S)

def pairsRightIdentityIso : pairs (Over.mk q) (Over.mk (𝟙 S)) ≅ J :=
  asIso (pullback.fst q (𝟙 S))

/-- The pair isomorphism over a right identity is the actual first projection. -/
theorem pairsRightIdentityIso_hom : (pairsRightIdentityIso q).hom =
    first (Over.mk q) (Over.mk (𝟙 S)) := by
  unfold pairsRightIdentityIso
  exact asIso_hom _

private theorem pairsRightIdentityIso_inv_second :
    (pairsRightIdentityIso q).inv ≫ second (Over.mk q) (Over.mk (𝟙 S)) = q := by
  have hw : first (Over.mk q) (Over.mk (𝟙 S)) ≫ q = second (Over.mk q) (Over.mk (𝟙 S)) :=
    (pullback.condition (f := q) (g := 𝟙 S)).trans (Category.comp_id _)
  rw [← hw, ← pairsRightIdentityIso_hom]
  exact (pairsRightIdentityIso q).inv_hom_id_assoc _

private def cylinderToRightIdentity : LeftExtensionCylinder q ⟶ carrier (Over.mk q) (Over.mk (𝟙 S)) :=
  pushout.desc (((pairsRightIdentityIso q).inv ▷ (Δ[1] : SSet.{u})) ≫ middle (Over.mk q) (Over.mk (𝟙 S)))
    (inr (Over.mk q) (Over.mk (𝟙 S))) (by rw [SSet.ι₁_comp_assoc, ι₁_middle, ← Category.assoc,
      pairsRightIdentityIso_inv_second])

@[reassoc]
private theorem prismIn_cylinderToRightIdentity : LeftExtensionCylinder.prismIn q ≫
    cylinderToRightIdentity q = ((pairsRightIdentityIso q).inv ▷ (Δ[1] : SSet.{u})) ≫
      middle (Over.mk q) (Over.mk (𝟙 S)) := pushout.inl_desc _ _ _

@[reassoc]
private theorem targetIn_cylinderToRightIdentity : LeftExtensionCylinder.targetIn q ≫
    cylinderToRightIdentity q = inr (Over.mk q) (Over.mk (𝟙 S)) := pushout.inr_desc _ _ _

private def rightIdentityToCylinder : carrier (Over.mk q) (Over.mk (𝟙 S)) ⟶ LeftExtensionCylinder q :=
  desc (LeftExtensionCylinder.sourceIn q)
    (((pairsRightIdentityIso q).hom ▷ (Δ[1] : SSet.{u})) ≫ LeftExtensionCylinder.prismIn q)
    (LeftExtensionCylinder.targetIn q) (by rw [SSet.ι₀_comp_assoc]; rfl)
    (by
      rw [SSet.ι₁_comp_assoc, LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
      exact congrArg (· ≫ LeftExtensionCylinder.targetIn q)
        ((pullback.condition (f := q) (g := 𝟙 S)).trans (Category.comp_id _)))

@[reassoc]
private theorem inl_rightIdentityToCylinder : inl (Over.mk q) (Over.mk (𝟙 S)) ≫ rightIdentityToCylinder q =
    LeftExtensionCylinder.sourceIn q := inl_desc _ _ _ _ _

@[reassoc]
private theorem inr_rightIdentityToCylinder : inr (Over.mk q) (Over.mk (𝟙 S)) ≫ rightIdentityToCylinder q =
    LeftExtensionCylinder.targetIn q := inr_desc _ _ _ _ _

@[reassoc]
private theorem middle_rightIdentityToCylinder : middle (Over.mk q) (Over.mk (𝟙 S)) ≫ rightIdentityToCylinder q =
    ((pairsRightIdentityIso q).hom ▷ (Δ[1] : SSet.{u})) ≫
      LeftExtensionCylinder.prismIn q := middle_desc _ _ _ _ _

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative fat join with the identity over the target is the actual
time-one extension cylinder of the displayed index projection. -/
def leftExtensionCylinderIso : LeftExtensionCylinder q ≅ carrier (Over.mk q) (Over.mk (𝟙 S)) where
  hom := cylinderToRightIdentity q
  inv := rightIdentityToCylinder q
  hom_inv_id := by
    apply (LeftExtensionCylinder.isPushout q).hom_ext
    · rw [prismIn_cylinderToRightIdentity_assoc, middle_rightIdentityToCylinder,
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · rw [targetIn_cylinderToRightIdentity_assoc, inr_rightIdentityToCylinder, Category.comp_id]
  inv_hom_id := by
    apply hom_ext
    · rw [inl_rightIdentityToCylinder_assoc]
      change (SSet.ι₀ ≫ LeftExtensionCylinder.prismIn q) ≫ cylinderToRightIdentity q = _
      rw [Category.assoc, prismIn_cylinderToRightIdentity, SSet.ι₀_comp_assoc,
        ι₀_middle, ← Category.assoc,
        show (pairsRightIdentityIso q).inv ≫ first (Over.mk q) (Over.mk (𝟙 S)) = 𝟙 J from
          (pairsRightIdentityIso q).inv_hom_id, Category.id_comp, Category.comp_id]
    · rw [middle_rightIdentityToCylinder_assoc, prismIn_cylinderToRightIdentity,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · rw [inr_rightIdentityToCylinder_assoc, targetIn_cylinderToRightIdentity, Category.comp_id]
      rfl

@[reassoc]
theorem targetIn_leftExtensionCylinderIso : LeftExtensionCylinder.targetIn q ≫
    (leftExtensionCylinderIso q).hom = inr (Over.mk q) (Over.mk (𝟙 S)) := targetIn_cylinderToRightIdentity q

@[reassoc]
theorem sourceIn_leftExtensionCylinderIso : LeftExtensionCylinder.sourceIn q ≫
    (leftExtensionCylinderIso q).hom = inl (Over.mk q) (Over.mk (𝟙 S)) := by
  rw [← cancel_mono (leftExtensionCylinderIso q).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (inl_rightIdentityToCylinder q).symm

@[reassoc]
theorem prismIn_leftExtensionCylinderIso : LeftExtensionCylinder.prismIn q ≫
    (leftExtensionCylinderIso q).hom = ((pairsRightIdentityIso q).inv ▷ (Δ[1] : SSet.{u})) ≫
      middle (Over.mk q) (Over.mk (𝟙 S)) := prismIn_cylinderToRightIdentity q

end
end HigherToposTheory.RelativeFatJoin
