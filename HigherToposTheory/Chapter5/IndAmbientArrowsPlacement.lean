module

public import HigherToposTheory.Chapter5.IndAmbientArrows
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory.IndAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The actual right mapping space between lifted vertices is the degreewise
lift of the original right mapping space. -/
def liftRightMappingSpaceIso {B : SSet.{u}} (x y : B _⦋0⦌) :
    lift.{u, w}.obj (HigherToposTheory.rightMappingSpace x y) ≅
      HigherToposTheory.rightMappingSpace (C := lift.{u, w}.obj B) (ULift.up x) (ULift.up y) := by
  let F := lift.{u, w}
  let p := leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ B)
  let q := leftJoinExtensionsProjection (SSet.const (ULift.up y) : Δ[0] ⟶ F.obj B)
  let a := uliftPointOvercategoryIso.{u, w} y
  let b := uliftStdIso.{u, w} ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F lift SSet.uliftFunctor
    infer_instance
  have h : IsPullback
      (F.map (pullback.fst p (SSet.const x)) ≫ a.hom)
      (F.map (pullback.snd p (SSet.const x)) ≫ b.hom)
      q (SSet.const (ULift.up x)) :=
    ((IsPullback.of_hasPullback p (SSet.const x)).map F).of_iso
      (Iso.refl _) a b (Iso.refl _) (Category.id_comp _).symm (Category.id_comp _).symm
      ((Category.comp_id _).trans (uliftPointOvercategoryIso_projection y).symm) (by
        change F.map (SSet.const x) ≫ 𝟙 _ = b.hom ≫ SSet.const (ULift.up x)
        rw [Category.comp_id]
        exact (b.hom_inv_id_assoc _).symm.trans (congrArg (b.hom ≫ ·) (lift_const.{u, w} x)))
  exact F.mapIso (rightMappingSpaceIso x y) ≪≫ h.isoPullback ≪≫
    (rightMappingSpaceIso (X := F.obj B) (ULift.up x) (ULift.up y)).symm

end
end HigherToposTheory.IndAmbient
