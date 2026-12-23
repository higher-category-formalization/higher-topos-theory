module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (F : Dg D)

private abbrev unstraightenedLabelSource :=
  (coherentMarkedUnstraighteningFunctor φ).obj ((restrict i).obj F)

private abbrev unstraightenedLabelTarget :=
  (coherentMarkedUnstraighteningFunctor ψ).obj F

private def unstraighteningLabelProjection :
    (Over.map (sharp.map p)).obj (unstraightenedLabelSource i φ F) ⟶ unstraightenedLabelTarget ψ F :=
  ((Over.mapPullbackAdj (sharp.map p)).homEquiv _ _).symm
    ((coherentMarkedUnstraighteningPullbackIso p i φ ψ h).inv.app F)

private def unstraighteningLabelProjectionTest (X : MarkedSSetOver T)
    (f : (Over.map (sharp.map p)).obj X ⟶ unstraightenedLabelTarget ψ F) :
    (coherentMarkedStraighteningFunctor φ).obj X ⟶ (restrict i).obj F :=
  markedBaseChangeUnit p i φ ψ h X ≫
    (restrict i).map ((coherentMarkedStraighteningFunctor ψ).map f ≫ (coherentMarkedStraighteningAdjunction ψ).counit.app F)

private theorem unstraighteningLabelProjectionTest_eq (X : MarkedSSetOver T)
    (f : (Over.map (sharp.map p)).obj X ⟶ unstraightenedLabelTarget ψ F) :
    unstraighteningLabelProjectionTest p i φ ψ h F X f =
      (extendAdjunction i).homEquiv _ F
        ((coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X ≫
          ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ F).symm f) := by
  let J := extendAdjunction i
  let A := coherentMarkedStraighteningAdjunction ψ
  let v := (coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X
  let z := (coherentMarkedStraighteningFunctor ψ).map f ≫ A.counit.app F
  have h' : J.homEquiv _ _ v = markedBaseChangeUnit p i φ ψ h X := rfl
  change markedBaseChangeUnit p i φ ψ h X ≫ (restrict i).map z =
    J.homEquiv _ _ (v ≫ (A.homEquiv _ F).symm f)
  exact ((congrArg (· ≫ (restrict i).map z) h').symm.trans
    (J.homEquiv_naturality_right v z).symm).trans
      (congrArg (fun k ↦ J.homEquiv _ _ (v ≫ k)) (A.homEquiv_counit _ F f).symm)

private theorem unstraighteningLabelProjectionTest_injective (X : MarkedSSetOver T) :
    Function.Injective (unstraighteningLabelProjectionTest p i φ ψ h F X) := by
  intro f g hf
  rw [unstraighteningLabelProjectionTest_eq, unstraighteningLabelProjectionTest_eq] at hf
  apply ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ F).symm.injective
  apply (cancel_epi ((coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X)).1
  exact ((extendAdjunction i).homEquiv _ F).injective hf

private theorem unstraighteningLabelProjectionTest_projection :
    unstraighteningLabelProjectionTest p i φ ψ h F (unstraightenedLabelSource i φ F)
      (unstraighteningLabelProjection p i φ ψ h F) =
      (coherentMarkedStraighteningAdjunction φ).counit.app ((restrict i).obj F) := by
  let X := unstraightenedLabelSource i φ F
  let P := Over.mapPullbackAdj (sharp.map p)
  let A := coherentMarkedStraighteningAdjunction ψ
  let B := coherentMarkedStraighteningAdjunction φ
  let J := extendAdjunction i
  let e := coherentMarkedUnstraighteningPullbackIso p i φ ψ h
  let f := unstraighteningLabelProjection p i φ ψ h F
  let v := (coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X
  let z := (A.homEquiv _ F).symm f
  have hz : A.homEquiv _ F z = f := Equiv.apply_symm_apply _ _
  have hf : P.homEquiv _ _ f = e.inv.app F := Equiv.apply_symm_apply _ _
  have hc := coherentMarkedUnstraighteningPullbackIso_homEquiv p i φ ψ h X F z
  rw [hz, hf, Iso.inv_hom_id_app] at hc
  have hd : B.homEquiv X ((restrict i).obj F) (B.counit.app ((restrict i).obj F)) = 𝟙 X := by
    apply (B.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, B.homEquiv_counit, (coherentMarkedStraighteningFunctor φ).map_id, Category.id_comp]
  rw [unstraighteningLabelProjectionTest_eq]
  apply (B.homEquiv _ _).injective
  exact hc.symm.trans hd.symm

private theorem unstraighteningLabelProjection_changeLabel {i' : B ⟶ D} (e : i = i')
    (h' : coherentRealization.map p ≫ ψ = φ ≫ i') :
    (Over.map (sharp.map p)).map ((coherentMarkedUnstraighteningFunctor φ).map
      (eqToHom (congrArg (fun j ↦ (restrict j).obj F) e))) ≫
        unstraighteningLabelProjection p i' φ ψ h' F =
    unstraighteningLabelProjection p i φ ψ h F := by
  subst i'
  rw [eqToHom_refl, (coherentMarkedUnstraighteningFunctor φ).map_id, (Over.map (sharp.map p)).map_id, Category.id_comp]

end
end HigherToposTheory
