module

public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import all HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import Mathlib.CategoryTheory.Adjunction.Unique

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem homEquiv_rightAdjointUniq_app
    {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R Q : D ⥤ C}
    (a : L ⊣ R) (b : L ⊣ Q) {X : C} {Y : D} (f : L.obj X ⟶ Y) :
    a.homEquiv X Y f ≫ (Adjunction.rightAdjointUniq a b).hom.app Y = b.homEquiv X Y f := by
  let e := (Adjunction.rightAdjointUniq a b).hom
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc]
  change a.unit.app X ≫ R.map f ≫ e.app Y = b.unit.app X ≫ Q.map f
  rw [e.naturality, ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app]

private theorem comp_homEquiv_value
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} {M : D ⥤ E} {N : E ⥤ D}
    (a : L ⊣ R) (b : M ⊣ N) {X : C} {Y : E} (f : (L ⋙ M).obj X ⟶ Y) :
    (a.comp b).homEquiv X Y f = a.homEquiv X (N.obj Y) (b.homEquiv (L.obj X) Y f) := by
  rw [Adjunction.comp_homEquiv]
  rfl

variable {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)

/-- The actual straightening map whose right mate is the original
marked pullback comparison. -/
def coherentMarkedStraighteningPullbackLeftIso :
    Over.map (MarkedSSet.sharp.map p) ⋙ coherentMarkedStraighteningFunctor ψ ≅
      coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.extend i :=
  coherentMarkedStraighteningSourceChange p ψ ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor h) ≪≫
    coherentMarkedStraighteningTargetChange φ i

/-- The original marked pullback comparison intertwines the actual
adjunction transposes with the indicated source and target changes. -/
theorem coherentMarkedUnstraighteningPullbackIso_homEquiv
    (X : MarkedSSetOver T) (G : MarkedSimplicialPresheafDiagram D)
    (f : (coherentMarkedStraighteningFunctor ψ).obj ((Over.map (MarkedSSet.sharp.map p)).obj X) ⟶ G) :
    (Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X
      ((coherentMarkedUnstraighteningFunctor ψ).obj G)
      ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ G f) ≫
        (coherentMarkedUnstraighteningPullbackIso p i φ ψ h).hom.app G =
    (coherentMarkedStraighteningAdjunction φ).homEquiv X
      ((MarkedSimplicialPresheafDiagram.restrict i).obj G)
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G
        ((coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X ≫ f)) := by
  let A := (Over.mapPullbackAdj (MarkedSSet.sharp.map p)).comp
    (coherentMarkedStraighteningAdjunction ψ)
  let B' := (coherentMarkedStraighteningAdjunction φ).comp
    (MarkedSimplicialPresheafDiagram.extendAdjunction i)
  let e := coherentMarkedStraighteningPullbackLeftIso p i φ ψ h
  let r := coherentMarkedUnstraighteningPullbackIso p i φ ψ h
  have q : (A.ofNatIsoLeft e).homEquiv X G (e.inv.app X ≫ f) ≫ r.hom.app G =
      B'.homEquiv X G (e.inv.app X ≫ f) :=
    homEquiv_rightAdjointUniq_app (A.ofNatIsoLeft e) B' _
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, ← Category.assoc,
    Iso.hom_inv_id_app, Category.id_comp] at q
  have wA : A.homEquiv X G f = (Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X
      ((coherentMarkedUnstraighteningFunctor ψ).obj G)
      ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ G f) :=
    comp_homEquiv_value (Over.mapPullbackAdj (MarkedSSet.sharp.map p))
      (coherentMarkedStraighteningAdjunction ψ) f
  have wB : B'.homEquiv X G (e.inv.app X ≫ f) =
      (coherentMarkedStraighteningAdjunction φ).homEquiv X
        ((MarkedSimplicialPresheafDiagram.restrict i).obj G)
        ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G (e.inv.app X ≫ f)) :=
    comp_homEquiv_value (coherentMarkedStraighteningAdjunction φ)
      (MarkedSimplicialPresheafDiagram.extendAdjunction i) (e.inv.app X ≫ f)
  exact (congrArg (· ≫ r.hom.app G) wA).symm.trans (q.trans wB)

end
end HigherToposTheory
