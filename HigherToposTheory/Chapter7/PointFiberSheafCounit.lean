module

public import HigherToposTheory.Chapter7.ClassicalProperBaseChangeBridge
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Restricting the space-valued counit to a fiber

The Beck–Chevalley mate for the literal point square of a continuous map compares
the restriction of its counit to the counit for the projection from the fiber to the
point. The equality of the two morphisms holds before assuming invertibility of the
mate. We use the actual adjunctions on homotopy categories of sheaves of spaces.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Categories

variable {X' X Y' Y : Type*} [Category* X'] [Category* X] [Category* Y'] [Category* Y]
  {i : X' ⥤ X} {j : Y' ⥤ Y} {p : X ⥤ Y} {r : X' ⥤ Y'}
  {iL : X ⥤ X'} {jL : Y ⥤ Y'} {pL : Y ⥤ X} {rL : Y' ⥤ X'}
  (adjP : pL ⊣ p) (adjI : iL ⊣ i) (adjJ : jL ⊣ j) (adjR : rL ⊣ r)
  (square : i ⋙ p ≅ r ⋙ j)

/-- The Beck–Chevalley mate intertwines the two counits, using the canonical comparison of the
composite left adjoints. -/
theorem pushPullTransform_counit (F : X) :
    let θ := ((adjJ.comp adjR).ofNatIsoRight square.symm).leftAdjointUniq (adjP.comp adjI)
    rL.map ((pushPullTransform adjJ adjI square.hom).app F) ≫ adjR.counit.app (iL.obj F) =
      θ.hom.app (p.obj F) ≫ iL.map (adjP.counit.app F) := by
  let adj := (adjJ.comp adjR).ofNatIsoRight square.symm
  change _ = (adj.leftAdjointUniq (adjP.comp adjI)).hom.app _ ≫ _
  apply (adj.homEquiv _ _).injective
  calc
    _ = p.map (adjI.unit.app F) := by
      simp only [adj, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
        Equiv.trans_apply]
      simp only [Functor.id_obj]
      have h := (adjR.homEquiv _ _).apply_symm_apply ((pushPullTransform adjJ adjI square.hom).app F)
      simp only [Functor.comp_obj, Adjunction.homEquiv_counit] at h
      rw [h, adj_homEquiv_pushPullTransform]
      simp
    _ = _ := by
      symm
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
        Adjunction.comp_unit_app]
      simp only [Functor.comp_map, Category.assoc]
      rw [← Functor.map_comp]
      have h := adjI.unit.naturality (adjP.counit.app F)
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
      rw [← h, Functor.map_comp, ← Category.assoc, adjP.right_triangle_components, Category.id_comp]

end Categories

section PointFiber

open ClassicalProperBaseChangeBridge (pointInclusion fiberInclusion fiberToPoint)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y)) (y : Y)

local notation "Pull[" q "]" => mapHomotopyCategory (sheafPullback q)
local notation "Push[" q "]" => mapHomotopyCategory (sheafDirectImage q spaces)

/-- The comparison of the two composite direct images in the actual point-fiber square. -/
def pointFiberDirectImageIso :=
  strictSquareIso (sheafDirectImage_square spaces.{u}
    (p := uliftContinuousMap.{u, u + 1} p)
    (i := uliftContinuousMap.{u, u + 1} (pointInclusion y))
    (i' := uliftContinuousMap.{u, u + 1} (fiberInclusion p y))
    (p' := uliftContinuousMap.{u, u + 1} (fiberToPoint p y))
    (fun w ↦ congrArg ULift.up (Set.mem_singleton_iff.1 w.down.property)))

/-- Restricting the actual counit of `p^* ⊣ p_*` to the literal fiber over `y` gives
the counit for that fiber over the point, precomposed with the inverse image of the
point-square mate. The equality uses the canonical isomorphism of the composite
inverse images. -/
theorem pointFiber_counit
    (adjP : Pull[uliftContinuousMap.{u, u + 1} p] ⊣ Push[uliftContinuousMap.{u, u + 1} p]) (adjI : Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)])
    (adjJ : Pull[uliftContinuousMap.{u, u + 1} (pointInclusion y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (pointInclusion y)]) (adjR : Pull[uliftContinuousMap.{u, u + 1} (fiberToPoint p y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (fiberToPoint p y)])
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    let square := pointFiberDirectImageIso p y
    let θ := ((adjJ.comp adjR).ofNatIsoRight square.symm).leftAdjointUniq (adjP.comp adjI)
    (Pull[uliftContinuousMap.{u, u + 1} (fiberToPoint p y)]).map ((pushPullTransform adjJ adjI square.hom).app F) ≫
      adjR.counit.app ((Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)]).obj F) =
      θ.hom.app ((Push[uliftContinuousMap.{u, u + 1} p]).obj F) ≫ (Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)]).map (adjP.counit.app F) :=
  pushPullTransform_counit adjP adjI adjJ adjR (pointFiberDirectImageIso p y) F

/-- When the point-square mate is invertible, the restricted counit is invertible exactly
when the actual counit for the projection of the fiber to the point is invertible
at the restricted sheaf. -/
theorem isIso_pointFiber_counit_iff
    (adjP : Pull[uliftContinuousMap.{u, u + 1} p] ⊣ Push[uliftContinuousMap.{u, u + 1} p]) (adjI : Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)])
    (adjJ : Pull[uliftContinuousMap.{u, u + 1} (pointInclusion y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (pointInclusion y)]) (adjR : Pull[uliftContinuousMap.{u, u + 1} (fiberToPoint p y)] ⊣ Push[uliftContinuousMap.{u, u + 1} (fiberToPoint p y)])
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory)
    (h : IsIso ((pushPullTransform adjJ adjI (pointFiberDirectImageIso p y).hom).app F)) :
    IsIso ((Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)]).map (adjP.counit.app F)) ↔ IsIso (adjR.counit.app ((Pull[uliftContinuousMap.{u, u + 1} (fiberInclusion p y)]).obj F)) := by
  let θ := ((adjJ.comp adjR).ofNatIsoRight (pointFiberDirectImageIso p y).symm).leftAdjointUniq
    (adjP.comp adjI)
  rw [← isIso_comp_left_iff (θ.hom.app ((Push[uliftContinuousMap.{u, u + 1} p]).obj F)), ← pointFiber_counit p y adjP adjI adjJ adjR F]
  exact isIso_comp_left_iff _ _

end PointFiber

end
end HigherToposTheory
