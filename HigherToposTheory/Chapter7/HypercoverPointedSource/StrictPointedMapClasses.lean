module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMap
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedSphereHom
import all HigherToposTheory.Chapter5.FilteredRelativeProbes
import all HigherToposTheory.Chapter5.FilteredRelativeClasses
import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison

/-! On a literal strict based map, the comparison of mapping fibre
components reads the same representative. -/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve FilteredRelativeProbes BifibrantSliceMappingComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private def standardPointedMap {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    {m : Y.obj ⟶ Z.obj // (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj) ≫ m = SSet.const z} :=
  ⟨f.hom, (SSet.const_comp y f.hom).trans (congrArg SSet.const hf)⟩

private abbrev originalStrictMapPoint {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    (originallyPointed z ⟶[SSet.{u+1}] originallyPointed y) _⦋0⦌ :=
  ((strictFibers kPoint.{u}).point (originalStrictPointedMap y z f hf)).app (op ⦋0⦌) PUnit.unit

private theorem liftedKanMapPoint {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    ((Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op)).app
        (op ⦋0⦌) PUnit.unit =
      ULift.up (SSet.yonedaEquiv (functionSpaceDiagramPoint f.hom)) := by
  have h := unitToPoint_point f.hom
  change ULift.up ((eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op).app (op ⦋0⦌) PUnit.unit) = _
  apply congrArg ULift.up
  have ht := congrArg (fun k : (𝟙_ SSet.{u}) ⟶ (ihom Y.obj).obj Z.obj =>
    k.app (op ⦋0⦌) PUnit.unit) h
  refine ht.symm.trans ?_
  change (functionSpaceDiagramPoint f.hom).app (op ⦋0⦌) (unitToPoint.hom.app (op ⦋0⦌) PUnit.unit) = _
  apply congrArg ((functionSpaceDiagramPoint f.hom).app (op ⦋0⦌))
  apply stdSimplex.objEquiv.injective
  ext j
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

private theorem originalStrictPointedMapFiber_vertex {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    (originalPointedKanFiberIso y z).hom.app (op ⦋0⦌) (originalStrictMapPoint y z f hf) =
      ULift.up (FilteredRelativeProbes.vertex _ _ (standardPointedMap y z f hf)) := by
  apply ULift.down_injective
  apply fst_vertex_injective
  let θ := (strictFibers kPoint.{u}).point (originalStrictPointedMap y z f hf)
  let e := originalPointedKanFiberIso y z
  let F := pullback.fst (standardRestriction y Z) (standardTargetPoint z)
  let G := pullback.fst (strictRestriction y z) (strictTargetPoint z)
  let d := op ⦋0⦌
  let w := FilteredRelativeProbes.vertex _ _ (standardPointedMap y z f hf)
  have h : (θ ≫ e.hom) ≫ L.map F = (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} f.op) :=
    (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) (originalPointedKanFiberIso_fst y z)).trans
      (originalStrictPointedMap_fst y z f hf))
  have ht := (ConcreteCategory.congr_hom (NatTrans.congr_app h d) PUnit.unit).trans (liftedKanMapPoint f)
  change F.app d ((e.hom.app d (θ.app d PUnit.unit)).down) = F.app d w
  refine (congrArg ULift.down ht).trans ?_
  rw [FilteredRelativeProbes.vertex_fst]
  rfl

/-- At a given strict based map the fibre component equivalence agrees
with the class of the very same map in the standard point fibre. -/
theorem strictFiberComponentsEquiv_strictMap {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌)
    (f : Y ⟶ Z) (hf : f.hom.app (op ⦋0⦌) y = z) :
    strictFiberComponentsEquiv y z (π₀.mk (originalStrictMapPoint y z f hf)) =
      classOf (SSet.const y) (SSet.const z) (standardPointedMap y z f hf) := by
  change (liftComponentsEquiv _).symm
    (π₀.mk ((originalPointedKanFiberIso y z).hom.app (op ⦋0⦌) (originalStrictMapPoint y z f hf))) = _
  rw [originalStrictPointedMapFiber_vertex]
  rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
