module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedSphereHom
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeComponents
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-! At a literal point of the original spaces, the compact probe
components are the positive group at that same point. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

private abbrev originalPointedObject {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :=
  SSet.HomotopyCategory.mk (kanPointVertex (pointHom (Y := Y) y))

private theorem comparedVertexObject_op {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    (opHomotopyEquiv (simplicialUndercategory onePointSpaceVertex.{u})).functor.obj
        (comparedVertexObject (Y := Y) y) = op (originalPointedObject (Y := Y) y) := by
  let p := kanPointVertex (pointHom (Y := Y) y)
  let q := (pointedKanComparison.{u}).app (op ⦋0⦌) (BifibrantSliceNerve.strictVertex kPoint (originallyPointed y))
  have h := congrArg SSet.yonedaEquiv (originalPointedKanComparison_vertex (pointHom (Y := Y) y))
  have hq : SSet.opObjEquiv q = p := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, reversePoint, opFunctor_map_const_vertex,
      Iso.inv_hom_id_assoc, SSet.yonedaEquiv_const] at h
    exact (congrArg SSet.opObjEquiv h).trans (Equiv.apply_symm_apply _ _)
  exact congrArg (fun x => op (SSet.HomotopyCategory.mk x)) hq

private def originalPointedSphereHomEquiv (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    (originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶
      originalPointedObject (Y := Z) z) ≃ SimplicialHomotopyGroup Z.obj (n + 1) z := by
  let A := originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n)
  let B := originalPointedObject (Y := Z) z
  let P := simplicialUndercategory onePointSpaceVertex.{u}
  let c := (opHomotopyEquiv P).functor
  let e := (opHomotopyEquiv P).fullyFaithfulFunctor
  let y := comparedVertexObject (Y := sourceSphere n) (sourceSphereVertex n)
  let w := comparedVertexObject (Y := Z) z
  let e₁ : (A ⟶ B) ≃ (op B ⟶ op A) := (CategoryTheory.opEquiv (op B) (op A)).symm
  let hA : c.obj y = op A := comparedVertexObject_op (Y := sourceSphere n) (sourceSphereVertex n)
  let hB : c.obj w = op B := comparedVertexObject_op (Y := Z) z
  let e₂ : (op B ⟶ op A) ≃ (c.obj w ⟶ c.obj y) :=
    Equiv.cast (congrArg₂ (fun (s t : P.HomotopyCategoryᵒᵖ) => s ⟶ t) hB.symm hA.symm)
  let e₃ : (c.obj w ⟶ c.obj y) ≃ (w ⟶ y) := (e.homEquiv (X := w) (Y := y)).symm
  exact e₁.trans (e₂.trans (e₃.trans (originalPointedSphereHomGroupEquiv (Z := Z) n z)))

/-- The compact sphere test on the actual pointed vertex has the positive
group at its literal point as its component type. -/
def originalPointedProbeComponentsEquiv (n : ℕ) {Z : KanCat.{u+1}} (z : Z.obj _⦋0⦌) :
    (mapHomotopyCategory (sphereYoneda.{u} n) ⋙ spacesπ₀).obj
        (SSet.HomotopyCategory.mk (ULift.up (kanPointVertex (pointHom (Y := Z) z)))) ≃
      SimplicialHomotopyGroup Z.obj (n + 1) z := by
  let P := simplicialUndercategory onePointSpaceVertex.{u+1}
  let a := pointedSourceSphere.{u+1} n
  let b := kanPointVertex (pointHom (Y := Z) z)
  let F := homotopyCategoryULiftEquivalence.{u+3} P
  let e₁ := (sphereProbeCorepresentable.{u} n).homEquiv (Y := SSet.HomotopyCategory.mk (ULift.up b))
  let e₂ := F.fullyFaithfulFunctor.homEquiv (X := SSet.HomotopyCategory.mk (ULift.up a))
    (Y := SSet.HomotopyCategory.mk (ULift.up b))
  have e₃ := originalPointedSphereHomEquiv (Z := Z) n z
  exact e₁.symm.trans (e₂.trans e₃)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
