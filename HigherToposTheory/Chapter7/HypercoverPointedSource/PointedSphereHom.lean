module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictHomStage
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedSphereFiber
import all HigherToposTheory.Chapter4.RepresentableSpacesFunctors

/-! The ordinary strict comparison at the two original vertices computes
the group through the original completed sphere restriction. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

private theorem completedSpherePoint_eq_const (n : ℕ) :
    completedSpherePoint.{u} n = SSet.const (sourceSphereVertex.{u} n) :=
  SSet.const_comp _ _

private theorem sphereConst_fiber_eq (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    simplicialRestrictionFiber (SSet.const (sourceSphereVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ (sourceSphere n).obj)
        (SSet.const z) =
      simplicialRestrictionFiber (completedSpherePoint n) (SSet.const z) :=
  congrArg (fun f => simplicialRestrictionFiber f (SSet.const z)) (completedSpherePoint_eq_const n).symm

private def strictFiberComponentsEquiv {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    π₀ (originallyPointed (Y := Z) z ⟶[SSet.{u+1}] originallyPointed (Y := Y) y) ≃
      π₀ (simplicialRestrictionFiber (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj) (SSet.const z)) := by
  let i := originalPointedKanFiberIso (Y := Y) (Z := Z) y z
  let p := simplicialRestrictionFiber (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj) (SSet.const z)
  let h : π₀ (originallyPointed (Y := Z) z ⟶[SSet.{u+1}] originallyPointed (Y := Y) y) ≃
      π₀ (L.obj p) :=
    Equiv.ofBijective (mapπ₀ i.hom) ((isIso_iff_bijective (π₀Functor.map i.hom)).1 inferInstance)
  exact h.trans (liftComponentsEquiv p).symm

private def strictSphereFiberGroupEquiv (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    π₀ (originallyPointed (Y := Z) z ⟶[SSet.{u+1}]
        originallyPointed (Y := sourceSphere n) (sourceSphereVertex n)) ≃
      SimplicialHomotopyGroup Z.obj (n + 1) z := by
  let : Z.obj.KanComplex := Z.property
  let e := strictFiberComponentsEquiv (Y := sourceSphere n) (Z := Z) (sourceSphereVertex n) z
  let g := Equiv.cast (congrArg (fun T : SSet.{u} => π₀ T) (sphereConst_fiber_eq n z))
  have hz : SSet.yonedaEquiv (SSet.const z) = z := SSet.yonedaEquiv_const z
  let h := (completedSphereFiberGroupEquiv (Z := Z.obj) n (SSet.const z)).trans
    (Equiv.cast (congrArg (SimplicialHomotopyGroup Z.obj (n + 1)) hz))
  exact e.trans (g.trans h)

/-- The ordinary hom between the exact compared pointed Kan vertices
computes the positive group at the stipulated point. -/
def originalPointedSphereHomGroupEquiv (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    (comparedVertexObject (Y := Z) z ⟶ comparedVertexObject (Y := sourceSphere n) (sourceSphereVertex n)) ≃
      SimplicialHomotopyGroup Z.obj (n + 1) z :=
  let y := sourceSphereVertex.{u} n
  let e : (comparedVertexObject (Y := Z) z ⟶ comparedVertexObject (Y := sourceSphere n) y) ≃
      (strictVertexObject (Y := Z) z ⟶ strictVertexObject (Y := sourceSphere n) y) :=
    (originalPointedKanComparisonFullyFaithful.homEquiv
      (X := strictVertexObject (Y := Z) z) (Y := strictVertexObject (Y := sourceSphere n) y)).symm
  e.trans ((strictVertexHomComponents (Y := sourceSphere n) (Z := Z) y z).trans
    (strictSphereFiberGroupEquiv (Z := Z) n z))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
