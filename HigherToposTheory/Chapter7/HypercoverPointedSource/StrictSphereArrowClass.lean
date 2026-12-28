module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMapClasses
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedSphereRepresentative
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedSphereHom
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-! The positive group comparison sends the class of an ordinary
strict pointed sphere arrow to its literal class in the original sphere. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve FilteredRelativeProbes SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

private theorem restrictionClass_cast {X Y : SSet.{u}} {p q : (Δ[0] : SSet.{u}) ⟶ X}
    (h : p = q) (b : (Δ[0] : SSet.{u}) ⟶ Y) (f : X ⟶ Y) (hf : p ≫ f = b) :
    Equiv.cast (congrArg (fun r => π₀ (simplicialRestrictionFiber r b)) h)
        (classOf p b ⟨f, hf⟩) = classOf q b ⟨f, (congrArg (· ≫ f) h).symm.trans hf⟩ := by
  subst q
  rfl

private theorem sphereClass_point_cast {X : SSet.{u}} [X.KanComplex] {n : ℕ} {x y : X _⦋0⦌}
    (h : x = y) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
    (hf : f.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup X n) h) (sphereClass f hf) =
      sphereClass f (hf.trans h) := by
  subst y
  rfl

private def originalCompletedBasedSphere (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (f : sourceSphere.{u} n ⟶ Z) (hf : f.hom.app (op ⦋0⦌) (sourceSphereVertex n) = z) :
    {g : (sourceSphere.{u} n).obj ⟶ Z.obj // completedSpherePoint n ≫ g = SSet.const z} :=
  ⟨f.hom, (congrArg (· ≫ f.hom) (completedSpherePoint_eq_const n)).trans
    ((SSet.const_comp _ _).trans (congrArg SSet.const hf))⟩

/-- On a strict sphere arrow, the entire strict-fibre equivalence
computes restriction of the same map along the sphere completion. -/
theorem strictSphereFiberGroupEquiv_strictMap (n : ℕ) {Z : KanCat.{u}} (z : Z.obj _⦋0⦌)
    (f : sourceSphere.{u} n ⟶ Z) (hf : f.hom.app (op ⦋0⦌) (sourceSphereVertex n) = z) :
    strictSphereFiberGroupEquiv (Z := Z) n z
        (π₀.mk (originalStrictMapPoint (sourceSphereVertex n) z f hf)) =
      let : Z.obj.KanComplex := Z.property
      sphereClass (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u}) ≫ f.hom) hf := by
  let : Z.obj.KanComplex := Z.property
  let y := sourceSphereVertex.{u} n
  let c : (Δ[0] : SSet.{u}) ⟶ Z.obj := SSet.const z
  let r := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ (sourceSphere n).obj)
  let b := completedSpherePoint.{u} n
  let h := (completedSpherePoint_eq_const n).symm
  let hz : SSet.yonedaEquiv (SSet.const z) = z := SSet.yonedaEquiv_const z
  let G := (completedSphereFiberGroupEquiv (Z := Z.obj) n c).trans
    (Equiv.cast (congrArg (SimplicialHomotopyGroup Z.obj (n + 1)) hz))
  let E := Equiv.cast (congrArg (fun T : SSet.{u} => π₀ T) (sphereConst_fiber_eq n z))
  let a := standardPointedMap y z f hf
  let a' := originalCompletedBasedSphere n z f hf
  let a₀ := restrictCompletedSphereRepresentative n c a'
  have hr : E (classOf r c a) = classOf b c a' :=
    restrictionClass_cast h c f.hom a.property
  change G (E (strictFiberComponentsEquiv (Y := sourceSphere n) (Z := Z) y z (π₀.mk (originalStrictMapPoint y z f hf)))) = _
  rw [strictFiberComponentsEquiv_strictMap, hr]
  exact ((congrArg (Equiv.cast (congrArg (SimplicialHomotopyGroup Z.obj (n + 1)) hz))
    (completedSphereFiberGroupEquiv_classOf n c a')).trans
      (sphereClass_point_cast hz a₀.val (pointedProbe_base a₀)))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
