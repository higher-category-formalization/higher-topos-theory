module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeGroups
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeLeg
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedEdgeTriangle

/-! Ordinary postcomposition on the lifted compact test reads as
postcomposition at the literal original pointed vertices. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 165000

private abbrev originalProbeFunctor (n : ℕ) :=
  mapHomotopyCategory (sphereYoneda.{u} n) ⋙ spacesπ₀

private def originalPointedProbeHomDown (n : ℕ) {A : KanCat.{u+1}} (a : A.obj _⦋0⦌) :
    ((originalProbeFunctor.{u} n).obj (HomotopyCategory.mk (ULift.up (kanPointVertex (pointHom (Y := A) a))))) ≃
      (originalPointedObject (Y := sourceSphere n) (sourceSphereVertex n) ⟶ originalPointedObject (Y := A) a) :=
  let y := ULift.up.{u+3} (kanPointVertex (pointHom (Y := A) a))
  let F := homotopyCategoryULiftEquivalence.{u+3} pointedNerve.{u+1}
  (pointedProbeHomEquiv n y).symm.trans
    (F.fullyFaithfulFunctor.homEquiv (X := sphereProbeObject n) (Y := HomotopyCategory.mk y))

private abbrev originalPointedProbeGroup (n : ℕ) {A : KanCat.{u+1}} (a : A.obj _⦋0⦌) :=
  (originalPointedProbeHomDown n a).trans (originalPointedSphereHomEquiv n a)

private theorem corepresentable_inverse_map {C : Type v} [Category.{w} C] {F : C ⥤ Type u}
    {x a b : C} (e : F.CorepresentableBy x) (f : a ⟶ b) (c : F.obj a) :
    (e.homEquiv (Y := b)).symm (F.map f c) = (e.homEquiv (Y := a)).symm c ≫ f := by
  apply (e.homEquiv (Y := b)).injective
  have h := e.homEquiv_comp f ((e.homEquiv (Y := a)).symm c)
  exact ((e.homEquiv (Y := b)).apply_symm_apply _).trans
    ((congrArg (F.map f) ((e.homEquiv (Y := a)).apply_symm_apply c).symm).trans h.symm)

/-- Evaluating components after the exact lifted pointed edge is the
ordinary sphere Hom action on the original pointed edge. -/
theorem originalPointedProbeHomAction {A B : KanCat.{u+1}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (n : ℕ) (c : (originalProbeFunctor.{u} n).obj
      (HomotopyCategory.mk (ULift.up (kanPointVertex (pointHom (Y := A) a))))) :
    originalPointedProbeHomDown n b ((originalProbeFunctor.{u} n).map (homMk (edgeULiftUp.{u+3} e)) c) =
      originalPointedProbeHomDown n a c ≫ homMk e := by
  let P := pointedNerve.{u+1}
  let F := homotopyCategoryULiftDown.{u+3} P
  let a' : PSup.{u} _⦋0⦌ := ULift.up (kanPointVertex (pointHom (Y := A) a))
  let b' : PSup.{u} _⦋0⦌ := ULift.up (kanPointVertex (pointHom (Y := B) b))
  let h := (pointedProbeHomEquiv n a').symm c
  let t := homMk (edgeULiftUp.{u+3} e)
  have hYon : (pointedProbeHomEquiv n b').symm ((originalProbeFunctor.{u} n).map t c) = h ≫ t :=
    corepresentable_inverse_map (F := originalProbeFunctor.{u} n) (sphereProbeCorepresentable.{u} n) t c
  have he : F.map t = homMk e :=
    (homotopyCategoryULiftDown_map P (edgeULiftUp.{u+3} e)).trans (congrArg homMk (Edge.ext rfl))
  have hc : F.map (h ≫ t) = F.map h ≫ homMk e :=
    (F.map_comp _ _).trans (congrArg (F.map h ≫ ·) he)
  exact (congrArg (fun k : sphereProbeObject n ⟶ HomotopyCategory.mk b' => F.map k) hYon).trans hc

end
end HigherToposTheory.HoyoisEquivalenceRecognition
