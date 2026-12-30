module

import HigherToposTheory.Chapter5.AccessibleFunctorSmallSlices
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u v

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

local instance : I.{u}.Quasicategory := quasicategory_stdSimplex 1

set_option backward.isDefEq.respectTransparency false in
/-- The original Ind-Yoneda diagram of the walking arrow has a small model
of its literal functor comma. Each evaluated tip is the representable at
the specified endpoint. -/
theorem originalIndDiagram_smallComma_and_tip {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    let F := printedIndYoneda I.{u} hκ
    let i := (ihom (Lift.obj I.{u})).map F
    let p := functionSpaceDiagramPoint F
    (∃ B : SSet.{u}, Nonempty (Lift.obj B ≅ joinComma i p)) ∧
      ∀ e : Fin 2,
        simplicialRightConePoint.app (joinComma i p) ≫ joinCommaCone i p ≫
          evalAtVertex (ULift.up (stdSimplex.obj₀Equiv.symm e)) (indObjects I κ : SSet.{u + 1}) =
          SSet.const (printedIndYonedaVertex hκ (stdSimplex.obj₀Equiv.symm e)) := by
  let F := printedIndYoneda I.{u} hκ
  let : FunctorToTypes.Small.{u} (Lift.obj I.{u}) := fun d ↦ small_of_injective
    (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (I.{u}.obj d) → I.{u}.obj d))
  let : FunctorToTypes.Small.{u} (joinComma ((ihom (Lift.obj I.{u})).map F)
      (functionSpaceDiagramPoint F)) := by
    let (B : SSet.{u}) : FunctorToTypes.Small.{u} (Lift.obj B) := fun d ↦ small_of_injective
      (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (B.obj d) → B.obj d))
    exact degreewiseSmall_joinDiagramComma_of_monoToPresheaves (indObjects I.{u} κ).ι F F
  refine ⟨⟨FunctorToTypes.shrink.{u} _, ⟨simplicialShrinkLiftIso _⟩⟩, fun e ↦ ?_⟩
  let i := (ihom (Lift.obj I.{u})).map F
  let p := functionSpaceDiagramPoint F
  let z : (Lift.obj I.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm e)
  change simplicialJoinInr (joinComma i p) (Δ[0] : SSet.{u + 1}) ≫ joinCommaCone i p ≫
    evalAtVertex z (indObjects I κ : SSet.{u + 1}) = _
  rw [← Category.assoc, joinCommaCone_tip, functionSpaceDiagramPoint_eval, SSet.const_comp]
