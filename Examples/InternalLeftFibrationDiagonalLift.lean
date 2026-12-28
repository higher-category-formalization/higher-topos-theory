module

import HigherToposTheory.Chapter7.InternalLeftFibrationDiagonalLift
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all Examples.CompactArrowPointComma

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.InternalLeftFibration
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

/-! The identity left fibration over the original empty-to-point diagram lifts as one family
through the identity coefficient inclusion and retains its two different degree values. -/

example :
    let K := (Δ[1] : SSet.{1})
    let I := SSet.functionSpaceVertexEquiv K Y baseChange
    let R := (𝟙 Y)
    let J := imageDiagram R I
    let hR := LeftExactInfinityCategories.isLeftExact_id Y
    let edges (_ : Unit) := (𝟙 K)
    let b := overcategoryVertex (Edge.id J)
    let a : (diagrams edges J : SSet.{1}) _⦋0⦌ :=
      ⟨b, (mem_diagrams_obj_zero edges J b).2 (hasPullbackComparisons_identity edges J)⟩
    let d := (SSet.const a : K ⟶ (diagrams edges J : SSet.{1}))
    ∃ g : K ⟶ (diagrams edges I : SSet.{1}), AreHomotopic (g ≫ map hR edges I) d ∧
      let B := simplicialOvercategoryProjection (SSet.const J)
      ((B ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y).app (op ⦋0⦌) a.val) ≠
        ((B ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y).app (op ⦋0⦌) a.val) := by
  intro K I R J hR edges b a d
  have hff : SimplicialMap.IsFullyFaithful R :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso R)).1
  obtain ⟨g, hg⟩ := exists_lift_of_pointwise hR hff edges I d (fun t k ↦ by
    exact ⟨HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const J) ≫ evalAtVertex k Y).app (op ⦋0⦌)
        (d.app (op ⦋0⦌) t).val), ⟨Iso.refl _⟩⟩)
  refine ⟨g, hg, ?_⟩
  intro B
  have hB : B.app (op ⦋0⦌) a.val = J := simplicialOvercategoryProjection_overcategoryVertex _
  have hJ : J = I := by
    change ((ihom K).map (𝟙 Y)).app (op ⦋0⦌) I = I
    rw [CategoryTheory.Functor.map_id (ihom K) Y]
    rfl
  have h (i : Fin 2) :
      (B ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y).app (op ⦋0⦌) a.val =
        baseChange.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
    rw [NatTrans.comp_app_apply, hB, hJ]
    exact evalAtVertex_app_functionSpaceVertexEquiv _ _
  rw [h 0, h 1]
  intro hh
  have hh' : edgeEndpointPoint baseChange 0 = edgeEndpointPoint baseChange 1 := by
    simp only [edgeEndpointPoint, hh]
  rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
    HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one] at hh'
  have hVU : V = U := by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hh'
  have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
  change PEmpty = Fin 1 at hT
  exact (cast hT.symm (0 : Fin 1)).elim
