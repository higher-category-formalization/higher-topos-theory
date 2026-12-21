module

import HigherToposTheory.Chapter3.RelativeNerveCofibrations
import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-! Attaching a moving edge and enlarging its marking over the walking arrow. -/

open CategoryTheory MorphismProperty HigherToposTheory HigherToposTheory.RelativeNerve Opposite
open scoped Simplicial

noncomputable section

private abbrev Base := nerve (Fin 2)
private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private def chain : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ step
private def baseEdge : (Δ[1] : SSet.{0}) ⟶ Base := SSet.yonedaEquiv.symm chain

private def attachEdge : Over.mk ((SSet.boundary 1).ι ≫ baseEdge) ⟶ Over.mk baseEdge :=
  Over.homMk (SSet.boundary 1).ι rfl

private def newEdge : LeftAdjointSimplex (Over.mk baseEdge) 1 (op ⦋1⦌) where
  simplex := SSet.stdSimplex.objMk .id
  base := chain
  over := by
    change SSet.yonedaEquiv baseEdge = chain
    exact Equiv.apply_symm_apply _ _
  hom := 𝟙 _

-- The original free diagram adds a simplex over the nonidentity index edge.
-- At the target index this simplex is absent from the image of the boundary.
example :
    (letI := kanQuillenModelCategory.{0}
     projectiveCofibrations (Fin 2) (SSet.{0}) (leftAdjointFunctor.map attachEdge)) ∧
    newEdge.base.obj 0 ≠ newEdge.base.obj 1 ∧
    ¬ ∃ t, ((leftAdjointFunctor.map attachEdge).app 1).app (op ⦋1⦌) t = newEdge := by
  refine ⟨projectiveCofibrations_leftAdjoint_map attachEdge
    ((covariantCofibrations_iff _).2 (inferInstanceAs (Mono (SSet.boundary 1).ι))),
    by decide, ?_⟩
  rintro ⟨t, ht⟩
  have h : t.simplex.val = newEdge.simplex :=
    congrArg (fun s : LeftAdjointSimplex (Over.mk baseEdge) 1 (op ⦋1⦌) ↦ s.simplex) ht
  apply SSet.stdSimplex.notMem_boundary 1
  change newEdge.simplex ∈ (SSet.boundary 1).obj (op ⦋1⦌)
  exact h ▸ t.simplex.property

private abbrev sharpBase : MarkedSSetOver Base := Over.mk (𝟙 (MarkedSSet.sharp.obj Base))
private abbrev addMarking := (MarkedSSet.flatOverAdjunction Base).counit.app sharpBase
private abbrev flatBase := (MarkedSSet.flatOver Base).obj ((MarkedSSet.forgetOver Base).obj sharpBase)

private def freeEdge : LeftAdjointSimplex ((MarkedSSet.forgetOver Base).obj flatBase) 1 (op ⦋1⦌) :=
  ⟨chain, chain, rfl, 𝟙 _⟩

private def freeEdgeMap : (Δ[1] : SSet.{0}) ⟶ ((markedLeftAdjointFunctor.obj flatBase).obj 1).obj :=
  SSet.yonedaEquiv.symm freeEdge

private theorem baseEdge_not_flat : baseEdge ∉ (MarkedSSet.flat.obj Base).marked := by
  rintro ⟨x, hx⟩
  have h : SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ Base) = chain :=
    (congrArg SSet.yonedaEquiv hx).trans (Equiv.apply_symm_apply _ _)
  have h₀ := congrArg (fun σ : ComposableArrows (Fin 2) 1 ↦ σ.obj 0) h
  have h₁ := congrArg (fun σ : ComposableArrows (Fin 2) 1 ↦ σ.obj 1) h
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

-- The second clause applies even when the map only adds a marking. The
-- moving free edge is unmarked at input and its actual image is marked.
example :
    ((MarkedSSet.cofibrations.rlp).functorCategory (Fin 2)).llp
      (markedLeftAdjointFunctor.map addMarking) ∧
    freeEdgeMap ∉ ((markedLeftAdjointFunctor.obj flatBase).obj 1).marked ∧
    freeEdgeMap ≫ ((markedLeftAdjointFunctor.map addMarking).app 1).hom ∈
      ((markedLeftAdjointFunctor.obj sharpBase).obj 1).marked := by
  have hmono : Mono addMarking.left.hom := by
    rw [MarkedSSet.flatOverAdjunction_counit_hom]
    change Mono (𝟙 Base)
    infer_instance
  refine ⟨projectiveCofibrations_markedLeftAdjoint_map addMarking
    ((MarkedSSet.cofibrations_iff addMarking.left).2 hmono), ?_, trivial⟩
  have input :
      freeEdgeMap ≫ leftAdjointValueToInput ((MarkedSSet.forgetOver Base).obj flatBase) 1 =
        baseEdge := by
    let X := (MarkedSSet.forgetOver Base).obj flatBase
    change SSet.yonedaEquiv.symm freeEdge ≫ leftAdjointValueToInput X 1 = baseEdge
    exact SSet.yonedaEquiv_symm_comp (X := (leftAdjointFunctor.obj X).obj 1)
      freeEdge (leftAdjointValueToInput X 1)
  intro h
  change freeEdgeMap ≫ leftAdjointValueToInput ((MarkedSSet.forgetOver Base).obj flatBase) 1 ∈
    (MarkedSSet.flat.obj Base).marked at h
  exact baseEdge_not_flat (input ▸ h)
