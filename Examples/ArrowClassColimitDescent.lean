module

import HigherToposTheory.Chapter6.ArrowClassColimitDescent
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-! Restriction over a colimit cone on a diagram that traverses the walking isomorphism. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoints curry_arrowEndpoint leftCylinderEndpoint
  quasicategoryIsofibrations_arrowEndpoints)
open HigherToposTheory.ArrowClassColimitDescent
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.ArrowClassColimitDescent

noncomputable section

private abbrev walk := coherentIso.{0}
private abbrev K := nerve (Fin 2)

private theorem walkKanComplex : walk.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private def diagram : Fin 2 ⥤ WalkingIso.{0} where
  obj i := WalkingIso.equivBool.{0}.symm (i = 1)
  map _ := default
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def q : simplicialRightCone K ⟶ walk :=
  nerveCoconeDiagram (coconeOfDiagramTerminal (Fin.isTerminalLast 1) diagram)

private theorem q_colimit : IsColimitDiagram q :=
  (isColimitDiagram_nerveCoconeDiagram_iff _).2
    ⟨colimitOfDiagramTerminal (Fin.isTerminalLast 1) diagram⟩

private theorem walkArrowTarget : IsCartesianFibration (arrowEndpoint walk 1) := by
  let : walk.KanComplex := walkKanComplex
  apply isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
  rw [← show arrowEndpoints walk ≫ snd walk walk = arrowEndpoint walk 1 from lift_snd _ _]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints _)
    (SSet.quasicategoryIsofibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct walk walk)
        terminalIsTerminal) (SSet.quasicategoryIsofibrations_terminal_from walk))

private theorem walkColimits (d : K ⟶ walk) : ∃ c, IsInfinityColimit d c := by
  let F := (nerveFunctor.{0,0}.preimage (X := Cat.of (Fin 2)) (Y := Cat.of WalkingIso) d).toFunctor
  have hF : nerveMap F = d := nerveFunctor.map_preimage (X := Cat.of (Fin 2)) (Y := Cat.of WalkingIso) d
  let c := nerveCoconeDiagram (coconeOfDiagramTerminal (Fin.isTerminalLast 1) F)
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, (nerveCoconeDiagram_inl _).trans hF⟩, ?_⟩
  apply (isInfinityColimit_iff_isColimitDiagram d _).2
  rw [Equiv.apply_symm_apply]
  exact (isColimitDiagram_nerveCoconeDiagram_iff _).2
    ⟨colimitOfDiagramTerminal (Fin.isTerminalLast 1) F⟩

/-- The fixed-target restriction lifts boundaries on a cone whose two
original diagram vertices have distinct images. -/
example :
    (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) ≠
      (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) ∧
    trivialKanFibrations (colimitSourceRestriction
      (S := (Set.univ : Set ((Δ[1] : SSet.{0}) ⟶ walk))) q) := by
  let : walk.KanComplex := walkKanComplex
  refine ⟨?_, trivialKanFibrations_colimitSourceRestriction q q_colimit walkArrowTarget walkColimits⟩
  have hq : simplicialRightConeDiagram.app K ≫ q = nerveMap diagram :=
    nerveCoconeDiagram_inl _
  rw [hq]
  intro h
  have he := congrArg (WalkingIso.equivBool.{0} ∘ nerveEquiv) h
  change WalkingIso.equivBool.{0} (diagram.obj 0) = WalkingIso.equivBool.{0} (diagram.obj 1) at he
  simp [diagram] at he

private def identities : walk ⟶ (ihom (Δ[1] : SSet.{0})).obj walk :=
  curry (snd Δ[1] walk)

private def equivalenceArrows : Set ((Δ[1] : SSet.{0}) ⟶ walk) :=
  {f | SSet.yonedaEquiv f ∈ (equivalenceCore walk).obj (op ⦋1⦌)}

private theorem mem_equivalenceArrows (f : (Δ[1] : SSet.{0}) ⟶ walk) :
    f ∈ equivalenceArrows := by
  let : walk.KanComplex := walkKanComplex
  apply range_le_equivalenceCore_of_kanComplex (𝟙 walk) (op ⦋1⦌)
  exact ⟨SSet.yonedaEquiv f, rfl⟩

private theorem identities_endpoint (i : Fin 2) : identities ≫ arrowEndpoint walk i = 𝟙 walk := by
  rw [identities, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]

private theorem identities_cartesian (e : (Δ[1] : SSet.{0}) ⟶ walk) :
    IsLimitDiagram (arrowCoherentSquare (e ≫ identities)) := by
  let : walk.KanComplex := walkKanComplex
  let : InnerFibration (arrowEndpoint walk 1) := arrowTarget_innerFibration
  refine (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    ((isCartesianEdge_iff_shared _ _).2 (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _ ?_))
  obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp
    (mem_equivalenceArrows e)
  refine ⟨(i.map identities).ofEq ?_⟩
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The original cone and its identity transformation give a vertex of `C¹`.
The component at its original apex is in the equivalence class, and the
transformation's original squares are pullbacks. -/
example :
    ∃ x : (colimitSourceTransformations equivalenceArrows q : SSet.{0}) _⦋0⦌,
      transformation q x.val = q ≫ identities ∧
      apexComponent (transformation q x.val) =
        SSet.const (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∧
      apexComponent (transformation q x.val) ∈ equivalenceArrows ∧
      IsCartesianTransformation (transformation q x.val) := by
  let a := q ≫ identities
  have ha (i : Fin 2) : a ≫ arrowEndpoint walk i = q := by
    rw [Category.assoc, identities_endpoint, Category.comp_id]
  let E := PointwiseKanExtension.strictSectionVertexEquiv (arrowEndpoint walk 1) q
  let x := E.symm ⟨a, ha 1⟩
  have hx : transformation q x = a := congrArg Subtype.val (E.apply_symm_apply ⟨a, ha 1⟩)
  have hc : IsCartesianTransformation a := fun e ↦ by
    rw [← Category.assoc]
    exact identities_cartesian (e ≫ q)
  have hSrc : IsColimitDiagram (transformation q x ≫ arrowEndpoint walk 0) :=
    ((congrArg (· ≫ arrowEndpoint walk 0) hx).trans (ha 0)).symm ▸ q_colimit
  have hmem : x ∈ (colimitSourceTransformations equivalenceArrows q).obj (op ⦋0⦌) := by
    apply (mem_colimitSourceTransformations_vertex q x).2
    refine ⟨hSrc, ?_, fun w ↦ mem_equivalenceArrows _⟩
    have hc' : IsCartesianTransformation (transformation q x) := hx.symm ▸ hc
    intro e
    exact (Category.assoc e (simplicialJoinInl K Δ[0]) (transformation q x)) ▸ hc' _
  refine ⟨⟨x, hmem⟩, hx, ?_, mem_equivalenceArrows _, hx.symm ▸ hc⟩
  rw [hx, apexComponent, component_precomp]
  let w : walk _⦋0⦌ := q.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hw : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ identities) =
      identities.app (op ⦋0⦌) w := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change arrowVertexEquiv walk (identities.app (op ⦋0⦌) w) = SSet.const w
  rw [← hw, identities, ← curry_natural_left, arrowVertexEquiv_yonedaEquiv_curry,
    CartesianMonoidalCategory.whiskerLeft_snd,
    CartesianMonoidalCategory.lift_snd_assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

end

end HigherToposTheory.Examples.ArrowClassColimitDescent
