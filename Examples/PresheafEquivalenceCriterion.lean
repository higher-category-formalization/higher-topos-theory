module

import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace PresheafEquivalenceCriterionExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def lower (X : SSet.{v}) : SSet.uliftFunctor.{0, v}.obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)

private abbrev F : PresheafAmbient.presheaves.{0, 0} I ⟶ printedPresheaves I :=
  (lower (printedPresheaves I)).hom

private theorem no_hom_one_to_zero :
    IsEmpty (HomotopyCategory.mk (printedYonedaVertex one) ⟶
      HomotopyCategory.mk (printedYonedaVertex zero)) := by
  refine ⟨fun u ↦ ?_⟩
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let j := printedYonedaEmbedding I
  let : (SSet.uliftFunctor.{1, 0}.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨hj⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  let u' : (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up one)) ⟶
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up zero)) := u
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hj.preimage u')
  have hsrc : g.edge.down 0 = 1 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt : g.edge.down 1 = 0 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 2) ≤ g.edge.down 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private theorem outputs_ne :
    F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex zero)) ≠
      F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex one)) := by
  intro h
  exact no_hom_one_to_zero.false (eqToHom (congrArg HomotopyCategory.mk h.symm))

private theorem F_preserves : PresheafAmbient.PreservesSmallColimits.{0} F :=
  fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso F) q).2 hq

/-- Positive moving witness for HTT Corollary 5.1.6.11: the equivalence `F` on
`P(Δ[1])` separates the two walking-arrow representables (`zero` and `one`, with
no morphism from `one` to `zero` in the homotopy category) and satisfies the
three-part characterization. -/
example :
    F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex zero)) ≠
      F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex one)) ∧
    IsEmpty (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex one))) ⟶
      HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (printedYonedaVertex zero)))) ∧
    (SimplicialMap.IsCategoricalEquivalence F ∧
      SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{0, 0} I ≫ F) ∧
      (∀ a : I _⦋0⦌, IsCompletelyCompact.{0}
        ((PresheafAmbient.yoneda.{0, 0} I ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a)))) ∧
      MapGeneratesUnderSmallColimits.{0} (PresheafAmbient.yoneda.{0, 0} I ≫ F)) := by
  have hEq : SimplicialMap.IsCategoricalEquivalence F :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F
      (categoricalEquivalences.of_isIso F)
  have hCond := (isCategoricalEquivalence_presheafFunctor_iff I F F_preserves).1 hEq
  exact ⟨outputs_ne, no_hom_one_to_zero, hEq, hCond⟩

/-- Negative witness for HTT Corollary 5.1.6.11: collapsing `P(Δ[1])` to the
terminal quasicategory `Δ[0]` preserves all small colimits, yet fails full
faithfulness on `Δ[1]` and is therefore not an equivalence. -/
example :
    let G : printedPresheaves I ⟶ (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.from _
    PresheafUniversalProperty.PreservesSmallColimits G ∧
      ¬ SimplicialMap.IsCategoricalEquivalence G := by
  let : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  let G : printedPresheaves I ⟶ (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.from _
  have hG : PresheafUniversalProperty.PreservesSmallColimits G := by
    intro K _ q _
    let d := simplicialRightConeDiagram.app K ≫ (q ≫ G)
    let U := simplicialUndercategory d
    have hU (T : SSet.{1}) (a b : T ⟶ U) : a = b :=
      (simplicialUndercategoryHomEquiv d T).injective
        (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
    intro n f _
    let gOp : (Δ[n + 1] : SSet.{1}).op ⟶ U :=
      (simplicialUndercategoryHomEquiv d _).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let g : (Δ[n + 1] : SSet.{1}) ⟶ U.op :=
      (opFunctorCompOpFunctorIso.app (Δ[n + 1] : SSet.{1})).inv ≫ SSet.opFunctor.map gOp
    refine ⟨g, ?_⟩
    apply SSet.opEquivalence.functor.map_injective
    apply (cancel_mono (opFunctorCompOpFunctorIso.app U).hom).1
    exact hU (∂Δ[n + 1].toSSet).op _ _
  refine ⟨hG, fun hEq ↦ ?_⟩
  have hFF := ((isCategoricalEquivalence_printedPresheafFunctor_iff I G hG).1 hEq).1
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : (SSet.uliftFunctor.{1, 0}.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨hord⟩ := hFF.ordinary
  have heq : (mapHomotopyCategory (printedYonedaEmbedding I ≫ G)).obj
      (HomotopyCategory.mk (ULift.up one)) =
    (mapHomotopyCategory (printedYonedaEmbedding I ≫ G)).obj
      (HomotopyCategory.mk (ULift.up zero)) := by
    exact congrArg HomotopyCategory.mk
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hord.preimage (eqToHom heq))
  have hsrc : g.edge.down 0 = 1 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt : g.edge.down 1 = 0 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj I) _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 2) ≤ g.edge.down 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

end
end PresheafEquivalenceCriterionExamples
