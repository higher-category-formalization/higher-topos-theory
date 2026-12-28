module

public import HigherToposTheory.Chapter7.BoundedKanEvaluation
public import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.FilteredUniverse
import all HigherToposTheory.Chapter5.AccessibleLocalizations

/-! Locate a strict stage under the specified vertex of the original bounded mapping index. -/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}

noncomputable section

private abbrev StageUnder (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op)
    (v : (BoundedMappingIndex J X) _⦋0⦌) :=
  pullback (boundedOrdinaryReindex i)
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) v))

/-- A vertex of the genuine cofinal comma simplicial set gives a stage and
an original oriented refinement from the selected vertex. -/
theorem exists_boundedStage_under (hi : IsCofinal i) (v : (BoundedMappingIndex J X) _⦋0⦌) :
    ∃ j : P, Nonempty (Edge v ((boundedOrdinaryReindex i).app (op ⦋0⦌)
      (ULift.up (nerveVertex j)))) := by
  let : (BoundedMappingIndex J X).Quasicategory :=
    (quasicategory_ulift_iff _).2
      (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J X)).1
  obtain ⟨s⟩ : Nonempty ((StageUnder i v) _⦋0⦌) :=
    ((isCofinal_iff_isWeaklyContractible_pullback _).1
      (isCofinal_boundedOrdinaryReindex hi) v).nonempty
  let a := (pullback.fst (boundedOrdinaryReindex i)
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) v))).app (op ⦋0⦌) s
  let b := (pullback.snd (boundedOrdinaryReindex i)
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) v))).app (op ⦋0⦌) s
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := boundedOrdinaryReindex i)
      (g := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) v))) (op ⦋0⦌)) s
  change (boundedOrdinaryReindex i).app (op ⦋0⦌) a =
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) v)).app (op ⦋0⦌) b at h
  refine ⟨a.down.obj 0, ⟨(edgeOfUnderVertex v b).ofEq rfl ?_⟩⟩
  rw [← h]
  apply congrArg ((boundedOrdinaryReindex i).app (op ⦋0⦌))
  exact ULift.ext (ComposableArrows.ext₀ rfl)

end

end HigherToposTheory.HypercoverInitiality
