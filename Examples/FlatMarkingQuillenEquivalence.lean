module

import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.MinimalInnerFibrations

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
open HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace FlatMarkingQuillenEquivalenceExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso

private instance : J.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))

private def projection : J ⊗ I ⟶ J := fst _ _

private theorem projection_cartesian : IsCartesianFibration projection :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct J I) stdSimplex.isTerminalObj₀).flip
    (isCartesianFibration_toPoint I)

private def inclusion : (Δ[0] : SSet.{0}) ⊗ I ⟶ J ⊗ I :=
  coherentIso.sourceInclusion ▷ I

private def input : Over J := Over.mk (inclusion ≫ projection)

private def comparison : input ⟶ Over.mk projection := Over.homMk inclusion rfl

private def target : MarkedSSetOver J := MarkedSSetOver.mk
  (natural projection projection_cartesian) projection

private def mate : (flatOver J).obj input ⟶ target :=
  ((flatOverAdjunction J).homEquiv input target).symm comparison

-- The actual mate of the inclusion of the interval fiber retains the original
-- underlying map and is a Cartesian equivalence.
example : mate.left.hom = inclusion ∧ IsCartesianEquivalence mate :=
  ⟨rfl, (flatOver_mate_iff_of_natural projection_cartesian comparison).2
    (coherentIso.categoricalEquivalence_sourceInclusion.whiskerRight I)⟩

private def fiberEdge : I ⟶ J ⊗ I := lift (SSet.const coherentIso.x₀) (𝟙 I)

-- This edge lies above a vertex of the Kan base, but it is not invertible
-- in the fiber and therefore is not marked in the original target.
example : fiberEdge ≫ projection = SSet.const coherentIso.x₀ ∧
    fiberEdge ∉ target.left.marked := by
  refine ⟨lift_fst _ _, ?_⟩
  intro he
  let : InnerFibration projection := projection_cartesian.innerFibration
  obtain ⟨s⟩ := (isCartesianEdge_iff_invStruct_of_kanBase projection fiberEdge).1
    ((mem_natural_marked_iff projection_cartesian fiberEdge).1 he)
  let e := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
  have hinv : Nonempty e.InvStruct := ⟨(s.map (snd J I)).ofEq (by
    change ((Edge.mk' (SSet.yonedaEquiv fiberEdge)).map (snd J I)).edge = SSet.yonedaEquiv (𝟙 I)
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, fiberEdge, lift_snd])⟩
  let : IsIso (HomotopyCategory.homMk e) := (isIso_homMk_iff_nonempty_invStruct e).2 hinv
  exact absurd (le_of_hom_homotopyCategory_stdSimplex (inv (HomotopyCategory.homMk e))) (by decide)

-- The Quillen adjunction itself applies over the non-quasicategory inner horn.
example :
    let S := (Λ[2, 1] : SSet.{0})
    letI := joyalSliceModel S
    ¬ S.Quasicategory ∧ ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      IsQuillenAdjunction (flatOverAdjunction S) := by
  obtain ⟨M, _, _, _, h, _⟩ := exists_flatMarkingQuillenComparison (Λ[2, 1] : SSet.{0})
  exact ⟨not_quasicategory_horn_two_one, M, h⟩

end

end FlatMarkingQuillenEquivalenceExamples
