module

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.FilteredHFinal
import HigherToposTheory.Chapter5.FilteredRepresentableColimitRetracts

/-!
Concrete examples exercising HTT Lemma 5.4.3.3 (`exists_smallColimitSubdiagram_of_filteredYoneda`)
and HTT Proposition 5.4.3.4 (`exists_retract_printedYoneda_of_filteredColimit`) on a constant
filtered Yoneda diagram `Δ[1] → Δ[0] → P(Δ[0])`.
-/

open CategoryTheory Limits Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.FilteredRepresentableColimitRetracts

noncomputable section

private abbrev κ : Cardinal.{0} := Cardinal.aleph 1
private abbrev τ : Cardinal.{0} := Cardinal.aleph (1 + 1)

local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_add_one 1⟩

private def ptVertex : (Δ[0] : SSet.{0}) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.{0}).symm (0 : Fin 1)

private def ptVertexLift : ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})) _⦋0⦌ :=
  ULift.up ptVertex

private theorem rightMappingSpace_point_iso (x y : (Δ[0] : SSet.{0}) _⦋0⦌) :
    Nonempty ((Δ[0] : SSet.{0}) ≅ HigherToposTheory.rightMappingSpace x y) := by
  have hT : IsTerminal (HigherToposTheory.rightMappingSpace x y) := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift
        ((simplicialOvercategoryHomEquiv (SSet.const y) Z).symm
          ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        (stdSimplex.isTerminalObj₀.from Z) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (fun Z f ↦ ?_)
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv (SSet.const y) Z).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨stdSimplex.isTerminalObj₀.uniqueUpToIso hT⟩

private theorem stdSimplex_zero_hMap (x y : (Δ[0] : SSet.{0}) _⦋0⦌) :
    ∃ M : SSet.{0}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)) := by
  obtain ⟨e⟩ := rightMappingSpace_point_iso x y
  refine ⟨(Δ[0] : SSet.{0}), ?_, hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le,
    ⟨toKanHomotopyCategory.mapIso e⟩⟩
  have hT : IsTerminal (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) hT).2 inferInstance

private def uliftStdIso_one :
    (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ≅ (Δ[1] : SSet.{1}) :=
  NatIso.ofComponents
    (fun _ ↦ ((Equiv.ulift.trans Equiv.ulift).trans Equiv.ulift.symm).toIso)
    (fun _ ↦ rfl)

private theorem isWeaklyContractible_ulift_stdSimplex_one :
    IsWeaklyContractible ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) :=
  (isWeaklyContractible_iff_of_iso uliftStdIso_one).2 (isWeaklyContractible_stdSimplex ⦋1⦌)

private theorem ulift_from_eq_const :
    (SSet.uliftFunctor.{1, 0}).map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) =
      SSet.const ptVertexLift := by
  have h : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) = SSet.const ptVertex :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  ext n s
  rfl

/-- HTT Lemma 5.4.3.3 on the constant filtered diagram `p : Δ[1] → Δ[0]` produces a `τ`-small
subdiagram whose restricted cone in `P(Δ[0])` remains a colimit diagram. -/
example :
    let pBar : simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) ⟶
        printedPresheaves (Δ[0] : SSet.{0}) :=
      SSet.const (printedYonedaVertex ptVertex)
    ∃ (K' : SSet.{0}) (i : K' ⟶ (Δ[1] : SSet.{0})),
      IsKappaSmall K' τ ∧
        IsColimitDiagram (simplicialRightConeFunctor.map ((SSet.uliftFunctor.{1, 0}).map i) ≫ pBar) := by
  intro pBar
  let p : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
  have hκτ : κ < τ := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hτ : Cardinal.aleph0 < τ := Cardinal.aleph0_lt_aleph_one.trans hκτ
  have hC : IsKappaSmall (Δ[0] : SSet.{0}) τ := hasCardinalLT_of_finite _ _ hτ.le
  have hK : IsKappaFiltered (Δ[1] : SSet.{0}) τ :=
    isKappaFiltered_of_isHFinal (Fact.out : τ.IsRegular) _ isHFinal_stdSimplex_one
  have hp : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) ≫
        pBar = (SSet.uliftFunctor.{1, 0}).map p ≫ printedYonedaEmbedding (Δ[0] : SSet.{0}) := by
    rw [ulift_from_eq_const, SSet.const_comp, SSet.comp_const]
    rfl
  have hpColim : IsColimitDiagram pBar :=
    isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_ulift_stdSimplex_one _
  exact exists_smallColimitSubdiagram_of_filteredYoneda Cardinal.aleph0_lt_aleph_one hκτ
    hC stdSimplex_zero_hMap hK p pBar hp hpColim

/-- HTT Proposition 5.4.3.4 on the constant filtered diagram `p : Δ[1] → Δ[0]` recovers a
retraction onto the representable presheaf `j(c)` in the homotopy category of `P(Δ[0])`. -/
example :
    let pBar : simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) ⟶
        printedPresheaves (Δ[0] : SSet.{0}) :=
      SSet.const (printedYonedaVertex ptVertex)
    ∃ c : (Δ[0] : SSet.{0}) _⦋0⦌, Nonempty (Retract
      (HomotopyCategory.mk (SSet.yonedaEquiv
        (simplicialRightConePoint.app ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) ≫ pBar)))
      (HomotopyCategory.mk (printedYonedaVertex c))) := by
  intro pBar
  let p : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
  have hκτ : κ < τ := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hτ : Cardinal.aleph0 < τ := Cardinal.aleph0_lt_aleph_one.trans hκτ
  have hC : IsKappaSmall (Δ[0] : SSet.{0}) τ := hasCardinalLT_of_finite _ _ hτ.le
  have hK : IsKappaFiltered (Δ[1] : SSet.{0}) τ :=
    isKappaFiltered_of_isHFinal (Fact.out : τ.IsRegular) _ isHFinal_stdSimplex_one
  have hp : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) ≫
        pBar = (SSet.uliftFunctor.{1, 0}).map p ≫ printedYonedaEmbedding (Δ[0] : SSet.{0}) := by
    rw [ulift_from_eq_const, SSet.const_comp, SSet.comp_const]
    rfl
  have hpColim : IsColimitDiagram pBar :=
    isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_ulift_stdSimplex_one _
  exact exists_retract_printedYoneda_of_filteredColimit Cardinal.aleph0_lt_aleph_one hκτ
    hC stdSimplex_zero_hMap hK p pBar hp hpColim

end

end HigherToposTheory.Examples.FilteredRepresentableColimitRetracts
