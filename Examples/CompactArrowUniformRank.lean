module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowUniformRank

/-! The common rank bounds both the moving four-point display over the point and the identity
over the empty space. Their target spaces are distinct. -/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

/-- One relative compactness rank bounds the two displayed arrows over different targets. -/
theorem moving_targets_common_relativeCompactRank (μ : Cardinal.{0}) :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ μ ≤ τ ∧ U ≠ V ∧
      SSet.yonedaEquiv.symm arrow.edge ∈ relativelyKappaCompactArrows Y τ ∧
      (SSet.const (X := (Δ[1] : SSet.{1})) V) ∈ relativelyKappaCompactArrows Y τ := by
  obtain ⟨τ, hτ, hμ, hBound⟩ :=
    exists_common_relativeCompactRank_etaleLocallyConstantCompactArrows isInfinityTopos_spaces μ
  refine ⟨τ, hτ, hμ, ?_, hBound arrow_mem,
    hBound (const_mem_etaleLocallyConstantCompactArrows isInfinityTopos_spaces V)⟩
  intro h
  have hKan : discreteKan (Fin 1) = discreteKan PEmpty := by
    simpa only [spaces.ofKan, Equiv.apply_symm_apply] using congrArg spaces.vertexEquiv h
  have hObj := congrArg (fun (K : KanCat.{0}) ↦ K.obj _⦋0⦌) hKan
  exact PEmpty.elim (cast hObj (0 : Fin 1))

end HigherToposTheory.Examples.CompactArrowPointComma
