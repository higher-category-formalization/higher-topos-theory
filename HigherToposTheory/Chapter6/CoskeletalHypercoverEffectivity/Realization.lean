module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NerveIndex
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Realization steps for the augmented Čech diagram

The augmentation row computes the same colimit as the augmented diagram.
A section of colimit-diagram restriction carries any homotopy retract of
diagrams to a retract of their actual realizations.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The augmentation row inclusion in the Čech diagram. -/
abbrev emptyRowInclusion :
    nerve (AsSmall.{u} SimplexCategory)ᵒᵖ ⟶ CechNerveIndex.{u} :=
  nerveMap (liftedOp.{u} emptyRow)

/-- The inclusion of the empty row is cofinal, using the actual right adjoint
to the second projection of ordinary indices. -/
theorem isCofinal_emptyRowInclusion : IsCofinal (emptyRowInclusion.{u}) := by
  let e := AsSmall.equiv (C := SimplexCategory)
  let e' := AsSmall.equiv (C := CechIndex)
  let adj := ((e.symm.toAdjunction.comp emptyRowAdjunction).comp e'.toAdjunction).op
  refine (isCofinal_nerveMap_iff _).2 fun b ↦ ?_
  exact isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ adj b)

/-- The augmentation row computes the colimit of the same supplied cone on
the full augmented bisimplicial object. -/
theorem isColimitDiagram_iff_emptyRow {X : SSet.{u}} [X.Quasicategory]
    (c : simplicialJoin CechNerveIndex.{u} (Δ[0] : SSet.{u}) ⟶ X) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map (emptyRowInclusion.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) :=
  isColimitDiagram_restrict_iff isCofinal_emptyRowInclusion c

/-- A section choosing colimit cones transports a diagram retract to a
retract of their chosen apexes. If the larger apex is final, this produces
an actual colimit cone on the smaller diagram with final apex. -/
theorem exists_finalColimit_of_diagramRetract {K X : SSet.{u}} [X.Quasicategory]
    (s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _)
    {U D : (functorSimplicialSet K X) _⦋0⦌}
    (r : Retract (HomotopyCategory.mk U) (HomotopyCategory.mk D))
    (hD : SimplicialMap.IsHFinal ((colimitFunctorFromSection s).app (op ⦋0⦌) D)) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X,
      simplicialJoinInl K Δ[0] ≫ c = functorSimplicialSetVertexEquiv K X U ∧
      IsColimitDiagram c ∧ SimplicialMap.IsHFinal (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)) := by
  let L := mapHomotopyCategory (colimitFunctorFromSection s)
  let h := r.map L
  obtain ⟨t⟩ := SimplicialMap.IsHFinal.isTerminal_homotopyCategory hD
  have e : L.obj (HomotopyCategory.mk U) ≅ L.obj (HomotopyCategory.mk D) :=
    ⟨h.i, h.r, h.retract, t.hom_ext _ _⟩
  have hU := (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2 hD
  obtain ⟨hbase, hcol, hpt⟩ := colimitFunctorFromSection_vertex hs U
  exact ⟨_, hbase, hcol, hpt ▸ hU⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
