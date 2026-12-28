module

import HigherToposTheory.Chapter7.BoundedConnectedAffineHypercoverRestriction
import all Examples.BoundedConnectedAffineHypercoverInitiality
import all Examples.ConnectedAffineEtaleBasis

/-! The proper-open refinement over `Spec ℤ` occurs as a target inside the bounded nerve. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.Examples.BoundedConnectedAffineHypercoverRestriction

open ConnectedAffineEtaleBasis BoundedConnectedAffineHypercoverInitiality
open SmallEtaleLimitSite HypercoverIndex HypercoverInitiality CoherentHypercoverIndex

noncomputable section

local instance : IsLocallyNoetherian base :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

private abbrev B := fullSubcategory (IndexNerve (etaleSplitClass base)) (IsCoded (etaleSplitClass base))

/-- An edge in the bounded nerve targets the decoded proper-open witness and
has a jointly qualified source. -/
private theorem properOpenIncoming :
    ∃ (e : (Δ[1] : SSet.{1}) ⟶ (B : SSet.{1}))
      (j : BoundedSplitHypercover.Index (topology base) (⊤_ (Site base)))
      (r : decode (etaleSplitClass base) j ⟶ original)
      (b : Site base) (x : (decode (etaleSplitClass base) j).obj.left.obj (op b) _⦋0⦌),
      SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ e) ≫ B.ι) =
        simplicialNerveVertex (complete (decode (etaleSplitClass base) j)) ∧
      boundedConnectedAffineStage base (HomotopyCategory.mk
        (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e) ≫ B.ι))) ∧
      let g : b ⟶ ⊤_ (Site base) :=
        (original.obj.hom.app (op b)).app (op ⦋0⦌) ((r.hom.left.app (op b)).app (op ⦋0⦌) x)
      genericPrime ∈ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left) ∧
        primeTwo ∉ Set.range (((inclusion base).map g ≫ (terminalIso base).hom).left) := by
  obtain ⟨j, r, b, x, _, hgeo⟩ := properOpenRefinement
  let v := simplicialNerveVertex (complete (decode (etaleSplitClass base) j))
  have hv : v ∈ B.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ _).2 ⟨j, rfl⟩
  obtain ⟨e, ht, hs⟩ := incoming_boundedConnectedAffineToBounded_edge base
    (SSet.yonedaEquiv.symm ⟨v, hv⟩)
  refine ⟨e, j, r, b, x, ?_, hs, hgeo⟩
  rw [ht, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end

end HigherToposTheory.Examples.BoundedConnectedAffineHypercoverRestriction
