module

public import HigherToposTheory.Chapter7.ConnectedAffineHypercoverRefinement
public import HigherToposTheory.Chapter7.BoundedHypercoverInitiality

import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality

/-!
# Coinitiality of connected affine hypercovers in the Book's coherent index

The incoming edges are the original refinements over the fixed augmentation. Apply the
Book's finite-cone criterion to the full subcomplex on connected affine split stages.
The ambient index is the coherent index of the original split hypercovers of this site.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open HypercoverIndex HypercoverInitiality CoherentHypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity

universe u

variable (X : Scheme.{u})

/-- The original split class over the terminal representative of the identity étale scheme. -/
abbrev etaleSplitClass := ObjectClass.split (topology X) (⊤_ (Site X))

/-- Vertices of the original coherent index supplied by connected affine chart hypercovers. -/
@[expose]
def connectedAffineStage : ObjectProperty (IndexNerve (etaleSplitClass X)).HomotopyCategory :=
  fun v ↦ ∃ a : Index (etaleSplitClass X),
    IsConnectedAffineHypercover X a ∧
      simplicialNerveVertex (complete a) = HomotopyCategory.objEquiv v

/-- The full subcomplex on connected affine stages in the original coherent index. -/
abbrev connectedAffineIndex := fullSubcategory (IndexNerve (etaleSplitClass X)) (connectedAffineStage X)

/-- An original strict refinement gives an incoming edge with connected affine source. -/
theorem incoming_connectedAffine_edge [IsLocallyNoetherian X]
    (v : (Δ[0] : SSet.{u + 1}) ⟶ IndexNerve (etaleSplitClass X)) :
    ∃ e : (Δ[1] : SSet.{u + 1}) ⟶ IndexNerve (etaleSplitClass X),
      stdSimplex.δ (0 : Fin 2) ≫ e = v ∧
        connectedAffineStage X
          (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) := by
  let a := simplicialNerveVertexEquiv (KanIndex (etaleSplitClass X)) (SSet.yonedaEquiv v)
  obtain ⟨b, r, hb, _⟩ := exists_connectedAffine_refinement X (show Index (etaleSplitClass X) from a)
  let edge := simplicialNerveEdge (C := KanIndex (etaleSplitClass X)) (show complete b ⟶ a from r)
  let e := SSet.yonedaEquiv.symm edge.edge
  refine ⟨e, SSet.yonedaEquiv.injective ?_, ⟨b, hb, ?_⟩⟩
  · rw [stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv e = edge.edge from Equiv.apply_symm_apply _ _]
    exact edge.tgt_eq.trans ((simplicialNerveVertexEquiv (KanIndex (etaleSplitClass X))).symm_apply_apply _)
  · change simplicialNerveVertex (complete b) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
    rw [stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv e = edge.edge from Equiv.apply_symm_apply _ _]
    exact edge.src_eq.symm

/-- Connected affine split hypercovers are coinitial in the original coherent hypercover index. -/
theorem connectedAffineIndex_initial [IsLocallyNoetherian X] :
    IsLeftCofinal (connectedAffineIndex X).ι :=
  isLeftCofinal_of_selectedCones (connectedAffineStage X)
    (hasSelectedCones_of_refinement (connectedAffineStage X)
      (ambientFiniteCones (etaleSplitClass X)) (incoming_connectedAffine_edge X))

end HigherToposTheory.SmallEtaleLimitSite
