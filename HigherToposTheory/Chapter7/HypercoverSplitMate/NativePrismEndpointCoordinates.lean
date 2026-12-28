module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismWhiskerEdgeCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronFaceEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronWhiskerEvaluation

/-! The actual end faces specify the Kan objects used to evaluate the prism. -/

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The lower triangle and its terminal whisker fix the common source
and target objects of the entire evaluated prism. -/
private theorem exists_nativePrismEndpointCoordinates
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
    {x y z w : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (t : Edge.CompStruct f g h) (e : Edge z w)
    (ht : stdSimplex.δ (3 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ H =
      SSet.yonedaEquiv.symm t.simplex)
    (he : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ H =
      SSet.yonedaEquiv.symm e.edge) (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 0 = spaces.vertexEquiv x ∧
      nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 3 = spaces.vertexEquiv w := by
  let B := prismTetraBoundary (nativePrism H) 2
  obtain ⟨hx, _, _⟩ := tetraTrianglePath_evaluation B 3 t (nativePrismBoundary_triangle H 2 3 t ht) p
  obtain ⟨_, hz, _⟩ := tetraFaceEdge_liftedHomInterval B 0 0 e
    (nativePrismBoundary_whiskerEdge H 2 0 0 e he)
  exact ⟨hx.symm, hz⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
