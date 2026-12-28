module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativeWhiskeredTriangleReadback

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
private theorem nativePrismSideAt_post_readback
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k : Fin 3)
    {x y z w : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (t : Edge.CompStruct f g h) (e : Edge z w)
    (ht : stdSimplex.δ (3 : Fin 4) ≫ prismSimplex k ≫ H = SSet.yonedaEquiv.symm t.simplex)
    (he : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex k ≫ H =
      SSet.yonedaEquiv.symm e.edge)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌)
    (hx : nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 0 = spaces.vertexEquiv x)
    (hz : nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 3 = spaces.vertexEquiv w) :
    (SSet.yonedaEquiv (@prismEndpointSide prismEvaluationEnrichment (nativePrism H) k 1 1 ≫
      nativePrismEvaluationAt (nativePrism H) hx hz p)).down =
        ((SliceClassification.homEdge (specifiedTriangleHomotopy t) p).map (spacesHom e).hom).edge := by
  let B := prismTetraBoundary (nativePrism H) k
  obtain ⟨hx', hz', h⟩ := nativePostwhiskeredTriangle_readback B t e
    (nativePrismBoundary_triangle H k 3 t ht) (nativePrismBoundary_whiskerEdge H k 0 0 e he) p
  have hr := nativePrismSideAt_edge (nativePrism H) k 1 1 hx hz p hx' hz'
  rw [kanPoint_mp_eq_transport hx'.symm (op ⦋0⦌) p] at hr
  exact hr.trans h


end

end HigherToposTheory.HoyoisEquivalenceRecognition
