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
private theorem nativePrismSideAt_pre_readback
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k : Fin 3)
    {x y z w : spaces.{u} _⦋0⦌} (e : Edge x y) {f : Edge y z} {g : Edge z w} {h : Edge y w}
    (t : Edge.CompStruct f g h)
    (he : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ prismSimplex k ≫ H =
      SSet.yonedaEquiv.symm e.edge)
    (ht : stdSimplex.δ (0 : Fin 4) ≫ prismSimplex k ≫ H = SSet.yonedaEquiv.symm t.simplex)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌)
    (hx : nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 0 = spaces.vertexEquiv x)
    (hz : nativeTetVertex (prismTetraBoundary (nativePrism H) 2) 3 = spaces.vertexEquiv w) :
    (SSet.yonedaEquiv (@prismEndpointSide prismEvaluationEnrichment (nativePrism H) k 0 1 ≫
      nativePrismEvaluationAt (nativePrism H) hx hz p)).down =
        (SliceClassification.homEdge (specifiedTriangleHomotopy t)
          ((spacesHom e).hom.app (op ⦋0⦌) p)).edge := by
  let B := prismTetraBoundary (nativePrism H) k
  obtain ⟨hx', hz', h⟩ := nativePrewhiskeredTriangle_readback B e t
    (nativePrismBoundary_whiskerEdge H k 3 2 e he) (nativePrismBoundary_triangle H k 0 t ht) p
  exact (nativePrismSideAt_edge (nativePrism H) k 0 1 hx hz p hx' hz').trans h


end

end HigherToposTheory.HoyoisEquivalenceRecognition
