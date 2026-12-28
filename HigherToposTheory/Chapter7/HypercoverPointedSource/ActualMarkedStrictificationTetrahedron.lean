module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedStrictificationTetrahedron

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedMarkedEdges
import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictMarkedTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationFiller
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationBoundary
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedTriangleUniverse
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedWhiskeringUniverse
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedTriangleInterval
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.CoherentHypercoverIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedFiberLifting
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-! The native tetrahedron of the specified marked arrow and its strict
refinement. The same interval lift supplies its fourth face and the
whiskering equation that fills it. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex StrictLocalLifting

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} {a : Index (ObjectClass.split J X)}

/-- The exact 2-simplex of the given marked arrow is a face of a native
tetrahedron. Its other faces are the two strict triangles and the
triangle of the prescribed relative lift. -/
theorem exists_originalMarkedStrictificationTetrahedron {j k : MarkedSource a}
    (f : Edge (strictMarkVertex a j) (strictMarkVertex a k)) :
    ∃ (w : Index (ObjectClass.split J X)) (r : w ⟶ k.obj.left) (q : w ⟶ j.obj.left)
      (F : (Δ[3] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj (HI (J := J) (X := X))),
      StrictLocalAcyclic J r.hom.left ∧ q ≫ j.obj.hom = r ≫ k.obj.hom ∧
      stdSimplex.δ (0 : Fin 4) ≫ F =
        SSet.yonedaEquiv.symm (liftedTriangle (KanIndex (ObjectClass.split J X)) (nativeMarkedSimplex a 1 f.edge)) ∧
      stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle (liftOrdinalMap q) (liftOrdinalMap j.obj.hom) ∧
      stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle (liftOrdinalMap r) (liftOrdinalMap k.obj.hom) := by
  obtain ⟨g, hx, hy, hg, w, r, q, ell, hr, hqm, h₀, h₁, hw⟩ := exists_originalMarkedTriangle_lift f
  obtain ⟨E, E₂, E₀, E₁, kE, he⟩ := exists_liftedStrictMarkedTriangle r g q ell h₀ h₁
  obtain ⟨hj, hk, _⟩ := nativeMarkedTriangle_faces a f
  let T := nativeMarkedSimplex a 1 f.edge
  let T' := SSet.yonedaEquiv.symm (liftedTriangle (KanIndex (ObjectClass.split J X)) T)
  let γ := nativeTriangleInterval T ≫
    eqToHom (congrArg₂ (fun b c : KanIndex (ObjectClass.split J X) => b ⟶[SSet.{u}] c) hx hy)
  have hStrict : liftOrdinalMap q ≫ liftOrdinalMap j.obj.hom =
      liftOrdinalMap r ≫ liftOrdinalMap k.obj.hom :=
    (liftOrdinalMap_comp q j.obj.hom).symm.trans
      ((congrArg (fun x : w ⟶ a => liftOrdinalMap x) hqm).trans (liftOrdinalMap_comp r k.obj.hom))
  let : (fiber w a).KanComplex := inferInstance
  have hkan : (U.obj (fiber w a)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  have hWhisker := lift_completed_whiskers (D := KanIndex (ObjectClass.split J X)) (a := complete w)
    (b := complete k.obj.left) (c := complete j.obj.left) (d := complete a) r j.obj.hom γ ell hw
  have hPath := liftedMarkedTriangle_path T hx hy
  let DD := HI (J := J) (X := X)
  have ht₂ : stdSimplex.δ (2 : Fin 3) ≫ T' =
      strictEdge (D := DD) (liftOrdinalMap g) := liftedMarkedTriangle_face T g 2 hg
  have ht₁ : stdSimplex.δ (1 : Fin 3) ≫ T' =
      strictEdge (D := DD) (liftOrdinalMap k.obj.hom) := liftedMarkedTriangle_face T k.obj.hom 1 hk
  have ht₀ : stdSimplex.δ (0 : Fin 3) ≫ T' =
      strictEdge (D := DD) (liftOrdinalMap j.obj.hom) := liftedMarkedTriangle_face T j.obj.hom 0 hj
  obtain ⟨F, H₀, H₁, H₂, _⟩ := exists_markedStrictificationTetrahedron
    (D := DD) (w := complete w) (d := complete k.obj.left) (j := complete j.obj.left) (a := complete a)
    (liftOrdinalMap r) (liftOrdinalMap g) (liftOrdinalMap j.obj.hom)
    (liftOrdinalMap k.obj.hom) (liftOrdinalMap q) hkan hStrict T' E
    ht₂ ht₁ ht₀ E₂ E₁ E₀
    (liftInterval γ) (liftInterval ell) _ kE hPath he hWhisker
  exact ⟨w, r, q, F, hr, hqm, H₀, H₁, H₂⟩


end
end HigherToposTheory.HoyoisEquivalenceRecognition
