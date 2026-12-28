module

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

private abbrev HI := simplicialEnrichmentULift.{u,u+1} (KanIndex (ObjectClass.split J X))
private abbrev NI := simplicialNerveEnrichmentULiftIso.{u,u+1} (KanIndex (ObjectClass.split J X))
private abbrev SM := SimplicialNerve (KanIndex (ObjectClass.split J X))
private abbrev U := SSet.uliftFunctor.{u+1,u}

private theorem liftedMarkedTriangle_face (T : (SM (J := J) (X := X)) _⦋2⦌)
    {b c : Index (ObjectClass.split J X)} (r : b ⟶ c) (i : Fin 3)
    (h : (SM (J := J) (X := X)).δ i T =
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete b) (Y := complete c) r).edge) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm (liftedTriangle (KanIndex (ObjectClass.split J X)) T) =
      strictEdge (liftOrdinalMap r) := by
  let I := NI (J := J) (X := X)
  apply (cancel_mono I.hom).1
  calc
    _ = stdSimplex.δ i ≫ SSet.yonedaEquiv.symm T := by
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun f => stdSimplex.δ i ≫ SSet.yonedaEquiv.symm f)
        ((nerveSimplexEquiv (KanIndex (ObjectClass.split J X)) (op ⦋2⦌)).apply_symm_apply T)
    _ = SSet.yonedaEquiv.symm ((SimplicialNerve (KanIndex (ObjectClass.split J X))).δ i T) :=
      stdSimplex.δ_comp_yonedaEquiv_symm T i
    _ = _ := (congrArg SSet.yonedaEquiv.symm h).trans (liftedMarkedEdge_nerve r).symm

private theorem liftedMarkedTriangle_path (T : (SM (J := J) (X := X)) _⦋2⦌)
    {b c : Index (ObjectClass.split J X)} (hx : T.obj (vtx 0) = complete b) (hy : T.obj (vtx 2) = complete c) :
    let T' := SSet.yonedaEquiv.symm (liftedTriangle (KanIndex (ObjectClass.split J X)) T)
    let k : ((SSet.yonedaEquiv T').obj (node 0) ⟶[SSet.{u+1}] (SSet.yonedaEquiv T').obj (node 2)) =
        U.obj (fiber b c) :=
      (congrArg₂ (fun x y : HI (J := J) (X := X) => x ⟶[SSet.{u+1}] y)
        (liftedTriangle_obj (KanIndex (ObjectClass.split J X)) T 0) (liftedTriangle_obj (KanIndex (ObjectClass.split J X)) T 2)).trans
      (congrArg U.obj (congrArg₂ (fun x y : KanIndex (ObjectClass.split J X) => x ⟶[SSet.{u}] y) hx hy))
    coherentNerveTrianglePath T' ≫ eqToHom k =
      liftInterval (nativeTriangleInterval T ≫
        eqToHom (congrArg₂ (fun x y : KanIndex (ObjectClass.split J X) => x ⟶[SSet.{u}] y) hx hy)) := by
  dsimp only
  let cs := eqToHom (congrArg₂ (fun x y : KanIndex (ObjectClass.split J X) => x ⟶[SSet.{u}] y) hx hy)
  calc
    _ = (coherentNerveTrianglePath (SSet.yonedaEquiv.symm (liftedTriangle (KanIndex (ObjectClass.split J X)) T)) ≫
          eqToHom (congrArg₂ (fun x y : HI (J := J) (X := X) => x ⟶[SSet.{u+1}] y)
            (liftedTriangle_obj (KanIndex (ObjectClass.split J X)) T 0) (liftedTriangle_obj (KanIndex (ObjectClass.split J X)) T 2))) ≫
        U.map cs := by
          dsimp only [cs]
          rw [eqToHom_map, Category.assoc, eqToHom_trans]
    _ = _ := by
      have h := congrArg (· ≫ U.map cs) (liftedTriangle_path_eq (KanIndex (ObjectClass.split J X)) T)
      exact h.trans (by
        change ((uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.map (nativeTriangleInterval T)) ≫ U.map cs = _
        rw [Category.assoc, ← U.map_comp])


end
end HigherToposTheory.HoyoisEquivalenceRecognition
