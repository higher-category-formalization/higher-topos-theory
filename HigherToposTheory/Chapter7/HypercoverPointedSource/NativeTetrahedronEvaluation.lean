module

import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter3.CartesianExponentials

/-! Evaluate the coherent nerve's tetrahedron square at a specified
point in the actual Kan enrichment and descend to native path classes. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev liftedKan := simplicialEnrichmentULift.{u + 1, u + 2} KanCat.{u + 1}

private abbrev nativeNerveChart :=
  (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

private abbrev V (B : (∂Δ[3] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj liftedKan.{u})
    (i : Fin 4) : KanCat.{u + 1} :=
  coherentNerveTetrahedronVertex B i

/-- The four long-Hom paths of one tetrahedral boundary, evaluated on a
fixed source point in the underlying Kan complex, form a commuting square
of native Kan homotopy classes. -/
private theorem evaluatedTetrahedron_commutes
    (B : (∂Δ[3] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj liftedKan.{u})
    (h : CoherentNerveTetrahedronCommutes B) (p : (V B 0).obj _⦋0⦌) :
    let E : endpointHom B ⟶ L.obj (V B 3).obj := L.map (evalAtVertex p (V B 3).obj)
    let M := endpointHom B
    let a := M.δ 1 (sideSimplex B 1 0)
    let b := M.δ 0 (sideSimplex B 1 0)
    let c := M.δ 1 (sideSimplex B 1 1)
    let d := M.δ 0 (sideSimplex B 1 1)
    let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
    let g : Edge b d := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
    let j : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
    let k : Edge c d := Edge.mk (sideSimplex B 1 1) rfl rfl
    homMk (edgeULiftDown (f.map E)) ≫ homMk (edgeULiftDown (g.map E)) =
      homMk (edgeULiftDown (j.map E)) ≫ homMk (edgeULiftDown (k.map E)) := by
  dsimp only
  let E : endpointHom B ⟶ L.obj (V B 3).obj := L.map (evalAtVertex p (V B 3).obj)
  let : (endpointHom B).KanComplex :=
    (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom (V B 0) (V B 3))
  let F := fromFundamentalGroupoid (endpointHom B) ⋙ mapHomotopyCategory E ⋙
    homotopyCategoryULiftDown (V B 3).obj
  have hh := congrArg F.map (show _ = _ from h)
  simpa only [F, Functor.comp_map, Functor.map_comp, fromFundamentalGroupoid_map_homMk,
    mapHomotopyCategory_map_homMk, homotopyCategoryULiftDown_map] using hh

end

end HigherToposTheory.HoyoisEquivalenceRecognition
