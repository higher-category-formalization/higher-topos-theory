module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEndpointHom
import all HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter1.FundamentalGroupoidComparison

/-! Evaluate each of the three actual prism tetrahedra in one Kan
complex, retaining the literal sides and their corner coordinates. -/

open CategoryTheory Opposite SSet MonoidalCategory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private structure KanPathSquare (Y : SSet.{u}) where
  a : Y _⦋0⦌
  b : Y _⦋0⦌
  c : Y _⦋0⦌
  d : Y _⦋0⦌
  f : Edge a b
  g : Edge b d
  h : Edge a c
  k : Edge c d
  comm : homMk f ≫ homMk g = homMk h ≫ homMk k

variable {D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor.obj D

private def evaluatedPathSquare
    (B : (∂Δ[3] : SSet.{u}) ⟶ N) [(endpointHom B).KanComplex]
    (hB : CoherentNerveTetrahedronCommutes B) {Y : SSet.{u}} (E : endpointHom B ⟶ Y) :
    KanPathSquare Y := by
  let a := (endpointHom B).δ 1 (sideSimplex B 1 0)
  let b := (endpointHom B).δ 0 (sideSimplex B 1 0)
  let c := (endpointHom B).δ 1 (sideSimplex B 1 1)
  let d := (endpointHom B).δ 0 (sideSimplex B 1 1)
  let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
  let g : Edge b d := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
  let h : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
  let k : Edge c d := Edge.mk (sideSimplex B 1 1) rfl rfl
  refine ⟨_, _, _, _, f.map E, g.map E, h.map E, k.map E, ?_⟩
  let F := fromFundamentalGroupoid (endpointHom B) ⋙ mapHomotopyCategory E
  have hh := congrArg F.map (show _ = _ from hB)
  simp only [F, Functor.comp_map, Functor.map_comp, fromFundamentalGroupoid_map_homMk] at hh
  change (mapHomotopyCategory E).map (homMk f ≫ homMk g) =
      (mapHomotopyCategory E).map (homMk h ≫ homMk k) at hh
  simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk] using hh

private def evaluatedPrismSquare
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) (k : Fin 3)
    (hKan : ∀ (x y : D), (x ⟶[SSet.{u}] y).KanComplex)
    {Y : SSet.{u}} (E : endpointHom (prismTetraBoundary H 2) ⟶ Y) : KanPathSquare Y := by
  let := hKan (coherentNerveTetrahedronVertex (prismTetraBoundary H k) 0)
    (coherentNerveTetrahedronVertex (prismTetraBoundary H k) 3)
  exact evaluatedPathSquare (prismTetraBoundary H k)
    (coherentNerveTrianglePrism_tetrahedron_commutes H k hKan)
    (eqToHom (prismTetraEndpointHom_eq H k) ≫ E)

/-- The evaluated squares use the exact four prism side maps. In
particular their shared edges are equal as full simplices. -/
private theorem evaluatedPrismSquare_sides
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) (k : Fin 3)
    (hKan : ∀ (x y : D), (x ⟶[SSet.{u}] y).KanComplex)
    {Y : SSet.{u}} (E : endpointHom (prismTetraBoundary H 2) ⟶ Y) :
    let P := evaluatedPrismSquare H k hKan E
    P.f.edge = SSet.yonedaEquiv (prismEndpointSide H k 1 0 ≫ E) ∧
    P.g.edge = SSet.yonedaEquiv (prismEndpointSide H k 0 1 ≫ E) ∧
    P.h.edge = SSet.yonedaEquiv (prismEndpointSide H k 0 0 ≫ E) ∧
    P.k.edge = SSet.yonedaEquiv (prismEndpointSide H k 1 1 ≫ E) := by
  dsimp only
  have side (i j : Fin 2) :
      (eqToHom (prismTetraEndpointHom_eq H k) ≫ E).app (op ⦋1⦌)
          (sideSimplex (prismTetraBoundary H k) i j) =
        SSet.yonedaEquiv (prismEndpointSide H k i j ≫ E) := by
    rw [Category.assoc, SSet.yonedaEquiv_comp]
  exact ⟨side 1 0, side 0 1, side 0 0, side 1 1⟩

private theorem evaluatedPrismSquare_shared
    (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N)
    (hKan : ∀ (x y : D), (x ⟶[SSet.{u}] y).KanComplex)
    {Y : SSet.{u}} (E : endpointHom (prismTetraBoundary H 2) ⟶ Y) :
    (evaluatedPrismSquare H 2 hKan E).f.edge = (evaluatedPrismSquare H 1 hKan E).f.edge ∧
    (evaluatedPrismSquare H 1 hKan E).h.edge = (evaluatedPrismSquare H 0 hKan E).h.edge := by
  obtain ⟨h₂, h₁⟩ := prismEndpointSide_shared H
  have side := evaluatedPrismSquare_sides H
  refine ⟨(side 2 hKan E).1.trans (?_ : _ = _), (side 1 hKan E).2.2.1.trans (?_ : _ = _)⟩
  · rw [h₂, (side 1 hKan E).1]
  · rw [h₁, (side 0 hKan E).2.2.1]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
