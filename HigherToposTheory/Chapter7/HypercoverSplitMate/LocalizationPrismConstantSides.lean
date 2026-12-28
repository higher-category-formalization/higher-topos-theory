module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismTetrahedronFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedSquares

/-! Remove the strict sides from the actual localization prisms. Their
interval maps remain constant under the common endpoint evaluation. -/

open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev localizationNativePrism
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :=
  localizationFacePrism T r i ≫ nativeNerveChart.{u}

private theorem prismEndpointSide_constant_of_nativeFace
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 3) (l : Fin 4)
    (hc : ∃ p : endpointHom (prismTetraBoundary (localizationNativePrism T r i) k) _⦋0⦌,
      coherentNerveTetrahedronSide (prismTetraBoundary (localizationNativePrism T r i) k)
        (tetrahedronSideIndices l).1 (tetrahedronSideIndices l).2 = SSet.const p) :
    ∃ p, prismEndpointSide (localizationNativePrism T r i) k
        (tetrahedronSideIndices l).1 (tetrahedronSideIndices l).2 = SSet.const p := by
  obtain ⟨p, hp⟩ := hc
  change ∃ p, (coherentNerveTetrahedronSide _ _ _) ≫ _ = SSet.const p
  rw [hp, SSet.const_comp]
  exact ⟨_, rfl⟩

private theorem prismEndpointSide_constant_of_lateralStrict
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (j : Fin 3) (k : Fin 2)
    (d : ComposableArrows KanCat.{u + 1} 2)
    (hd : SSet.yonedaEquiv (prismLateralTriangle T r i j k) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d) :
    let l := (prismBoundaryTriangle j k).2
    let n := (prismBoundaryTriangle j k).1
    ∃ p, prismEndpointSide (localizationNativePrism T r i) n
      (tetrahedronSideIndices l).1 (tetrahedronSideIndices l).2 = SSet.const p := by
  dsimp only
  apply prismEndpointSide_constant_of_nativeFace
  rw [localizationNativePrism, nativePrismTetrahedron_boundary]
  apply nativeTetrahedronSide_constant_of_strict _ _ d
  rw [localizationPrismTetrahedron_lateral]
  exact hd

private theorem prismEndpointSide_constant_of_lateralDegenerate
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (j : Fin 3) (k : Fin 2)
    {s : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}} {l : Fin 2}
    (hs : prismLateralTriangle T r i j k = stdSimplex.σ l ≫ s) :
    let n := (prismBoundaryTriangle j k).1
    let q := (prismBoundaryTriangle j k).2
    ∃ p, prismEndpointSide (localizationNativePrism T r i) n
      (tetrahedronSideIndices q).1 (tetrahedronSideIndices q).2 = SSet.const p := by
  dsimp only
  apply prismEndpointSide_constant_of_nativeFace
  rw [localizationNativePrism, nativePrismTetrahedron_boundary]
  apply nativeTetrahedronSide_constant_of_degenerate
  rw [localizationPrismTetrahedron_lateral]
  exact hs

private theorem edge_eq_id_of_constant_interval {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y)
    (he : ∃ p : Y _⦋0⦌, SSet.yonedaEquiv.symm e.edge = SSet.const p) :
    e.edge = (Edge.id x).edge := by
  obtain ⟨p, hp⟩ := he
  have h := congrArg SSet.yonedaEquiv hp
  rw [Equiv.apply_symm_apply, yonedaEquiv_const_path] at h
  have hx : x = p := e.src_eq.symm.trans (h ▸ (Edge.id p).src_eq)
  exact h.trans (congrArg (fun q => (Edge.id q).edge) hx.symm)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
