module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegTrack
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegUpperPath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourcePathComposition

/-! In an original marked refinement tetrahedron the other three
faces are strict, so the upper track has identity class. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories HigherToposTheory.CoherentBoundary
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 175000

private theorem ordinaryTriangle_map_const (d : ComposableArrows KanCat.{u} 2) :
    ∃ z, (ordinaryChainSimplex d).map (node 0) (node 2) = SSet.const z := by
  let H := (d.obj 0 ⟶[SSet.{u}] d.obj 2)
  let t : (𝟙_ SSet.{u}) ⟶ H := eHomEquiv SSet.{u} (d.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)))
  let z := SSet.unitHomEquiv H t
  refine ⟨z, ?_⟩
  rw [ordinaryChainSimplex_map d _ _ (by decide)]
  have ht : t = SSet.const z := ((SSet.unitHomEquiv H).symm_apply_apply t).symm
  change toUnit _ ≫ t = SSet.const z
  rw [ht, SSet.comp_const]

private theorem evaluatedLowerSide_const (T : spaces.{u} _⦋3⦌) {D : KanCat.{u}}
    (p : (T.obj (node 0)).obj _⦋0⦌) (hD : T.obj (node 3) = D)
    (h₀ : ∃ z, (spaces.{u}.δ 0 T).map (node 0) (node 2) = SSet.const z) :
    ∃ z, squareSide 0 1 ≫ (apexSquare T ≫ evalAtVertex p _ ≫ moveValue hD) = SSet.const z := by
  let A := T.obj (node 0)
  let B := T.obj (node 1)
  let T' := T.obj (node 3)
  let f := shortInterval (spaces.{u}.δ 3 T) 0 1 (by decide)
  let g := triangleInterval (spaces.{u}.δ 0 T)
  let k := moveValue hD
  obtain ⟨z, hz⟩ := h₀
  have ha : g = SSet.const z := by
    change trianglePath ≫ (spaces.{u}.δ 0 T).map (node 0) (node 2) = _
    rw [hz, SSet.comp_const]
  let q := (simplicialNerveEdgeHom (spaces.{u}.δ 2 (spaces.{u}.δ 3 T))).hom.app (op ⦋0⦌) p
  let E := evalAtVertex p T'.obj
  let F := evalAtVertex q T'.obj
  have hEval := evaluate_homComp_of_const A B T' f g p q (shortInterval_eval (spaces.{u}.δ 3 T) p)
  have hh : squareSide 0 1 ≫ (apexSquare T ≫ E ≫ k) = g ≫ F ≫ k := by
    calc
      _ = (squareSide 0 1 ≫ apexSquare T) ≫ E ≫ k := (Category.assoc _ _ _).symm
      _ = (lift f g ≫ eComp SSet.{u} A B T') ≫ E ≫ k :=
        congrArg (fun m => m ≫ E ≫ k) (apexSquare_side_whiskered T).1
      _ = g ≫ F ≫ k :=
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) hEval)).trans (Category.assoc _ _ _)
  rw [hh, ha, SSet.const_comp]
  exact ⟨_, rfl⟩

/-- If all three other faces are strict, the actual upper pointing
track has identity class in the completed target Kan complex. -/
theorem originalStrictPointedRefinementTrack {A B : KanCat.{u}} {a : A.obj _⦋0⦌} {b : B.obj _⦋0⦌}
    (e : Edge (kanPointVertex (pointHom (Y := A) a)) (kanPointVertex (pointHom (Y := B) b)))
    (T : spaces.{u} _⦋3⦌) (hP : T.obj (node 0) = onePointSpace.{u}) (hB : T.obj (node 3) = B)
    (hT : originalPointedEdgeKanTriangle e.edge = spaces.{u}.δ 1 T)
    (h₀ : ∃ z, (spaces.{u}.δ 0 T).map (node 0) (node 2) = SSet.const z)
    (h₂ : ∃ z, (spaces.{u}.δ 2 T).map (node 0) (node 2) = SSet.const z)
    (h₃ : ∃ z, (spaces.{u}.δ 3 T).map (node 0) (node 2) = SSet.const z) :
    ∃ (z : B.obj _⦋0⦌) (t : Edge z z),
      originalPointedEdgeInterval e ≫ evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj =
        SSet.yonedaEquiv.symm t.edge ∧ homMk t = 𝟙 (HomotopyCategory.mk z) := by
  let : B.obj.KanComplex := B.property
  let p := movePoint hP.symm PUnit.unit
  let S := apexSquare T ≫ evalAtVertex p _ ≫ moveValue hB
  obtain ⟨z, hz⟩ := evaluatedLowerSide_const T p hB h₀
  have hId : squareSide 0 1 ≫ S = SSet.yonedaEquiv.symm (Edge.id z).edge := by
    apply SSet.yonedaEquiv.injective
    rw [hz, const_yoneda_one, Equiv.apply_symm_apply]
    rfl
  have hLeft : ∃ z, squareSide 1 0 ≫ S = SSet.const z := by
    obtain ⟨x, hx⟩ := h₂
    change ∃ z, squareSide 1 0 ≫ apexSquare T ≫ _ = _
    rw [← Category.assoc, (apexSquare_side_direct T).1, triangleInterval, Category.assoc, hx]
    simp only [SSet.comp_const, SSet.const_comp]
    exact ⟨_, rfl⟩
  have hRight : ∃ z, squareSide 1 1 ≫ S = SSet.const z := by
    obtain ⟨x, hx⟩ := apexSquare_side_constant T h₃
    change ∃ z, squareSide 1 1 ≫ apexSquare T ≫ _ = _
    rw [← Category.assoc, hx, SSet.const_comp]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht, hc⟩ := squareLegOppositeClass (Edge.id z) S hId hLeft hRight
  exact ⟨z, t, (originalPointedLegTrack_of_tetrahedron e T hP hB hT).trans ht,
    hc.trans (SSet.HomotopyCategory.homMk_id _ )⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
