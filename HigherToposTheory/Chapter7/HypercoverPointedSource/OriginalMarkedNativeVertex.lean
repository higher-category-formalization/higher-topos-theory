module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedVertexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import all HigherToposTheory.Chapter6.GeneratedSieveImage
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-! Read the chosen marked simplex in the original coherent nerve.
Unlifting and reversing its free faces retains every actual simplex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex
attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

private theorem nativeMarkedSimplex_underVertex {b : (largeComparisonIndex J X) _⦋0⦌}
    (e : Edge (originalLiftedStage a) b) :
    nativeMarkedSimplex a 0 (HigherToposTheory.underVertexOfEdge e) =
      SSet.opObjEquiv e.edge.down := by
  unfold nativeMarkedSimplex
  rw [markedSliceSimplexChart_val, HigherToposTheory.underVertexOfEdge, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  have he : (prefixPointJoinStdIso.{u + 2} 0).inv ≫ (simplicialJoinStdIso.{u + 2} 0 0).hom =
      𝟙 (Δ[1] : SSet.{u + 2}) :=
    GeneratedSieveImage.stdEdgeIso_unique
      ((prefixPointJoinStdIso.{u + 2} 0).symm ≪≫ simplicialJoinStdIso.{u + 2} 0 0)
  rw [← Category.assoc, he, Category.id_comp, Equiv.apply_symm_apply]

/-- At a literal strict marked vertex, the original nerve coordinate is
the very simplex of the marked arrow, with opposite order removed. -/
theorem nativeMarkedSimplex_strictMark (j : MarkedSource a) :
    nativeMarkedSimplex a 0
      ((strictMarkedSourceSlice a).app (op ⦋0⦌) (ULift.up (nerveVertex (op j)))) =
      SSet.opObjEquiv (completedRefinementSimplex j.obj.hom) := by
  rw [strictMarkedSourceSlice_vertex, nativeMarkedSimplex_underVertex]
  rfl

private theorem originalMark_edgeHom {b c : Index (ObjectClass.split J X)} (r : b ⟶ c) :
    simplicialNerveEdgeHom (SSet.opObjEquiv (completedRefinementSimplex r)) = r := by
  apply (eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X))).injective
  rw [simplicialNerveEdgeHom, eHomEquiv_thickeningFunctorHom]
  rfl


private theorem originalMark_edge {b c : Index (ObjectClass.split J X)} (r : b ⟶ c) :
    SSet.opObjEquiv (completedRefinementSimplex r) =
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete b) (Y := complete c) r).edge := by
  let x := SSet.opObjEquiv (completedRefinementSimplex r)
  refine (ordinaryToSimplicialNerve_simplicialNerveEdgeHom x).symm.trans ?_
  exact congrArg (fun f : b ⟶ c =>
    (ordinaryToSimplicialNerve (KanIndex (ObjectClass.split J X))).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (originalMark_edgeHom r)


private abbrev strictMarkVertex (j : MarkedSource a) :=
  (strictMarkedSourceSlice a).app (op ⦋0⦌) (ULift.up (nerveVertex (op j)))

/-- The specified coherent slice edge has its two original strict marked
arrows as the faces incident to the marked object. Its remaining face
is exactly an original arrow in the completed index. -/
theorem nativeMarkedTriangle_faces {j k : MarkedSource a}
    (f : Edge (strictMarkVertex a j) (strictMarkVertex a k)) :
    let T := nativeMarkedSimplex a 1 f.edge
    (N (J := J) (X := X)).δ 0 T =
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete j.obj.left)
        (Y := complete a) j.obj.hom).edge ∧
    (N (J := J) (X := X)).δ 1 T =
      (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete k.obj.left)
        (Y := complete a) k.obj.hom).edge ∧
    (ordinaryToSimplicialNerve (KanIndex (ObjectClass.split J X))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (simplicialNerveEdgeHom ((N (J := J) (X := X)).δ 2 T))) =
      (N (J := J) (X := X)).δ 2 T := by
  dsimp only
  have h₀ := nativeMarkedSimplex_face a (1 : Fin 2) f.edge
  have h₁ := nativeMarkedSimplex_face a (0 : Fin 2) f.edge
  rw [f.src_eq, nativeMarkedSimplex_strictMark a j] at h₀
  rw [f.tgt_eq, nativeMarkedSimplex_strictMark a k] at h₁
  exact ⟨h₀.symm.trans (originalMark_edge j.obj.hom),
    h₁.symm.trans (originalMark_edge k.obj.hom), ordinaryToSimplicialNerve_simplicialNerveEdgeHom _⟩

/-- The remaining face of the prescribed marked triangle is the literal
original refinement from its target cover to its source cover. -/
theorem exists_nativeMarkedTriangle_strictHom {j k : MarkedSource a}
    (f : Edge (strictMarkVertex a j) (strictMarkVertex a k)) :
    ∃ g : k.obj.left ⟶ j.obj.left,
      (N (J := J) (X := X)).δ 2 (nativeMarkedSimplex a 1 f.edge) =
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete k.obj.left)
          (Y := complete j.obj.left) g).edge := by
  let T := nativeMarkedSimplex a 1 f.edge
  obtain ⟨h₀, h₁, _⟩ := nativeMarkedTriangle_faces a f
  let e : Edge (simplicialNerveVertex (complete k.obj.left)) (simplicialNerveVertex (complete j.obj.left)) :=
    Edge.mk ((N (J := J) (X := X)).δ 2 T) (by
      have he := SSet.δ_comp_δ_apply (by decide : (1 : Fin 2) ≤ 1) T
      exact he.trans ((congrArg ((N (J := J) (X := X)).δ 1) h₁).trans
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete k.obj.left)
          (Y := complete a) k.obj.hom).src_eq)) (by
      have he := SSet.δ_comp_δ_apply (by decide : (0 : Fin 2) ≤ 1) T
      exact he.trans ((congrArg ((N (J := J) (X := X)).δ 1) h₀).trans
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete j.obj.left)
          (Y := complete a) j.obj.hom).src_eq))
  exact ⟨simplicialNerveHom e, congrArg Edge.edge (simplicialNerveEdge_simplicialNerveHom e).symm⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
