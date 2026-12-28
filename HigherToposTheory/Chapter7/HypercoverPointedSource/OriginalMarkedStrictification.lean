module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualMarkedStrictificationTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedStrictificationTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedTetrahedronReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedTriangleUniverse
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictMarkedArrowReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift
import all HigherToposTheory.Chapter5.Filtered
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-! The factorization premise of strict marked finality in the actual
coherent source slice. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex StrictLocalLifting

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

private abbrev markedVertex (j : MarkedSource a) : (MarkedSourceNerve a) _⦋0⦌ :=
  ULift.up (nerveVertex (op j))

private abbrev strictNerveEdge {j k : MarkedSource a} (p : j ⟶ k) :
    Edge (markedVertex a k) (markedVertex a j) :=
  edgeULiftUp.{u+2} (nerve.edgeMk p.op)

private theorem strict_marked_vertex_surj :
    Function.Surjective (markedVertex a) := by
  intro x
  obtain ⟨j, hj⟩ := nerveVertex_surjective x.down
  exact ⟨j.unop, ULift.down_injective hj⟩

/-- The actual class of the specified slice arrow becomes the image of an
original strict marked arrow after further original acyclic refinement. -/
theorem strictMarkedComponentFunctor_strictify :
    ∀ (j k : (MarkedSourceNerve a).HomotopyCategory)
      (f : (strictMarkedComponentFunctor a).obj j ⟶ (strictMarkedComponentFunctor a).obj k),
      ∃ (w : (MarkedSourceNerve a).HomotopyCategory) (q : j ⟶ w)
        (r : (strictMarkedComponentFunctor a).obj k ⟶ (strictMarkedComponentFunctor a).obj w),
        f ≫ r = (strictMarkedComponentFunctor a).map q := by
  let : ∀ (x y : KanIndex (ObjectClass.split J X)), (x ⟶[SSet.{u}] y).KanComplex := HypercoverExInfinity.kan_hom
  let : (SimplicialNerve (KanIndex (ObjectClass.split J X))).Quasicategory := SimplicialNerve.quasicategory _
  let : (comparisonIndex J X).Quasicategory := quasicategory_op
  let : (largeComparisonIndex J X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (coherentMarkedSlice a).Quasicategory := quasicategory_simplicialUndercategory _
  intro j k f
  induction j using SSet.HomotopyCategory.rec with | mk j
  induction k using SSet.HomotopyCategory.rec with | mk k
  obtain ⟨j, rfl⟩ := strict_marked_vertex_surj a j
  obtain ⟨k, rfl⟩ := strict_marked_vertex_surj a k
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨w, r, q, F, hr, hq, hF₀, hF₁, hF₂⟩ := exists_originalMarkedStrictificationTetrahedron f
  let l : MarkedSource a := ⟨Over.mk (r ≫ k.obj.hom), hr.comp k.property⟩
  let s : l ⟶ k := ObjectProperty.homMk (Over.homMk r rfl)
  let t : l ⟶ j := ObjectProperty.homMk (Over.homMk q hq)
  let p := strictNerveEdge a s
  let d := strictNerveEdge a t
  let e := strictMarkedSourceSlice a
  let I := (simplicialNerveEnrichmentULiftIso.{u,u+1} (KanIndex (ObjectClass.split J X))).hom
  let Q := SSet.yonedaEquiv (F ≫ I)
  have face (i : Fin 4) :
      (SimplicialNerve (KanIndex (ObjectClass.split J X))).δ i Q =
        SSet.yonedaEquiv ((stdSimplex.δ i ≫ F) ≫ I) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm)
  have H₀ : (SimplicialNerve (KanIndex (ObjectClass.split J X))).δ 0 Q = nativeMarkedSimplex a 1 f.edge := by
    refine (face 0).trans ?_
    rw [hF₀, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (nerveSimplexEquiv (KanIndex (ObjectClass.split J X)) (op ⦋2⦌)).apply_symm_apply _
  have H₁ : (SimplicialNerve (KanIndex (ObjectClass.split J X))).δ 1 Q = nativeMarkedSimplex a 1 (d.map e).edge := by
    refine (face 1).trans ?_
    rw [hF₁, liftedMarkedStrictTriangle_nerve, Equiv.apply_symm_apply]
    exact (nativeMarkedSimplex_strictArrow a t).symm
  have H₂ : (SimplicialNerve (KanIndex (ObjectClass.split J X))).δ 2 Q = nativeMarkedSimplex a 1 (p.map e).edge := by
    refine (face 2).trans ?_
    rw [hF₂, liftedMarkedStrictTriangle_nerve, Equiv.apply_symm_apply]
    exact (nativeMarkedSimplex_strictArrow a s).symm
  refine ⟨SSet.HomotopyCategory.mk (markedVertex a l), SSet.HomotopyCategory.homMk d,
    SSet.HomotopyCategory.homMk (p.map e), ?_⟩
  rw [SSet.mapHomotopyCategory_map_homMk]
  exact originalMarkedSlice_comp_of_nativeTetrahedron a f (p.map e) (d.map e) Q H₀ H₂ H₁

end
end HigherToposTheory.HoyoisEquivalenceRecognition
