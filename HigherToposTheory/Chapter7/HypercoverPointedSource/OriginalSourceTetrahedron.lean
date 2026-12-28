module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import HigherToposTheory.Chapter2.NerveSimplices

/-! The three canonical source triangles are faces of the actual cone
tetrahedron of two composable strict refinements. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

private abbrev completedOpHom (r : a ⟶ b) : op (complete b) ⟶ op (complete a) :=
  Quiver.Hom.op r

private abbrev liftedOrdinarySimplex {n : ℕ}
    (t : (Δ[n] : SSet.{u + 1}) ⟶ nerve ((KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ)) :
    (Δ[n] : SSet.{u + 2}) ⟶ largeComparisonIndex J X :=
  (uliftStdIso.{u + 1, u + 2} ⦋n⦌).inv ≫ LiftIndex.map (t ≫ ordinaryIndexMap)

private theorem liftedOrdinarySimplex_face {n : ℕ} (i : Fin (n + 2))
    (t : (Δ[n + 1] : SSet.{u + 1}) ⟶ nerve ((KanIndex (HypercoverIndex.ObjectClass.split J X))ᵒᵖ)) :
    stdSimplex.δ i ≫ liftedOrdinarySimplex t =
      liftedOrdinarySimplex (stdSimplex.δ i ≫ t) := by
  have h : (stdSimplex.δ i : (Δ[n] : SSet.{u + 2}) ⟶ Δ[n + 1]) ≫
      (uliftStdIso.{u + 1, u + 2} ⦋n + 1⦌).inv =
    (uliftStdIso.{u + 1, u + 2} ⦋n⦌).inv ≫
      LiftIndex.map (stdSimplex.δ i : (Δ[n] : SSet.{u + 1}) ⟶ Δ[n + 1]) := rfl
  rw [liftedOrdinarySimplex, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  simp only [liftedOrdinarySimplex, Category.assoc]

private theorem liftedOrdinarySimplex_edge (r : a ⟶ b) :
    liftedOrdinarySimplex (NerveSimplices.edge (completedOpHom r)) =
      SSet.yonedaEquiv.symm (sourceRefinement r).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private abbrev originalSourceIndexTriangle (r : a ⟶ b) (s : b ⟶ c) :=
  liftedOrdinarySimplex (NerveSimplices.triangle (completedOpHom s) (completedOpHom r))

private theorem originalSourceIndexTriangle_face (r : a ⟶ b) (s : b ⟶ c) :
    stdSimplex.δ (0 : Fin 3) ≫ originalSourceIndexTriangle r s =
      SSet.yonedaEquiv.symm (sourceRefinement r).edge ∧
    stdSimplex.δ (1 : Fin 3) ≫ originalSourceIndexTriangle r s =
      SSet.yonedaEquiv.symm (sourceRefinement (r ≫ s)).edge ∧
    stdSimplex.δ (2 : Fin 3) ≫ originalSourceIndexTriangle r s =
      SSet.yonedaEquiv.symm (sourceRefinement s).edge := by
  refine ⟨?_, ?_, ?_⟩
  · rw [liftedOrdinarySimplex_face, NerveSimplices.triangle_face12, liftedOrdinarySimplex_edge]
  · rw [liftedOrdinarySimplex_face, NerveSimplices.triangle_face02, ← op_comp]
    exact liftedOrdinarySimplex_edge (r ≫ s)
  · rw [liftedOrdinarySimplex_face, NerveSimplices.triangle_face01, liftedOrdinarySimplex_edge]

private abbrev joinToCone {T D : SSet.{u}} {n : ℕ} (q : simplicialRightCone T ⟶ D)
    (t : (Δ[n] : SSet.{u}) ⟶ T) :
    (Δ[n + 1] : SSet.{u}) ⟶ D :=
  (simplicialJoinStdIso n 0).inv ≫
    simplicialJoinBifunctor.map (t ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q

private theorem joinToCone_face {T D : SSet.{u}} (q : simplicialRightCone T ⟶ D)
    (t : (Δ[2] : SSet.{u}) ⟶ T) (i : Fin 3) :
    stdSimplex.δ i.castSucc ≫ joinToCone q t = joinToCone q (stdSimplex.δ i ≫ t) := by
  have h : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 2 0).hom =
      (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ i.castSucc := by
    have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hn
    refine hn.trans (congrArg _ ?_)
    rw [CosimplicialObject.δ]
    congr 1
    ext j : 3
    fin_cases i <;> fin_cases j <;> rfl
  have h' := congrArg (fun f => (simplicialJoinStdIso 1 0).inv ≫ f ≫
    (simplicialJoinStdIso 2 0).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at h'
  change _ = (simplicialJoinStdIso 1 0).inv ≫ _ ≫ q
  rw [joinToCone, ← Category.assoc, ← h', Category.assoc]
  change (simplicialJoinStdIso 1 0).inv ≫ (_ ≫ _ ≫ q) = _
  rw [← Functor.map_comp_assoc, prod_comp, Category.id_comp]

private theorem joinToCone_base {T D : SSet.{u}} (q : simplicialRightCone T ⟶ D)
    (t : (Δ[2] : SSet.{u}) ⟶ T) :
    stdSimplex.δ (3 : Fin 4) ≫ joinToCone q t = t ≫ colimitConeDiagram q := by
  have h : simplicialJoinInl (Δ[2] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 2 0).hom =
      stdSimplex.δ (3 : Fin 4) := by
    rw [simplicialJoinStdIso_inl]
    exact congrArg (SSet.stdSimplex.{u}.map) (by decide)
  rw [joinToCone, ← h, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

/-- The tetrahedron cut out of the actual cone by the ordinary strict
triangle of the two refinements in the completed index. -/
def originalSourceConeTetrahedron (K : KanCat.{u}) (r : a ⟶ b) (s : b ⟶ c) :
    (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  joinToCone (sourceCone K) (originalSourceIndexTriangle r s)

private theorem originalSourceConeTetrahedron_base (K : KanCat.{u}) (r : a ⟶ b) (s : b ⟶ c) :
    stdSimplex.δ (3 : Fin 4) ≫ originalSourceConeTetrahedron K r s =
      originalSourceIndexTriangle r s ≫ largeStrictDiagram K := by
  rw [originalSourceConeTetrahedron, joinToCone_base, sourceCone_base]

private theorem originalSourceConeTriangle_simplex (K : KanCat.{u}) (r : a ⟶ b) :
    (originalSourceConeTriangle K r).simplex =
      SSet.yonedaEquiv (joinToCone (sourceCone K) (SSet.yonedaEquiv.symm (sourceRefinement r).edge)) := by
  let T := largeComparisonIndex J X
  have readback (q : simplicialRightCone T ⟶ spaces.{u + 1}) (D : T ⟶ spaces.{u + 1})
      (z : spaces.{u + 1} _⦋0⦌) (hb : colimitConeDiagram q = D)
      (hz : colimitConeApex q = z) {i j : T _⦋0⦌} (e : Edge i j) :
      (show Edge.CompStruct (e.map D)
        ((colimitConeLeg q j).ofEq (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) j) hb) hz)
        ((colimitConeLeg q i).ofEq (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) i) hb) hz) from
          by subst D z; exact coneTriangle q e).simplex =
        SSet.yonedaEquiv (joinToCone q (SSet.yonedaEquiv.symm e.edge)) := by
    subst D z
    rfl
  exact readback (sourceCone K) (largeStrictDiagram K) (originalComparisonSource K)
    (sourceCone_base K) (spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)).2.2.symm (sourceRefinement r)

/-- The apex faces carry the very simplices used to define the original
forward paths, including the face for the composite strict map. -/
theorem originalSourceConeTetrahedron_faces (K : KanCat.{u}) (r : a ⟶ b) (s : b ⟶ c) :
    spaces.{u + 1}.δ 0 (SSet.yonedaEquiv (originalSourceConeTetrahedron K r s)) =
      (originalSourceConeTriangle K r).simplex ∧
    spaces.{u + 1}.δ 1 (SSet.yonedaEquiv (originalSourceConeTetrahedron K r s)) =
      (originalSourceConeTriangle K (r ≫ s)).simplex ∧
    spaces.{u + 1}.δ 2 (SSet.yonedaEquiv (originalSourceConeTetrahedron K r s)) =
      (originalSourceConeTriangle K s).simplex := by
  obtain ⟨h₀, h₁, h₂⟩ := originalSourceIndexTriangle_face r s
  refine ⟨?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, originalSourceConeTetrahedron,
      originalSourceConeTriangle_simplex]
    exact congrArg SSet.yonedaEquiv ((joinToCone_face _ _ (0 : Fin 3)).trans
      (congrArg (joinToCone (sourceCone K)) h₀))
  · rw [← stdSimplex.yonedaEquiv_δ_comp, originalSourceConeTetrahedron,
      originalSourceConeTriangle_simplex]
    exact congrArg SSet.yonedaEquiv ((joinToCone_face _ _ (1 : Fin 3)).trans
      (congrArg (joinToCone (sourceCone K)) h₁))
  · rw [← stdSimplex.yonedaEquiv_δ_comp, originalSourceConeTetrahedron,
      originalSourceConeTriangle_simplex]
    exact congrArg SSet.yonedaEquiv ((joinToCone_face _ _ (2 : Fin 3)).trans
      (congrArg (joinToCone (sourceCone K)) h₂))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
