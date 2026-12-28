module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.ConstantConeFamilies
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit

/-! The refinement prism of the displayed unit uses precisely the triangle
from the source cone join. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CategoryTheory.BraidedCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex HypercoverDisplayedColimit

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem lastPrismSimplex_coneEdgeShape :
    prismSimplex (1 : Fin 2) ≫ coneEdgeShape (Δ[1] : SSet.{u}) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv := by
  have h : (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ rightConeCylinder Δ[1] =
      coneEdgeShape Δ[1] := by
    rw [rightConeCylinder, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  rw [← h, rightConeCylinder_stdSimplex]
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom).1
  simp only [cylinderToSuffixPointJoin, cylinderToJoinBlocks, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem firstPrismSimplex_coneEdgeShape :
    prismSimplex (0 : Fin 2) ≫ coneEdgeShape (Δ[1] : SSet.{u}) =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv := by
  have h : (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ rightConeCylinder Δ[1] =
      coneEdgeShape Δ[1] := by
    rw [rightConeCylinder, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  rw [← h, rightConeCylinder_stdSimplex]
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom).1
  simp only [cylinderToSuffixPointJoin, cylinderToJoinBlocks, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem coneEdgeShape_refinement {I : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ I) :
    (f ▷ Δ[1]) ≫ coneEdgeShape I =
      coneEdgeShape (Δ[1] : SSet.{u}) ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have h := rightConeCylinder_naturality f
  rw [rightConeCylinder, rightConeCylinder, ← Category.assoc, braiding_naturality_right] at h
  exact (cancel_epi (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom).1
    (by simpa only [Category.assoc] using h)

/-- The simplex of the actual cone cylinder along an edge is the same join
simplex that defines the original source transport. -/
private theorem coneCylinder_refinementTriangle {I D : SSet.{u}}
    (q : simplicialRightCone I ⟶ D) {a b : I _⦋0⦌} (e : Edge b a) :
    prismSimplex (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫
      uncurry (colimitConeNaturalTransformation q) = SSet.yonedaEquiv.symm (coneTriangle q e).simplex := by
  let f := SSet.yonedaEquiv.symm e.edge
  change prismSimplex (1 : Fin 2) ≫ (f ▷ Δ[1]) ≫
    uncurry (colimitConeNaturalTransformation (show simplicialJoin I Δ[0] ⟶ D from q)) = _
  rw [colimitConeNaturalTransformation, uncurry_curry, ← Category.assoc (f ▷ Δ[1]), coneEdgeShape_refinement,
    Category.assoc (coneEdgeShape _), ← Category.assoc (prismSimplex _) (coneEdgeShape _),
    lastPrismSimplex_coneEdgeShape]
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
  rw [Equiv.symm_apply_apply, HigherToposTheory.simplicialJoinStdIso]

/-- The other simplex of the same cone prism is the degeneracy of the
starting radial edge, so it contributes a constant long-Hom path. -/
private theorem coneCylinder_refinementDegenerate {I D : SSet.{u}}
    (q : simplicialRightCone I ⟶ D) {a b : I _⦋0⦌} (e : Edge b a) :
    prismSimplex (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫
      uncurry (colimitConeNaturalTransformation q) =
    SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (colimitConeLeg q b).edge := by
  let f := SSet.yonedaEquiv.symm e.edge
  change prismSimplex (0 : Fin 2) ≫ (f ▷ Δ[1]) ≫
    uncurry (colimitConeNaturalTransformation (show simplicialJoin I Δ[0] ⟶ D from q)) = _
  rw [colimitConeNaturalTransformation, uncurry_curry, ← Category.assoc (f ▷ Δ[1]), coneEdgeShape_refinement,
    Category.assoc (coneEdgeShape _), ← Category.assoc (prismSimplex _) (coneEdgeShape _),
    firstPrismSimplex_coneEdgeShape, Category.assoc, Category.assoc, ← Category.assoc (SSet.stdSimplex.δ _)]
  erw [δ_one_comp_simplicialJoinStdIso_one_zero_inv]
  rw [Category.assoc, ← simplicialJoinBifunctor.map_comp_assoc, prod_comp, Category.id_comp]
  dsimp only [f]
  rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, colimitConeLeg_edge, Equiv.symm_apply_apply]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private theorem originalUnit_as_cone (K : KanCat.{u}) :
    SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K))).edge =
      colimitConeNaturalTransformation (sourceCone (J := J) (X := X) K) := by
  have h := congrArg SSet.yonedaEquiv.symm
    (spaceColimitUnit_edge (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K)))
  exact h.trans (Equiv.symm_apply_apply _ _)

/-- On a literal original refinement, the actual displayed unit prism has
the specified source cone triangle as its last face. -/
private theorem originalUnit_refinementTriangle (K : KanCat.{u}) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    prismSimplex (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm (sourceRefinement r).edge ▷ Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge) =
      SSet.yonedaEquiv.symm (originalSourceConeTriangle K r).simplex := by
  refine (congrArg (fun g => prismSimplex (1 : Fin 2) ≫
    (SSet.yonedaEquiv.symm (sourceRefinement r).edge ▷ Δ[1]) ≫ uncurry g)
      (originalUnit_as_cone (J := J) (X := X) K)).trans ?_
  refine (coneCylinder_refinementTriangle (sourceCone K) (sourceRefinement r)).trans ?_
  apply congrArg SSet.yonedaEquiv.symm
  have transport {I Y : SSet.{u + 2}} (q : simplicialRightCone I ⟶ Y) (D : I ⟶ Y) (z : Y _⦋0⦌)
      (hb : colimitConeDiagram q = D) (hz : colimitConeApex q = z)
      {i j : I _⦋0⦌} (e : Edge i j) :
      (coneTriangle q e).simplex =
        (show Edge.CompStruct (e.map D)
          ((colimitConeLeg q j).ofEq (congrArg (fun f : I ⟶ Y => f.app (op ⦋0⦌) j) hb) hz)
          ((colimitConeLeg q i).ofEq (congrArg (fun f : I ⟶ Y => f.app (op ⦋0⦌) i) hb) hz)
        from hb ▸ hz ▸ coneTriangle q e).simplex := by
    subst D z
    rfl
  exact transport (sourceCone K) (largeStrictDiagram K) (originalComparisonSource (J := J) (X := X) K)
    (spaceColimitFunctor_vertex (largeStrictDiagram K)).1
    (spaceColimitFunctor_vertex (largeStrictDiagram K)).2.2.symm (sourceRefinement r)

/-- The first simplex of the original unit prism is the specified
degeneracy of its original starting colimit leg. -/
private theorem originalUnit_refinementDegenerate (K : KanCat.{u}) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    prismSimplex (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm (sourceRefinement r).edge ▷ Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge) =
      SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (originalComponentLeg K b).edge := by
  refine (congrArg (fun g => prismSimplex (0 : Fin 2) ≫
    (SSet.yonedaEquiv.symm (sourceRefinement r).edge ▷ Δ[1]) ≫ uncurry g)
      (originalUnit_as_cone (J := J) (X := X) K)).trans ?_
  exact coneCylinder_refinementDegenerate (sourceCone K) (sourceRefinement r)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
