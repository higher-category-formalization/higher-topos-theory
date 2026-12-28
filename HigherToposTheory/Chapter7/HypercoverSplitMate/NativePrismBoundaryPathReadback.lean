module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronFaceEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismSharedPaths

/-! Read the whiskered boundary paths of the actual prism square
in its prescribed native Kan coordinates. -/

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev E := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv

private abbrev nativePrism {A : SSet.{u + 1}} (H : A ⟶ spaces.{u}) := H ≫ E.{u}

private theorem nativePrismBoundary_face
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k : Fin 3) (i : Fin 4) :
    boundary.ι i ≫ prismTetraBoundary (nativePrism H) k =
      stdSimplex.δ i ≫ prismSimplex k ≫ H ≫ E := by
  simp only [prismTetraBoundary, nativePrism, boundary.ι_ι_assoc]

private theorem nativePrismBoundary_whiskerEdge
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k : Fin 3) (i : Fin 4) (j : Fin 3)
    {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (h : stdSimplex.δ j ≫ stdSimplex.δ i ≫ prismSimplex k ≫ H = SSet.yonedaEquiv.symm e.edge) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i ≫ prismTetraBoundary (nativePrism H) k) =
      E.app (op ⦋1⦌) e.edge := by
  rw [nativePrismBoundary_face]
  have hh := congrArg (· ≫ E.{u}) h
  simp only [Category.assoc] at hh
  rw [hh, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem nativePrismBoundary_triangle
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k : Fin 3) (i : Fin 4)
    {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g)
    (h : stdSimplex.δ i ≫ prismSimplex k ≫ H = SSet.yonedaEquiv.symm t.simplex) :
    boundary.ι i ≫ prismTetraBoundary (nativePrism H) k =
      SSet.yonedaEquiv.symm (E.app (op ⦋2⦌) t.simplex) := by
  rw [nativePrismBoundary_face]
  have hh := congrArg (· ≫ E.{u}) h
  simp only [Category.assoc] at hh
  exact hh.trans (SSet.yonedaEquiv_symm_comp _ _)


end

end HigherToposTheory.HoyoisEquivalenceRecognition
