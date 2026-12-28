module

import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! The literal side triangles of a moving prism, with no constancy
assumption on its boundary. -/

open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

private def prismBoundaryTriangle (i : Fin 3) (k : Fin 2) : Fin 3 × Fin 4 :=
  ![![(1, 0), (2, 0)], ![(0, 2), (2, 1)], ![(0, 3), (1, 3)]] i k

/-- Both triangles of each edge prism are exactly the indicated faces of
the three tetrahedra of a triangle prism. -/
private theorem prismBoundaryTriangle_eq (i : Fin 3) (k : Fin 2) :
    (stdSimplex.δ (prismBoundaryTriangle i k).2 : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫
      prismSimplex (prismBoundaryTriangle i k).1 = prismSimplex k ≫ (stdSimplex.δ i ▷ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases i <;> fin_cases k <;> fin_cases j <;> rfl

/-- The two shared triangles of the refinement prism are literally the
same simplex on either side of each adjacency. -/
private theorem prismSharedTriangles {Y : SSet.{u}} (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Y) :
    stdSimplex.δ (2 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ H =
      stdSimplex.δ (2 : Fin 4) ≫ prismSimplex (1 : Fin 3) ≫ H ∧
    stdSimplex.δ (1 : Fin 4) ≫ prismSimplex (1 : Fin 3) ≫ H =
      stdSimplex.δ (1 : Fin 4) ≫ prismSimplex (0 : Fin 3) ≫ H := by
  constructor
  · have h := prism_face_eq.{u} 2 1 2 2 (fun j => by fin_cases j <;> rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) h).trans (Category.assoc _ _ _))
  · have h := prism_face_eq.{u} 1 0 1 1 (fun j => by fin_cases j <;> rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) h).trans (Category.assoc _ _ _))

end HigherToposTheory.HoyoisEquivalenceRecognition
