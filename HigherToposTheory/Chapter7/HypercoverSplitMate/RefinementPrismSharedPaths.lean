module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismFaceCoordinates
import all HigherToposTheory.Chapter4.IdempotentCoherence

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! The actual adjacent prism tetrahedra share the same endpoint
coordinates and the same two internal long-Hom paths. -/

open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit
open CoherentNerveBoundaryFillers

universe u

noncomputable section

variable {D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor.obj D

private abbrev prismTetraBoundary (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) (k : Fin 3) :
    (∂Δ[3] : SSet.{u}) ⟶ N :=
  (boundary 3).ι ≫ prismSimplex k ≫ H

set_option backward.isDefEq.respectTransparency false in
private theorem prismTetraVertex_eq (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N)
    (k k' : Fin 3) (i i' : Fin 4) (h : prismWalk k i = prismWalk k' i') :
    coherentNerveTetrahedronVertex (prismTetraBoundary H k) i =
      coherentNerveTetrahedronVertex (prismTetraBoundary H k') i' := by
  rw [coherentNerveTetrahedronVertex, coherentNerveTetrahedronVertex, boundaryAdjunct_obj,
    boundaryAdjunct_obj]
  apply congrArg (fun x => (H.app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩)
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  obtain rfl : j = 0 := Fin.eq_zero j
  change prodStdSimplex.objEquiv.{u}
      ((prismSimplex.{u} k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) 0 =
    prodStdSimplex.objEquiv.{u}
      ((prismSimplex.{u} k').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i')) 0
  rw [prismSimplex_app, prismSimplex_app]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem prismTetraPath_heq_of_face_eq
    (B B' : (∂Δ[3] : SSet.{u}) ⟶ N) (i i' : Fin 4)
    (h : boundary.ι i ≫ B = boundary.ι i' ≫ B') :
    HEq (tetraTrianglePath B i) (tetraTrianglePath B' i') := by
  have uncast {X Y : SSet.{u}} (e : X = Y) (f : (Δ[1] : SSet.{u}) ⟶ X) :
      HEq (f ≫ eqToHom e) f := by
    subst Y
    rw [eqToHom_refl, Category.comp_id]
  have compare (A : (∂Δ[3] : SSet.{u}) ⟶ N) (j : Fin 4) :
      HEq (tetraTrianglePath A j) (coherentNerveTrianglePath (boundary.ι j ≫ A)) := by
    change HEq (trianglePath ≫ _ ≫ eqToHom _) _
    rw [← Category.assoc]
    exact uncast _ _
  have h' (f g : (Δ[2] : SSet.{u}) ⟶ N) (hf : f = g) :
      HEq (coherentNerveTrianglePath f) (coherentNerveTrianglePath g) := by
    subst g
    rfl
  exact (compare B i).trans ((h' _ _ h).trans (compare B' i').symm)

/-- The shared faces determine literally the same long-Hom intervals,
up to the endpoint coordinates of the two adjacent tetrahedra. -/
private theorem prismSharedTrianglePaths (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) :
    HEq (tetraTrianglePath (prismTetraBoundary H 2) 2)
      (tetraTrianglePath (prismTetraBoundary H 1) 2) ∧
    HEq (tetraTrianglePath (prismTetraBoundary H 1) 1)
      (tetraTrianglePath (prismTetraBoundary H 0) 1) := by
  have h (k : Fin 3) (i : Fin 4) :
      boundary.ι i ≫ prismTetraBoundary H k = stdSimplex.δ i ≫ prismSimplex k ≫ H := by
    rw [prismTetraBoundary, ← Category.assoc, boundary.ι_ι]
  obtain ⟨h₂, h₁⟩ := prismSharedTriangles H
  exact ⟨prismTetraPath_heq_of_face_eq _ _ _ _ ((h 2 2).trans (h₂.trans (h 1 2).symm)),
    prismTetraPath_heq_of_face_eq _ _ _ _ ((h 1 1).trans (h₁.trans (h 0 1).symm))⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
