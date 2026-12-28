module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismSharedPaths
import all HigherToposTheory.Chapter4.IdempotentCoherence

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Put the actual three prism squares in the same long Hom from the
initial to the terminal vertex of the prism. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

variable {D : SmallSimplicialCategory.{u}}

local notation "N" => simplicialNerveFunctor.obj D

private theorem prismTetraEndpointHom_eq (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) (k : Fin 3) :
    endpointHom (prismTetraBoundary H k) = endpointHom (prismTetraBoundary H 2) :=
  congrArg₂ (fun x y : D => x ⟶[SSet.{u}] y)
    (prismTetraVertex_eq H k 2 0 0 (by fin_cases k <;> rfl))
    (prismTetraVertex_eq H k 2 3 3 (by fin_cases k <;> rfl))

private abbrev prismEndpointSide (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N)
    (k : Fin 3) (i j : Fin 2) : (Δ[1] : SSet.{u}) ⟶ endpointHom (prismTetraBoundary H 2) :=
  coherentNerveTetrahedronSide (prismTetraBoundary H k) i j ≫
    eqToHom (prismTetraEndpointHom_eq H k)

/-- In the common endpoint Hom the two shared sides have exactly the
same interval maps in both of their incident tetrahedra. -/
private theorem prismEndpointSide_shared (H : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ N) :
    prismEndpointSide H 2 1 0 = prismEndpointSide H 1 1 0 ∧
    prismEndpointSide H 1 0 0 = prismEndpointSide H 0 0 0 := by
  have cast_eq {U V W : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ U} {g : (Δ[1] : SSet.{u}) ⟶ V}
      (h : HEq f g) (hU : U = W) (hV : V = W) : f ≫ eqToHom hU = g ≫ eqToHom hV := by
    have e : U = V := hU.trans hV.symm
    cases e
    exact congrArg (· ≫ eqToHom hU) (eq_of_heq h)
  obtain ⟨h₂, h₁⟩ := prismSharedTrianglePaths H
  exact ⟨cast_eq h₂ _ _, cast_eq h₁ _ _⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
