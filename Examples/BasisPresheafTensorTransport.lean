module

import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! A restriction of a two-open presheaf and the interval parameter move independently. -/

open CategoryTheory Opposite SSet MonoidalCategory
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

namespace HigherToposTheory.Examples.BasisPresheafTensorTransport

noncomputable section

private abbrev Basis := Fin 2
private abbrev I := (Δ[1] : SSet.{0})

private def vertex (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

-- Reverse the ordinal so the restriction goes from the larger open to the smaller one.
private def reverse : Basisᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private def sections : Basisᵒᵖ ⥤ SSet.{0} :=
  reverse ⋙ ComposableArrows.mk₁ (SSet.const (vertex 0) : I ⟶ I)

private def restrict : op (1 : Basis) ⟶ op (0 : Basis) :=
  (homOfLE (show (0 : Basis) ≤ 1 by decide)).op

private abbrev T := presheafTensorBifunctor Basis

example : (((T.obj sections).obj I).map restrict).app (op ⦋0⦌) (vertex 1, vertex 1) =
    (vertex 0, vertex 1) := rfl

-- Collapsing only the interval switches the outcome, even on the same input.
example : (((T.obj sections).map (SSet.const (vertex 0) : I ⟶ I)).app (op 1)).app (op ⦋0⦌)
    (vertex 1, vertex 1) ≠ (vertex 0, vertex 1) := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h))

private abbrev target : Basisᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj I

private def parameter : (T.obj sections).obj I ⟶ target where
  app V := CartesianMonoidalCategory.snd (sections.obj V) I
  naturality := by intros; ext n x; rfl

-- The two ends of a single 1-simplex of the mapping space give distinct maps.
private def path : I ⟶ simplicialPresheafMappingSpace sections target :=
  letI := simplicialPresheafEnrichedOrdinaryCategory Basis
  ((simplicialPresheafSimplicialTensorCotensor Basis).tensorHom.adj sections).homEquiv I target
    parameter

example : path.app (op ⦋0⦌) (vertex 0) ≠ path.app (op ⦋0⦌) (vertex 1) := by
  intro h
  have he := congrArg (fun a ↦ (a.app (op 1)).app (op ⦋0⦌)
    (vertex 0, stdSimplex.obj₀Equiv.symm 0)) h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective he)

end

end HigherToposTheory.Examples.BasisPresheafTensorTransport
