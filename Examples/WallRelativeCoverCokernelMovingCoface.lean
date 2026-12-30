module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.WallRelativeCoverCokernel
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The normalized covering-chain cokernel of an edge in a triangle

The lifted coface sends the two edge vertices to distinct triangle vertices.
The simplicial monomorphism gives the canonical short exact sequence over the
group ring of the infinite cyclic group.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial SSet

namespace HigherToposTheory.Examples.WallRelativeCoverCokernel

noncomputable section

private abbrev G := Multiplicative ℤ

private abbrev α : (Δ[2] : SSet.{0}) ⟶ BG G :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private abbrev face : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)

private def faceVertexLabel (i : Fin 2) : Fin 3 :=
  stdSimplex.obj₀Equiv
    ((simplicialCover.map face α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, 1)).1

example :
    faceVertexLabel 0 = 0 ∧ faceVertexLabel 1 = 1 ∧
    Module.Finite (MonoidAlgebra ℤ G)
      ((cokernel (coverNormalizedChainComplexMap face α)).homology 0) := by
  refine ⟨rfl, rfl, ?_⟩
  exact coverNormalizedChainComplexMap_cokernel_homology_finite face α
    (HomotopyEquiv.refl (coverNormalizedChainComplex α)) 3
    (coverNormalizedChainComplex_moduleFinite α)
    (coverNormalizedChainComplex_moduleProjective α)
    (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT α 3) 0
    (fun j hj ↦ (Nat.not_lt_zero j hj).elim)

private theorem finiteDiscrete (m : ℕ) : (discreteKan (Fin m)).obj.Finite := by
  let X := (discreteKan (Fin m)).obj
  let : X.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Set.eq_univ_of_forall fun x ↦ X.σ_mem_degenerate (0 : Fin (k + 1)) x⟩
  exact finite_of_hasDimensionLT X 1 fun n _ ↦ by
    let : Finite (X _⦋n⦌) := inferInstanceAs (Finite (Fin m))
    exact Subtype.finite

private abbrev discreteFace : (discreteKan (Fin 2)).obj ⟶ (discreteKan (Fin 3)).obj :=
  (discreteKanFunctor.map (TypeCat.ofHom (Fin.castSucc : Fin 2 → Fin 3))).hom

private abbrev discreteClassifyingMap : (discreteKan (Fin 3)).obj ⟶ BG G :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private def discreteFaceVertexLabel (i : Fin 2) : Fin 3 :=
  ((simplicialCover.map discreteFace discreteClassifyingMap).app (op ⦋0⦌) (i, 1)).1

-- The finite discrete Kan target supplies its model through the compactness theorem.
example :
    discreteFaceVertexLabel 0 ≠ discreteFaceVertexLabel 1 ∧
    Module.Finite (MonoidAlgebra ℤ G)
      ((cokernel (coverNormalizedChainComplexMap discreteFace discreteClassifyingMap)).homology
        0) := by
  let : (discreteKan (Fin 2)).obj.Finite := finiteDiscrete 2
  have hX : IsCompactObject.{1, 0} (spaces.ofKan (discreteKan (Fin 3))) :=
    (isCompactObject_spaces_iff _).2 ⟨_, finiteDiscrete 3, ⟨Retract.refl _⟩⟩
  let : Mono discreteFace := (NatTrans.mono_iff_mono_app _).2 fun _ ↦ by
    apply (mono_iff_injective _).2
    exact Fin.castSucc_injective _
  constructor
  · change (0 : Fin 3) ≠ 1
    decide
  · exact coverNormalizedChainComplexMap_cokernel_homology_finite_of_isCompactObject
      (discreteKan (Fin 3)) hX discreteFace discreteClassifyingMap 0
      (fun j hj ↦ (Nat.not_lt_zero j hj).elim)

end

end HigherToposTheory.Examples.WallRelativeCoverCokernel
