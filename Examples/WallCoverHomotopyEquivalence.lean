module

import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter5.WallRelativeCoverCokernelEuler
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Data.ZMod.Defs

/-!
# Swapping the vertices of a discrete Kan complex

The transposition of the two vertices induces a homotopy equivalence on the actual normalized
chains of its two-sheeted cover. Its degree-one relative homology is stably free by the
fixed-classifier Wall obstruction criterion.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite Simplicial SSet

namespace HigherToposTheory.Examples.WallCoverHomotopyEquivalence

private abbrev X : SSet := (Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)

private def transposition : (Bool : Type) ≅ Bool where
  hom := TypeCat.ofHom Bool.not
  inv := TypeCat.ofHom Bool.not
  hom_inv_id := by ext b; cases b <;> rfl
  inv_hom_id := by ext b; cases b <;> rfl

private def swap : X ≅ X := (Functor.const SimplexCategoryᵒᵖ).mapIso transposition

private abbrev G := Multiplicative (ZMod 2)

private def α : X ⟶ BG G := SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

example :
    swap.hom.app (op ⦋0⦌) true = false ∧
      ∃ e : HomotopyEquiv (coverNormalizedChainComplex (swap.hom ≫ α)) (coverNormalizedChainComplex α),
        e.hom = coverNormalizedChainComplexMap swap.hom α := by
  let : X.KanComplex := kanComplex_const Bool
  have hf : simplicialGeometricWeakEquivalences swap.hom :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map swap.hom).2 inferInstance
  exact ⟨rfl, exists_coverNormalizedChainComplexMap_homotopyEquiv_of_geometric hf α⟩

example :
    swap.hom.app (op ⦋0⦌) true = false ∧
      Module.IsStablyFree (MonoidAlgebra ℤ G)
        ((cokernel (coverNormalizedChainComplexMap swap.hom α)).homology 1) := by
  let target : KanCat := ⟨X, kanComplex_const Bool⟩
  let : X.KanComplex := target.property
  let : X.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Set.eq_univ_of_forall fun x ↦ X.σ_mem_degenerate (0 : Fin (k + 1)) x⟩
  let : X.Finite := SSet.finite_of_hasDimensionLT X 1 fun n _ ↦ by
    let : Finite (X _⦋n⦌) := inferInstanceAs (Finite Bool)
    exact Subtype.finite
  have hX : IsCompactObject.{1, 0} (spaces.ofKan target) :=
    (isCompactObject_spaces_iff _).2 ⟨X, inferInstanceAs X.Finite, ⟨Retract.refl _⟩⟩
  have hf : simplicialGeometricWeakEquivalences swap.hom :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map swap.hom).2 inferInstance
  have hmap := quasiIso_coverNormalizedChainComplexMap_of_geometric hf α
  have hExact := (coverNormalizedChainComplex_shortExact swap.hom α).acyclic_X₃ hmap
  have hbound := coverNormalizedChainComplex_subsingleton_of_hasDimensionLT α 1
  refine ⟨rfl, ?_⟩
  exact (normalizedCoverWallObstruction_eq_zero_iff_stablyFree_coverCokernel_homology
    target hX swap.hom α (HomotopyEquiv.refl (coverNormalizedChainComplex α)) 1
    (fun j hj ↦ hbound j (Nat.le_trans (by decide) hj)) (fun j _ ↦ hExact j)).mp
      (normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence target hX α swap.hom hf)

end HigherToposTheory.Examples.WallCoverHomotopyEquivalence
