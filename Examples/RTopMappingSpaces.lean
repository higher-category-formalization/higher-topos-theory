module

import all Examples.EtaleToposSubcategory
import HigherToposTheory.Chapter2.SubcategoryMappingSpaces
import HigherToposTheory.Chapter6.EtaleToposSubcategory
import HigherToposTheory.Chapter7.RTopMappingSpaces

/-!
# Mapping spaces of `RTop` and of `RTop^ét`

The mapping spaces of `RTop^ét` are unions of components of the mapping spaces of `RTop`. In general
these are not all components: the geometric morphism `Fun(Δ¹, 𝒮) ⟶ Fun(Δ⁰, 𝒮)` whose inverse image
sends a space `K` to the identity `K ⟶ K` is not étale, so its component is missing.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RTopMappingSpaces

noncomputable section

/-- `RTop^ét` contains a simplex of `RTop` as soon as it contains its edges. -/
theorem mem_rTopEt_of_edges (n : ℕ) (σ : (rTop.{u} : SSet.{u + 2}) _⦋n⦌)
    (h : ∀ α : ⦋1⦌ ⟶ ⦋n⦌, (rTop.{u} : SSet.{u + 2}).map α.op σ ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    σ ∈ rTopEt.{u}.obj (op ⦋n⦌) := by
  refine (mem_rTopEt_iff σ).2 fun α ↦ ?_
  rw [← edgePushforward_mk']
  exact (edge_mem_rTopEt_iff _).1 (h α)

/-- A vertex of a mapping space of `RTop` comes from `RTop^ét` if and only if its direct image is an
étale geometric morphism. -/
theorem mem_range_rTopEt_iff (v w : (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌) (e : Edge v.1 w.1) :
    (rightMappingSpaceEdgeEquiv v.1 w.1).symm e ∈
      (Subcomplex.range (rightMappingSpaceMap rTopEt.{u}.ι v w)).obj (op ⦋0⦌) ↔
        e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  rw [range_rightMappingSpaceMap_ι _ mem_rTopEt_of_edges]
  refine (mem_fullSubcategory_obj_zero _ _).trans ?_
  change ((rightMappingSpaceEdgeEquiv v.1 w.1)
    ((rightMappingSpaceEdgeEquiv v.1 w.1).symm e)).edge ∈ _ ↔ _
  rw [Equiv.apply_symm_apply]

/-- A mapping space of `RTop^ét` which is not the whole mapping space of `RTop`. -/
theorem exists_range_ne_top : ∃ v w : (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌,
    Subcomplex.range (rightMappingSpaceMap rTopEt.{u}.ι v w) ≠ ⊤ := by
  obtain ⟨e, he⟩ := EtaleToposSubcategory.exists_notMem_rTopEt.{u}
  have key {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : Edge v w)
      (hf : f.edge ∉ rTopEt.{u}.obj (op ⦋1⦌)) : Subcomplex.range (rightMappingSpaceMap rTopEt.{u}.ι
        ⟨v, mem_rTopEt_vertex v⟩ ⟨w, mem_rTopEt_vertex w⟩) ≠ ⊤ := fun h ↦ by
    refine hf ((mem_range_rTopEt_iff ⟨v, mem_rTopEt_vertex v⟩ ⟨w, mem_rTopEt_vertex w⟩ f).1 ?_)
    rw [h]
    trivial
  exact ⟨_, _, key (Edge.mk' e) he⟩

/-- In the mapping space from an ∞-topos to itself, the identity functor is the identity edge. -/
theorem exists_equivalence_identity (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ c : (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore (vertexCarrier v.1)
        (vertexCarrier v.1)) ⟶ rightMappingSpace v v, HasSimplicialHomotopyInverse c ∧
      rightMappingSpaceEdgeEquiv v v (c.app (op ⦋0⦌) (ULift.up (geometricMorphismCoreVertex
        (identityGeometricMorphism (isInfinityTopos_of_mem_rTop v))))) = Edge.id v := by
  obtain ⟨c, hc, h⟩ := exists_equivalence_geometricMorphismCore_rightMappingSpace v v
  refine ⟨c, hc, ?_⟩
  rw [h _ (Edge.id v) ((edgePushforward_id v).trans (identityGeometricMorphism_pushforward _).symm),
    Equiv.apply_symm_apply]

end

end HigherToposTheory.Examples.RTopMappingSpaces
