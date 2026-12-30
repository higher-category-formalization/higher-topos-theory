module

import HigherToposTheory.Chapter6.TruncatedObjectLocality
import all HigherToposTheory.Chapter5.IndNCategories
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.Tactic.NormNum

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedObjectLocality

private abbrev bottom : (nerve Bool) _⦋0⦌ := nerveEquiv.symm false
private abbrev top : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true
private def inclusion : Edge bottom top := nerve.edgeMk (homOfLE (by decide : false ≤ true))
private def inclusionMap : (Δ[1] : SSet.{0}) ⟶ nerve Bool := SSet.yonedaEquiv.symm inclusion.edge

private theorem truncated (z : (nerve Bool) _⦋0⦌) : IsTruncatedObject 0 z := by
  intro x
  simpa only [Int.reduceSub] using
    isHomotopyTruncated_rightMappingSpace_of_nCategory (C := nerve Bool) (n := 1) (by norm_num)
      ⟨nerve Bool, 𝟙 _, isNCategory_one_nerve Bool, SimplicialMap.IsCategoricalEquivalence.id _⟩ x z

private theorem hom_subsingleton (x y : (nerve Bool) _⦋0⦌) :
    Subsingleton (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  constructor
  intro f g
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  exact congrArg homMk (nerve.homEquiv.injective (Subsingleton.elim _ _))

private theorem noHomToBottom : IsEmpty (HomotopyCategory.mk top ⟶ HomotopyCategory.mk bottom) := by
  constructor
  intro f
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
  change Edge top bottom at e
  exact (by decide : ¬ true ≤ false) (by
    simpa only [Equiv.apply_symm_apply] using leOfHom (nerve.homEquiv e))

/-- The inclusion of the lower vertex into the upper vertex is a genuinely nonidentity edge.
Precomposition is a bijection for arrows into the upper vertex, and fails to be surjective
for arrows into the lower vertex. -/
example :
    bottom ≠ top ∧
      Function.Bijective (fun s : HomotopyCategory.mk top ⟶ HomotopyCategory.mk top ↦
        homMk inclusion ≫ s) ∧
      ¬ Function.Bijective (fun s : HomotopyCategory.mk top ⟶ HomotopyCategory.mk bottom ↦
        homMk inclusion ≫ s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (by simpa only [Equiv.apply_symm_apply] using congrArg nerveEquiv h)
  · let : Subsingleton (HomotopyCategory.mk top ⟶ HomotopyCategory.mk top) := hom_subsingleton _ _
    let : Subsingleton (HomotopyCategory.mk bottom ⟶ HomotopyCategory.mk top) := hom_subsingleton _ _
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun s ↦ ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
  · intro h
    obtain ⟨s, _⟩ := h.surjective (𝟙 _)
    exact noHomToBottom.false s

private theorem edgeVertex_source : edgeVertex inclusionMap 0 = bottom := by
  rw [← edge_δ_one]
  change (nerve Bool).δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm inclusion.edge)) = bottom
  rw [Equiv.apply_symm_apply, inclusion.src_eq]

private theorem edgeVertex_target : edgeVertex inclusionMap 1 = top := by
  rw [← edge_δ_zero]
  change (nerve Bool).δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm inclusion.edge)) = top
  rw [Equiv.apply_symm_apply, inclusion.tgt_eq]

/-- The actual class of one nonidentity edge distinguishes two zero-truncated objects by
locality: the upper object is local and the lower object is not. Both directions of the
hom-set criterion are exercised. -/
example : IsLocal ({inclusionMap} : Set ((Δ[1] : SSet.{0}) ⟶ nerve Bool)) top ∧
    ¬ IsLocal ({inclusionMap} : Set ((Δ[1] : SSet.{0}) ⟶ nerve Bool)) bottom := by
  constructor
  · apply (isLocal_iff_bijective_homMk_comp _ (truncated top)).2
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    let : Subsingleton (HomotopyCategory.mk (edgeVertex inclusionMap 1) ⟶
        HomotopyCategory.mk top) := hom_subsingleton _ _
    let : Subsingleton (HomotopyCategory.mk (edgeVertex inclusionMap 0) ⟶
        HomotopyCategory.mk top) := hom_subsingleton _ _
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun s ↦
      ⟨eqToHom (congrArg HomotopyCategory.mk edgeVertex_target), Subsingleton.elim _ _⟩⟩
  · intro h
    have hb := (isLocal_iff_bijective_homMk_comp _ (truncated bottom)).1 h inclusionMap (by simp)
    obtain ⟨f, _⟩ := hb.surjective (eqToHom (congrArg HomotopyCategory.mk edgeVertex_source))
    exact noHomToBottom.false (eqToHom (congrArg HomotopyCategory.mk edgeVertex_target.symm) ≫ f)

end HigherToposTheory.Examples.TruncatedObjectLocality
