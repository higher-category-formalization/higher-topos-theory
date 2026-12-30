module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter6.EfficientGroupoidRelations
import HigherToposTheory.Chapter6.NToposGiraudShift
import HigherToposTheory.Chapter6.NToposSheafEquivalence
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import HigherToposTheory.Chapter6.TruncatedLocalityTransport
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The category of sets

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) applies to the
nerve of `Type 0` in the ambient universe `1` with `n = 1`.
Presentability comes from the ordinary category of sets. The comparison with 0-truncated spaces
supplies universal small colimits and locality of monomorphisms. Locality gives disjoint coproducts
and effectiveness of 1-efficient groupoids. The resulting sheaf equivalence carries the swap of
the two elements of `Bool` to a nonidentity endomorphism.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace SetNToposSheafEquivalenceExamples

private theorem nerveTypeGiraudHypotheses :
    IsPresentableQuasicategory.{0, 1} (nerve (Type 0)) ∧
      HasSmallUniversalColimits.{1, 0} (nerve (Type 0)) ∧
      DisjointCoproductPullback.HasDisjointCoproducts (nerve (Type 0)) ∧
        ∀ Q : SimplicialObjectIn (nerve (Type 0)),
          IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid 1 Q := by
  have hPres : IsPresentableQuasicategory.{0, 1} (nerve (Type 0)) :=
    (isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable _).2 inferInstance
  obtain ⟨f, hf⟩ := exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type.{0}
  obtain ⟨e, hfe, hef⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have he := (categoricalEquivalences_iff_exists_inverse e).2 ⟨f, hef, hfe⟩
  obtain ⟨hUniv, hN, hLocal⟩ := htt6415_two_imp_four isInfinityTopos_spaces.{0} 1 he
  have hDis := NToposGiraud.hasDisjointCoproducts_of_isLocalMorphismClass (n := 1)
    (by decide) hUniv hLocal
  refine ⟨hPres, hUniv, hDis, fun Q ↦ ⟨?_, ?_⟩⟩
  · exact (categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient 1).1 hN Q
  · exact NToposGiraud.htt6449_iv.{0, 0} (n := 1) (by decide) hPres hUniv hLocal Q

private def swapBool : (Bool : Type 0) ⟶ Bool :=
  TypeCat.ofHom Bool.not

private theorem boolSwap_ne_id :
    HomotopyCategory.homMk (nerve.edgeMk swapBool) ≠
      𝟙 (HomotopyCategory.mk (nerveVertex (Bool : Type 0))) := by
  intro h
  let compare : (nerve (Type 0)).HomotopyCategory ⥤ Type 0 :=
    SSet.Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
      (fun x ↦ by simpa using! nerve.homEquiv_id x)
      (fun triangle ↦ nerve.homEquiv_comp triangle)
  have heq := congrArg compare.map h
  change swapBool = 𝟙 (Bool : Type 0) at heq
  exact Bool.noConfusion (ConcreteCategory.congr_hom heq false)

/-- The nerve of sets is equivalent to the 0-truncated sheaves on a small site, and the
image of the Boolean swap is distinct from the identity. -/
theorem exists_setSheafEquivalence_movingBool :
    ∃ (C : SSet.{0}) (_ : C.Quasicategory), IsNCategory 1 C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (g : nerve (Type 0) ⟶
          (truncatedObjects 0 (SiteSheaves.sheavesOnSite J : SSet.{1}) : SSet.{1})),
        categoricalEquivalences g ∧
          (mapHomotopyCategory g).map (HomotopyCategory.homMk (nerve.edgeMk swapBool)) ≠
            𝟙 ((mapHomotopyCategory g).obj (HomotopyCategory.mk (nerveVertex (Bool : Type 0)))) := by
  obtain ⟨hPres, hUniv, hDis, hiv⟩ := nerveTypeGiraudHypotheses
  obtain ⟨C, hC, hN, hFin, J, g, hg⟩ :=
    SiteSheaves.exists_categoricalEquivalences_truncatedSheaves hPres hUniv hDis hiv
  refine ⟨C, hC, hN, hFin, J, g, hg, ?_⟩
  let := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g
    hg).isEquivalence_mapHomotopyCategory
  intro h
  apply boolSwap_ne_id
  exact (mapHomotopyCategory g).map_injective (h.trans ((mapHomotopyCategory g).map_id _).symm)

end SetNToposSheafEquivalenceExamples
