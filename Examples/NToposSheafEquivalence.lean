module

import HigherToposTheory.Chapter6.NToposSheafEquivalence
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
Examples for `HigherToposTheory.Chapter6.NToposSheafEquivalence`.

1. Under hypotheses (i)–(iv) of HTT Proposition 6.4.3.6, every representable presheaf `j(d)` on
   the `n`-category `C` is, up to equivalence, a value of `G`. Its values are the mapping spaces of
   `C`, which are `(n - 1)`-truncated because `C` is an `n`-category (Proposition 2.3.4.18), and it
   is a sheaf for the canonical topology, so it lies in the essential image described by
   `SiteSheaves.exists_canonicalSetting_of_hasDisjointCoproducts`.
2. The ∞-category `Shv≤n−1(C)` of the printed statement has an initial object, transported from
   `X` along the equivalence of `SiteSheaves.exists_categoricalEquivalences_truncatedSheaves`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

namespace NToposSheafEquivalenceExamples

universe u

/-- The representable presheaves on `C` lie in the essential image of `G`. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (G : X ⟶ presheaves C),
      IsNCategory (n : ℤ) C ∧ SimplicialMap.IsFullyFaithful G ∧
      ∀ d : C _⦋0⦌, ∃ x : X _⦋0⦌, Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d)) := by
  obtain ⟨C, _, F, G, hC, hf, hColim, hN, -, adj, hG, -, hff, -, -, hess⟩ :=
    SiteSheaves.exists_canonicalSetting_of_hasDisjointCoproducts hPres hUniv hDis hiv
  -- The mapping spaces of the `n`-category `C` are `(n - 1)`-truncated.
  have hT := (tfae_categoricalEquivalence_isNCategory (C := C) (by omega : -1 ≤ (n : ℤ))).out 2 3
  have hmap := hT.1 ⟨C, 𝟙 C, hN, SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 C)⟩
  refine ⟨C, inferInstance, G, hN, hG, fun d ↦ ?_⟩
  obtain ⟨x, ⟨φ⟩⟩ := (hess (printedYonedaVertex d)).2
    ⟨SiteSheaves.printedYonedaVertex_mem_sheavesOnSite adj hC hf hUniv hColim hff d,
      (isTruncatedObject_printedPresheaves_iff _ _).2 fun a ↦
        isTruncatedObject_value_printedYonedaVertex hmap a d⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact ⟨x, ⟨φ⟩⟩

/-- The ∞-category `Shv≤n−1(C)` of HTT Proposition 6.4.3.6 has an initial object. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (J : InfinityGrothendieckTopology C),
      IsNCategory (n : ℤ) C ∧
        HasInitialObject (truncatedObjects ((n : ℤ) - 1)
          (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) := by
  obtain ⟨C, _, hN, -, J, g, hg⟩ :=
    SiteSheaves.exists_categoricalEquivalences_truncatedSheaves hPres hUniv hDis hiv
  let : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨C, inferInstance, J, hN,
    (ZeroToposDisjointCoproducts.hasInitialObject_iff_of_categoricalEquivalences hg).1
      (hasInitialObject_of_admitsSmallColimits hPres.2)⟩

end NToposSheafEquivalenceExamples
