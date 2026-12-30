module
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.SiftedColimitCriterion

/-!
Narrow-import witnesses for HTT Lemma 5.5.8.14, Proposition 5.5.8.15, Remark 5.3.5.9 and
Corollary 5.5.8.17.

`SiftedColimitCriterion` supplies the collections of shapes, the free cocompletions and the
comparison of sifted colimits with filtered colimits and geometric realizations. The shapes and the
generated full subcategories are exposed, so a `module` importer can unfold them. The reflection of
homotopies is in `HomotopyReflection`, which `SiftedColimitCriterion` imports privately.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace SiftedCocompletionImportTests

-- Both collections of shapes unfold. The point is a filtered shape, so it is a sifted one.
example : IsSifted (Δ[0] : SSet.{u + 1}) :=
  (filteredOrRealizationShapes_le.{u} _
    (Or.inl ⟨inferInstance, isKappaFiltered_point Cardinal.isRegular_aleph0⟩)).2

-- A functor on `P_Σ(C)` is determined by its restriction to `C`, if it preserves small filtered
-- colimits and geometric realizations. No colimits in the target are needed.
example {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    {D : SSet.{u + 1}} [D.Quasicategory]
    {f g : (productPreservingPresheaves C : SSet.{u + 1}) ⟶ D}
    (hf : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} f)
    (hg : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} g)
    (h : AreHomotopic (productPreservingYoneda C ≫ f) (productPreservingYoneda C ≫ g)) :
    AreHomotopic f g :=
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (isGeneratedCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).areHomotopic_of_comp hf hg h

-- With no shapes, the generated subcategory consists of the representable presheaves.
example {A : SSet.{u}} {x : (printedPresheaves A).HomotopyCategory}
    (hx : generatedPresheafObjects (fun _ ↦ False) A x) :
    ∃ a, HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) a) = x :=
  hx (fun y ↦ ∃ a, HomotopyCategory.mk ((printedYonedaEmbedding A).app (op ⦋0⦌) a) = y)
    (fun a ↦ ⟨a, rfl⟩) fun _ h ↦ h.elim

end SiftedCocompletionImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.productPreservingPresheafObjects_le,
  ``HigherToposTheory.productPreservingPresheafObjects_iff_exists_simplicialResolution,
  ``HigherToposTheory.LeftKanExtensionComparison.exists_cylinder,
  ``HigherToposTheory.IsGeneratedUnderColimits.areHomotopic,
  ``HigherToposTheory.AreHomotopic.of_comp_isFullyFaithful,
  ``HigherToposTheory.AreHomotopic.of_uliftFunctor_map,
  ``HigherToposTheory.IsGeneratedCocompletion.isColimitDiagram_comp,
  ``HigherToposTheory.IsGeneratedCocompletion.exists_extension,
  ``HigherToposTheory.IsGeneratedCocompletion.isPointwiseLeftKan_iff,
  ``HigherToposTheory.IsGeneratedCocompletion.isFreeCocompletion,
  ``HigherToposTheory.isGeneratedCocompletion_generatedYoneda,
  ``HigherToposTheory.isFreeCocompletion_generatedYoneda,
  ``HigherToposTheory.categoricalEquivalences_productPreservingYonedaRestriction,
  ``HigherToposTheory.isFreeCocompletion_productPreservingYoneda,
  ``HigherToposTheory.preservesSmallSiftedColimits_of_filtered_of_realization,
  ``HigherToposTheory.preservesSmallColimits_iff_preservesFiniteCoproducts,
  ``HigherToposTheory.SiftedColimitCriterion.exists_small_admitsFiniteCoproducts,
  ``HigherToposTheory.preservesSmallSiftedColimits_iff]
