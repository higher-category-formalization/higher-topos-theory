module
import HigherToposTheory.Chapter5.CompactProjectiveSpaces

/-!
Narrow-import witnesses for HTT Definitions 5.5.8.18 and 5.5.8.23, Remarks 5.5.8.19 and 5.5.8.20,
Propositions 5.5.8.22 and 5.5.8.25 and Example 5.5.8.24.

The conditions on corepresented functors and the classes of finite coproducts are exposed, so a
`module` importer can unfold them.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CompactProjectiveGeneratorsImportTests

-- The empty coproduct: an initial object is projective, with no condition on the generators.
example {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsColimitsIndexedBy realizationShape C)
    {q : simplicialRightCone (nerve (Discrete PEmpty.{u + 1})) ⟶ C} (hq : IsColimitDiagram q) :
    IsProjectiveObject (colimitConeApex q) :=
  IsProjectiveObject.coproduct hC hq fun a ↦ (a.obj 0).as.elim

-- The condition on a corepresented functor unfolds to a statement about cones, for any shapes.
example {C : SSet.{u}} (x : C _⦋0⦌) : CorepresentedPreservesColimits (fun _ ↦ False) x :=
  fun _ h ↦ h.elim

-- The class of finite coproducts is monotone, since it unfolds.
example {C : SSet.{u}} {S T : ObjectProperty C.HomotopyCategory} (h : S ≤ T) :
    finiteCoproductsOf S ≤ finiteCoproductsOf T := by
  rintro x ⟨A, hA, q, hq, hx, hS⟩
  exact ⟨A, hA, q, hq, hx, fun a ↦ h _ (hS a)⟩

-- A locally small projectively generated ∞-category has the form `P_Σ(D)`.
example {C : SSet.{u + 1}} (hC : IsProjectivelyGenerated C)
    (hloc : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    ∃ (D : SSet.{u}) (F : (productPreservingPresheaves D : SSet.{u + 1}) ⟶ C),
      categoricalEquivalences F := by
  have := hC.quasicategory
  obtain ⟨S, hS⟩ := hC.exists_generators
  obtain ⟨D, _, F, _, _, _, hF⟩ := hS.exists_equivalence hC.admitsColimits hloc
  exact ⟨D, F, hF⟩

end CompactProjectiveGeneratorsImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.nonempty_iso_op,
  ``HigherToposTheory.AreHomotopic.of_opFunctor_map,
  ``HigherToposTheory.IsLimitDiagram.areHomotopic,
  ``HigherToposTheory.IsColimitDiagram.areHomotopic,
  ``HigherToposTheory.areHomotopic_of_discrete,
  ``HigherToposTheory.IsGeneratedCocompletion.isColimitDiagram_liftCone_comp_of_preserves,
  ``HigherToposTheory.isColimitDiagram_compactTestCone_coproduct,
  ``HigherToposTheory.isColimitDiagram_compactTestCone_of_retract,
  ``HigherToposTheory.IsProjectiveObject.of_retract,
  ``HigherToposTheory.isColimitDiagram_liftCone_comp_of_sifted,
  ``HigherToposTheory.corepresentedPreservesColimits_smallSiftedShapes_iff,
  ``HigherToposTheory.isCompactObject_and_isProjectiveObject_iff_preserves,
  ``HigherToposTheory.isCompactObject_and_isProjectiveObject_iff,
  ``HigherToposTheory.isFullyFaithful_of_isGeneratedUnderColimits,
  ``HigherToposTheory.categoricalEquivalences_of_isGeneratedUnderColimits,
  ``HigherToposTheory.IsGeneratedUnderColimits.exists_retract,
  ``HigherToposTheory.finiteCoproductsOf_coproduct,
  ``HigherToposTheory.exists_smallModel_finiteCoproductsOf,
  ``HigherToposTheory.isFullyFaithful_of_compactProjective,
  ``HigherToposTheory.categoricalEquivalences_iff_compactProjective,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.isEquivalence_of_isSmallModel,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.tfae,
  ``HigherToposTheory.exists_isColimitDiagram_const_onePointSpace,
  ``HigherToposTheory.isProjectivelyGenerated_spaces,
  ``HigherToposTheory.isCompactObject_and_isProjectiveObject_spaces_iff,
  ``HigherToposTheory.exists_productPreservingPresheaves_equivalence_spaces]
