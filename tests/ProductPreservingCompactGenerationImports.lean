module

import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter5.SmallProjectiveObjects

/-!
Narrow-import witnesses for HTT Propositions 5.5.8.10 (6) and 5.5.8.25 and Definitions 5.5.7.1 and
5.5.8.18.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace ProductPreservingCompactGenerationImportTests

-- Proposition 5.5.8.25 with projective objects as printed in Definition 5.5.8.18: each generator
-- corepresents a functor to the small spaces.
example {C : SSet.{u + 1}} (hC : IsProjectivelyGenerated C)
    (h : ∀ x : C _⦋0⦌, IsProjectiveObject x → ∃ e : C ⟶ spaces.{u},
      IsCorepresentedInSmallSpaces x e) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C ∧
      IsIndKappaAccessible.{u} C Cardinal.aleph0.{u} := by
  have := hC.quasicategory
  obtain ⟨S, hS⟩ := hC.exists_generators
  exact isKappaCompactlyGeneratedQuasicategory_iff_isIndKappaAccessible.1
    (hS.isCompactlyGeneratedQuasicategory hC.admitsColimits fun x y hx ↦
      (exists_isCorepresentedInSmallSpaces_iff x).1 (h x (hS.isProjectiveObject x hx)) y)

-- The mapping spaces of `P_Σ(A)` are essentially small.
example {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsKappaSmallCoproducts A Cardinal.aleph0.{u})
    (x y : (productPreservingPresheaves A : SSet.{u + 1}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) :=
  (isCompactlyGeneratedQuasicategory_productPreservingPresheaves hA).1.1.1 x y

end ProductPreservingCompactGenerationImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.isEssentiallySmallSpace_vertexEquiv_of_iso,
  ``HigherToposTheory.isEssentiallySmallSpace_rightMappingSpace_op_iff,
  ``HigherToposTheory.isEssentiallySmallSpace_rightMappingSpace_colimitConeApex,
  ``HigherToposTheory.IsGeneratedUnderColimits.isLocallySmallQuasicategory,
  ``HigherToposTheory.IsCorepresentedInSmallSpaces.isColimitDiagram_compactTestCone_iff,
  ``HigherToposTheory.isProjectiveObject_and_isEssentiallySmallSpace_iff,
  ``HigherToposTheory.isKappaCompactlyGeneratedQuasicategory_printedPresheaves,
  ``HigherToposTheory.isKappaCompactlyGeneratedQuasicategory_productPreservingPresheaves,
  ``HigherToposTheory.isIndKappaAccessible_productPreservingPresheaves,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.isLocallySmallQuasicategory,
  ``IsSetOfCompactProjectiveGenerators.exists_equivalence_of_isEssentiallySmallSpace,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.isIndKappaAccessible_aleph0,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.isCompactlyGeneratedQuasicategory_iff,
  ``HigherToposTheory.IsSetOfCompactProjectiveGenerators.tfae_of_isEssentiallySmallSpace]
