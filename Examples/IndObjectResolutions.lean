module

import HigherToposTheory.Chapter5.IndObjectResolutions
import HigherToposTheory.Chapter5.PresheafSimplicialResolution
import all Examples.KappaSmallColimits
import all Examples.ProductPreservingPresheaves

/-!
Examples for HTT Lemma 5.5.8.14: the hypotheses matter.

1. The hypothesis that `C` has finite coproducts cannot be dropped. If `C` is empty, then the unique
   presheaf on `C` belongs to `P_Σ(C)`, but `Ind(C)` is empty, so there is no simplicial object of
   `Ind(C)`.
2. The simplicial object has to take values in `Ind(C)`. The constant presheaf at the empty space on
   the point `Δ⁰` is the colimit of a simplicial presheaf by HTT Lemma 5.5.8.13, but it is not the
   colimit of a simplicial object of `Ind(Δ⁰)`.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace IndObjectResolutionsExamples

noncomputable section

/-- The empty ∞-category. -/
abbrev emptyCategory : SSet.{u} := nerve (Discrete PEmpty.{u + 1})

theorem isEmpty_lift_vertex : IsEmpty (((SSet.uliftFunctor.{u + 1, u}).obj emptyCategory) _⦋0⦌) :=
  ⟨fun z ↦ (nerveEquiv z.down).as.elim⟩

/-- The empty ∞-category has no Ind-objects: a filtered simplicial set is not empty. -/
theorem not_isIndObject_emptyCategory (x : (printedPresheaves emptyCategory.{u}) _⦋0⦌) :
    ¬ IsIndObject emptyCategory Cardinal.aleph0.{u} x := fun h ↦ by
  obtain ⟨K, d, _, _, hK, _⟩ := (isFilteredColimitOfRepresentables_iff_isIndObject x).2 h
  have : IsEmpty (nerve (Discrete PEmpty.{u + 2})).N := ⟨fun s ↦ (s.simplex.obj 0).as.elim⟩
  obtain ⟨g, _⟩ := hK.2.2 (hasCardinalLT_of_finite _ _ le_rfl) (isInitialNerveDiscretePEmpty.to K)
  exact isEmpty_lift_vertex.false (d.app (op ⦋0⦌) (colimitConeApex g))

/-- Every presheaf on the empty ∞-category preserves finite products, since there are no product
cones in the empty ∞-category. -/
theorem productPreservingPresheafObjects_emptyCategory
    (x : (printedPresheaves emptyCategory.{u}) _⦋0⦌) :
    productPreservingPresheafObjects emptyCategory (HomotopyCategory.mk x) := fun A _ q _ ↦
  (isEmpty_lift_vertex.false ⟨SSet.opObjEquiv (SSet.yonedaEquiv
    (simplicialJoinInl Δ[0] (nerve (Discrete A)) ≫ q)).down⟩).elim

/-- Without finite coproducts in `C`, the implication (1) ⇒ (2) of HTT Lemma 5.5.8.14 fails. -/
theorem exists_productPreserving_without_simplicialIndObject :
    ∃ x : (printedPresheaves emptyCategory.{u}) _⦋0⦌,
      productPreservingPresheafObjects emptyCategory (HomotopyCategory.mk x) ∧
        IsEmpty ((simplexCategoryNerve.{u + 1}).op ⟶
          (indObjects emptyCategory Cardinal.aleph0.{u} : SSet.{u + 1})) := by
  refine ⟨functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 1}))),
    productPreservingPresheafObjects_emptyCategory _, ⟨fun U ↦ ?_⟩⟩
  exact not_isIndObject_emptyCategory _ ((mem_indObjects_obj_zero _ _ _).1
    (U.app (op ⦋0⦌) (PresheafSimplicialResolution.degreeVertex 0)).property)

/-- The constant presheaf at the empty space on the point is the colimit of a simplicial presheaf,
but not of a simplicial object of `Ind(Δ⁰)`. -/
theorem exists_simplicialPresheaf_not_simplicialIndObject :
    ∃ x : (printedPresheaves (Δ[0] : SSet.{u})) _⦋0⦌,
      (∃ q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves Δ[0],
        IsColimitDiagram q ∧ colimitConeApex q = x) ∧
      ¬ ∃ (U : (simplexCategoryNerve.{u + 1}).op ⟶
          (indObjects Δ[0] Cardinal.aleph0.{u} : SSet.{u + 1}))
        (q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves Δ[0]),
        simplicialRightConeDiagram.app _ ≫ q = U ≫ (indObjects Δ[0] Cardinal.aleph0.{u}).ι ∧
          IsColimitDiagram q ∧ colimitConeApex q = x := by
  let F : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op ⟶ spaces.{u} :=
    SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 1}))
  refine ⟨functionSpaceVertexEquiv _ _ F, ?_, fun h ↦ ?_⟩
  · obtain ⟨r⟩ := PresheafSimplicialResolution.exists_printedPresheaf_simplicialResolution _
      (functionSpaceVertexEquiv _ _ F)
    exact ⟨r.cone, r.isColimit,
      (congrArg SSet.yonedaEquiv r.apex).trans (SSet.yonedaEquiv_const _)⟩
  · have hF := (productPreservingPresheafObjects_iff_exists_simplicialIndObject
      (KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero _) _).2 h
    have hT : Limits.IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op) :=
      (isTerminalOpOfIsTerminal stdSimplex.isTerminalObj₀).isTerminalObj SSet.uliftFunctor
    exact ProductPreservingPresheavesExamples.not_preservesFiniteProductCones_const_empty
      (ProductPreservingPresheavesExamples.isFinal_of_isTerminal hT
        ((hT.from Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((productPreservingPresheafObjects_mk F).1 hF)

end

end IndObjectResolutionsExamples
