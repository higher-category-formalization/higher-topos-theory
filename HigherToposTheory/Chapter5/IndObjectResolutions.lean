module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices

/-!
# Product-preserving presheaves as geometric realizations of Ind-objects

[HTT Lemma 5.5.8.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=527), April 2017, printed
p. 509.

Let `C` be a small ∞-category with finite coproducts.

* `isFilteredColimitOfRepresentables_iff_isIndObject`: the small filtered colimits of representable
  presheaves are exactly the objects of `Ind(C)`. This holds for every small ∞-category. It is the
  equivalence of (1) and (2) in HTT Corollary 5.3.5.4, for the cardinal `ℵ₀`.
* `productPreservingPresheafObjects_iff_exists_simplicialIndObject`: a presheaf belongs to `P_Σ(C)`
  exactly when it is the colimit in `P(C)` of a simplicial object `N(Δ)ᵒᵖ ⟶ Ind(C)`.

For the first statement, a filtered colimit of Ind-objects is an Ind-object (HTT Proposition
5.3.5.3). Conversely, every presheaf `F` is the colimit of the representable presheaves over it,
and the index of this colimit is filtered when `F` is an Ind-object. The second statement then
follows from `productPreservingPresheafObjects_iff_exists_simplicialResolution`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- A presheaf on a small ∞-category is a small filtered colimit of representable presheaves if and
only if it is an object of `Ind(C)`, that is, its right fibration has a filtered total space. -/
theorem isFilteredColimitOfRepresentables_iff_isIndObject (x : (printedPresheaves C) _⦋0⦌) :
    IsFilteredColimitOfRepresentables C x ↔ IsIndObject C Cardinal.aleph0.{u} x := by
  constructor
  · rintro ⟨K, d, q, _, hK, hq, hd, rfl⟩
    refine isIndObject_colimitApex hK q hq fun k ↦ ?_
    rw [hd]
    exact (mem_indObjects_obj_zero _ _ _).1
      (range_printedYonedaEmbedding_le_indObjects C Cardinal.isRegular_aleph0 _
        ⟨d.app (op ⦋0⦌) k, rfl⟩)
  · intro hx
    exact ⟨_, _, printedYonedaDensityCone C x, printedYonedaDensityIndex_degreewiseSmall C x,
      (isKappaFiltered_printedYonedaDensityIndex_iff x).2 hx,
      isColimitDiagram_printedYonedaDensityCone C x, printedYonedaDensityCone_diagram C x,
      (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C x)).trans
        (SSet.yonedaEquiv_const x)⟩

/-- **HTT Lemma 5.5.8.14.** Let `C` be a small ∞-category with finite coproducts. A presheaf `x` on
`C` belongs to `P_Σ(C)` if and only if there is a simplicial object `U : N(Δ)ᵒᵖ ⟶ Ind(C)` whose
colimit in the presheaves on `C` is `x`. -/
theorem productPreservingPresheafObjects_iff_exists_simplicialIndObject
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) (x : (printedPresheaves C) _⦋0⦌) :
    productPreservingPresheafObjects C (HomotopyCategory.mk x) ↔
      ∃ (U : (simplexCategoryNerve.{u + 1}).op ⟶
          (indObjects C Cardinal.aleph0.{u} : SSet.{u + 1}))
        (q : simplicialRightCone (simplexCategoryNerve.{u + 1}).op ⟶ printedPresheaves C),
        simplicialRightConeDiagram.app _ ≫ q = U ≫ (indObjects C Cardinal.aleph0.{u}).ι ∧
          IsColimitDiagram q ∧ colimitConeApex q = x := by
  refine (productPreservingPresheafObjects_iff_exists_simplicialResolution hC x).trans ⟨?_, ?_⟩
  · rintro ⟨q, hq, hx, h⟩
    refine ⟨Subcomplex.lift (simplicialRightConeDiagram.app _ ≫ q)
      (range_le_fullSubcategory_of_vertices _ _ fun n ↦ ?_), q,
        (Subcomplex.lift_ι _ _).symm, hq, hx⟩
    exact (isFilteredColimitOfRepresentables_iff_isIndObject _).1 (h n)
  · rintro ⟨U, q, hU, hq, hx⟩
    refine ⟨q, hq, hx, fun n ↦ (isFilteredColimitOfRepresentables_iff_isIndObject _).2 ?_⟩
    rw [hU]
    exact (mem_indObjects_obj_zero _ _ _).1 (U.app (op ⦋0⦌) n).property

end

end HigherToposTheory
