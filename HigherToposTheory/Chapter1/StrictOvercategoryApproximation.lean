module

public import HigherToposTheory.Chapter2.StrictSliceComparison
public import HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse

/-!
# When the strict slice approximates the overcategory

[HTT Remark 1.2.9.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=60)
(April 9, 2017, printed p. 42) says that the strict slice is sometimes a good
model for the overcategory, and refers to Lemma 6.1.3.13. In that setting `z`
is a bifibrant object of a simplicial model category. We take the strict slice
over `z` of the full simplicial subcategory of bifibrant objects, and restrict
its nerve comparison `StrictOvercategory.smallSimplicialComparison` to the
bifibrant objects of the induced model slice, the arrows into `z` that are
fibrations. The target is the overcategory `simplicialOvercategory` of
Proposition 1.2.9.2 at the vertex `z` of the nerve of the bifibrant objects.

The restriction followed by the identification with the shared overcategory
is the comparison `BifibrantSliceNerve.comparison` of Lemma 6.1.3.13
(`bifibrantComparison_comp_isoShared`). Hence it is a categorical equivalence
for a simplicial model category, both for small simplicial categories
(`isCategoricalEquivalence_bifibrantComparison`) and with independent universes
for objects, ordinary morphisms and mapping simplices
(`isCategoricalEquivalence_bifibrantComparisonInObjectUniverse`).
-/

public section

open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.EnrichedOver (Fibers)
open scoped Simplicial

universe u v h

namespace HigherToposTheory

noncomputable section

namespace StrictOvercategory

section Small

variable {C : SmallSimplicialCategory.{u}} [ModelCategory (ForgetEnrichment SSet.{u} C)]

/-- The strict slice of the bifibrant objects over `z`, enriched by the strict
fibers of the mapping simplicial sets. -/
abbrev bifibrantStrictSlice (z : DerivedQuillenAdjunction.bifibrant C) :
    SmallSimplicialCategory.{u} :=
  letI := (Fibers.ofHasPullbacks SSet.{u} (ForgetEnrichment.of SSet.{u} z)).enrichment
  EnrichedCat.of SSet.{u} (Over (ForgetEnrichment.of SSet.{u} z))

/-- The inclusion of the bifibrant objects of the induced model slice into the
strict slice. -/
def bifibrantSliceInclusion (z : DerivedQuillenAdjunction.bifibrant C) :
    BifibrantSliceNerve.fibratingSlice z ⟶ bifibrantStrictSlice z :=
  BifibrantSliceNerve.sliceInclusion z

/-- The inclusion keeps the structure arrow of a bifibrant slice object. -/
theorem bifibrantSliceInclusion_obj_ofFibration {x z : DerivedQuillenAdjunction.bifibrant C}
    (f : ForgetEnrichment.of SSet.{u} x ⟶ ForgetEnrichment.of SSet.{u} z)
    (hf : Fibration ((DerivedQuillenAdjunction.bifibrantInclusion C).forget.map f)) :
    (bifibrantSliceInclusion z).obj (BifibrantSliceNerve.ofFibration f hf) = Over.mk f := by
  change (BifibrantSliceNerve.ofFibration f hf).val = Over.mk f
  rfl

/-- Forgetting the structure arrows after the inclusion is the domain projection
of the bifibrant slice. -/
theorem bifibrantSliceInclusion_comp_forget (z : DerivedQuillenAdjunction.bifibrant C) :
    bifibrantSliceInclusion z ≫
        ((Fibers.ofHasPullbacks SSet.{u} (ForgetEnrichment.of SSet.{u} z)).forget :
          bifibrantStrictSlice z ⟶ DerivedQuillenAdjunction.bifibrant C) =
      BifibrantSliceNerve.projection z := by
  unfold bifibrantSliceInclusion BifibrantSliceNerve.projection
  rfl

/-- The strict slice comparison restricted to the bifibrant objects of the
induced model slice. Its target is the Book overcategory of the nerve. -/
abbrev bifibrantComparison (z : DerivedQuillenAdjunction.bifibrant C) :
    simplicialNerveFunctor.obj (BifibrantSliceNerve.fibratingSlice z) ⟶
      simplicialOvercategory (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z)) :=
  simplicialNerveFunctor.map (bifibrantSliceInclusion z) ≫ smallSimplicialComparison z

/-- After the identification of the Book and shared overcategories, the
restricted strict slice comparison is the comparison of Lemma 6.1.3.13. -/
theorem bifibrantComparison_comp_isoShared (z : DerivedQuillenAdjunction.bifibrant C) :
    bifibrantComparison z ≫ (simplicialOvercategoryIsoShared
        (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))).hom =
      BifibrantSliceNerve.comparison z := by
  let e := simplicialOvercategoryIsoShared
    (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))
  change (simplicialNerveFunctor.map (bifibrantSliceInclusion z) ≫
      (BifibrantSliceNerve.strictComparison z ≫ e.inv)) ≫ e.hom =
    simplicialNerveFunctor.map (BifibrantSliceNerve.sliceInclusion z) ≫
      BifibrantSliceNerve.strictComparison z
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))))

/-- The restricted strict slice comparison is a categorical equivalence exactly
when the comparison of Lemma 6.1.3.13 is one. -/
theorem isCategoricalEquivalence_bifibrantComparison_iff
    (z : DerivedQuillenAdjunction.bifibrant C) :
    SimplicialMap.IsCategoricalEquivalence (bifibrantComparison z) ↔
      SimplicialMap.IsCategoricalEquivalence (BifibrantSliceNerve.comparison z) := by
  rw [← bifibrantComparison_comp_isoShared]
  let e := simplicialOvercategoryIsoShared
    (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))
  exact ⟨fun hf ↦ hf.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom),
    fun hf ↦ (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).of_postcomp hf⟩

/-- HTT Remark 1.2.9.1, through Lemma 6.1.3.13. Over a bifibrant object of a
simplicial model category, the nerve of the strict slice on the bifibrant
objects of the induced model slice is categorically equivalent to the
overcategory of the nerve of the bifibrant objects, by the strict slice
comparison. -/
theorem isCategoricalEquivalence_bifibrantComparison (M : SimplicialModelHomAxiom C)
    (z : DerivedQuillenAdjunction.bifibrant C) :
    SimplicialMap.IsCategoricalEquivalence (bifibrantComparison z) :=
  (isCategoricalEquivalence_bifibrantComparison_iff z).2
    (BifibrantSliceNerve.categoricalEquivalence M z)

end Small

section ObjectUniverse

attribute [local instance] BifibrantSliceNerve.liftedModelCategory

variable (D : Type v) [Category.{h} D] [EnrichedOrdinaryCategory SSet.{u} D] [ModelCategory D]

/-- HTT Remark 1.2.9.1, through Lemma 6.1.3.13, with independent universes for
objects, ordinary morphisms and mapping simplices. The strict slice comparison
of the common-universe presentation, restricted to the bifibrant objects of the
induced model slice, is a categorical equivalence. -/
theorem isCategoricalEquivalence_bifibrantComparisonInObjectUniverse
    (hD : IsSimplicialModelCategory.{u} D) (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    SimplicialMap.IsCategoricalEquivalence
      (bifibrantComparison (BifibrantSliceNerve.liftedApex D z hz)) :=
  (isCategoricalEquivalence_bifibrantComparison_iff _).2
    (BifibrantSliceNerve.categoricalEquivalenceInObjectUniverse D hD z hz)

end ObjectUniverse

end StrictOvercategory

end

end HigherToposTheory
