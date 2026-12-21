module

public import HigherToposTheory.Chapter5.KappaContinuity

import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Small filtered colimits in large undercategories

[HTT Lemma 5.4.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=460)
with independent universes for the indexing shapes, the ambient
quasicategory, and the regular cardinal.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

universe u v w

-- The shape universe occurs separately in the quantified shape in this definition.
set_option linter.checkUnivs false in
/-- Filtered colimit existence with indexing shapes in `SSet.{v}` and ambient
quasicategory in `SSet.{max u v}`. The lift changes the universe of the shape
while keeping the actual colimit cone in the original ambient simplicial set. -/
def HasKappaFilteredColimitsIn (C : SSet.{max u v}) (κ : Cardinal.{w}) : Prop :=
  C.Quasicategory ∧ κ.IsRegular ∧
    ∀ {I : SSet.{v}}, IsKappaFiltered I κ →
      ∀ p : (SSet.uliftFunctor.{u, v}).obj I ⟶ C,
        ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u, v}).obj I) ⟶ C,
          simplicialRightConeDiagram.app _ ≫ c = p ∧ IsColimitDiagram c

private theorem isKappaFiltered_ulift_of_isKappaFiltered
    {I : SSet.{v}} {κ : Cardinal.{w}} (hI : IsKappaFiltered I κ) :
    IsKappaFiltered ((SSet.uliftFunctor.{u, v}).obj I) κ :=
  (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff I κ).2
      ((isKappaFiltered_iff_shared _ _).1 hI))

/-- Colimits for all filtered diagrams in the ambient universe include colimits
for the diagrams indexed by the lifted smaller shapes. -/
theorem HasKappaFilteredColimits.toHasKappaFilteredColimitsIn
    {C : SSet.{max u v}} {κ : Cardinal.{w}} (hC : HasKappaFilteredColimits C κ) :
    HasKappaFilteredColimitsIn.{u, v, w} C κ :=
  ⟨hC.quasicategory, hC.isRegular,
    fun hI p ↦ hC.exists_colimit (isKappaFiltered_ulift_of_isKappaFiltered hI) p⟩

private def sameUniverseULiftIso (I : SSet.{u}) :
    (SSet.uliftFunctor.{u, u}).obj I ≅ I :=
  NatIso.ofComponents (fun n ↦ (Equiv.ulift : ULift.{u} (I.obj n) ≃ I.obj n).toIso)
    (fun _ ↦ rfl)

/-- With the same universe for shapes and ambient category, the lifted
formulation agrees with the existing filtered-colimit property. -/
theorem hasKappaFilteredColimitsIn_iff_hasKappaFilteredColimits
    {C : SSet.{u}} {κ : Cardinal.{w}} :
    HasKappaFilteredColimitsIn.{u, u, w} C κ ↔ HasKappaFilteredColimits C κ := by
  refine ⟨fun hC ↦ ?_, HasKappaFilteredColimits.toHasKappaFilteredColimitsIn⟩
  obtain ⟨hQuasicategory, hRegular, hColimits⟩ := hC
  let : C.Quasicategory := hQuasicategory
  refine ⟨hQuasicategory, hRegular, fun {I} hI p ↦ ?_⟩
  let e := sameUniverseULiftIso I
  obtain ⟨c, hc, hColimit⟩ := hColimits hI (e.hom ≫ p)
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ c, ?_,
    ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff c).2 hColimit⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, hc, e.inv_hom_id_assoc]

/-- The projection of the original undercategory preserves and reflects
colimiting cones of the lifted filtered shape. -/
theorem isColimitDiagram_iff_simplicialUndercategoryProjection_of_isKappaFiltered
    {K C : SSet.{max u v}} [C.Quasicategory] (p : K ⟶ C)
    {I : SSet.{v}} {κ : Cardinal.{w}} (hI : IsKappaFiltered I κ)
    (c : simplicialRightCone ((SSet.uliftFunctor.{u, v}).obj I) ⟶ simplicialUndercategory p) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ simplicialUndercategoryProjection p) :=
  isColimitDiagram_iff_comp_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection p)
    (isKappaFiltered_ulift_of_isKappaFiltered hI).isWeaklyContractible c

/-- HTT Lemma 5.4.5.14. An undercategory inherits colimits of filtered shapes
from the same small indexing universe as its ambient quasicategory. -/
theorem HasKappaFilteredColimitsIn.simplicialUndercategory
    {K C : SSet.{max u v}} {κ : Cardinal.{w}}
    (hC : HasKappaFilteredColimitsIn.{u, v, w} C κ) (p : K ⟶ C) :
    HasKappaFilteredColimitsIn.{u, v, w} (HigherToposTheory.simplicialUndercategory p) κ := by
  obtain ⟨hQuasicategory, hRegular, hColimits⟩ := hC
  let : C.Quasicategory := hQuasicategory
  refine ⟨quasicategory_simplicialUndercategory p, hRegular, fun {I} hI q ↦ ?_⟩
  let π := simplicialUndercategoryProjection p
  obtain ⟨c, hc, hColimit⟩ := hColimits hI (q ≫ π)
  obtain ⟨d, hd, _, hLift⟩ := exists_colimitDiagram_lift_of_isLeftFibration π
    (isLeftFibration_simplicialUndercategoryProjection p)
    (isKappaFiltered_ulift_of_isKappaFiltered hI).isWeaklyContractible q c hc hColimit
  exact ⟨d, hd, hLift⟩

end HigherToposTheory

end
