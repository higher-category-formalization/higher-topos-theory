module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.CurryUnits
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.ReconstructFamily

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (fixedSourceArrows fixedSourceArrowsTarget)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

/-- Decode the glued unit arrows and retain the complete prescribed family.
The same assembly works in every degree once the endpoint families and
the source-fixed arrow fill have been supplied. -/
theorem assemblePairedFamily {C D A K : SSet.{u}} [C.Quasicategory]
    (j : A ⟶ K) (hVerts : Function.Surjective (j.app (op ⦋0⦌)))
    (b : A ⟶ Paired C D) (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) (hl : j ≫ l = b ≫ leftEndpoint C D)
    (hr : j ≫ r = b ≫ rightEndpoint C D)
    (v : T K ⟶ fixedSourceArrows (identityFunctorVertex C))
    (ht : v ≫ fixedSourceArrowsTarget (identityFunctorVertex C) = curry (composite l r))
    (hv : Tmap j ≫ v = unitArrowOfFamily (familyOfPairedMap b)) :
    ∃ q : Families C D K, q.IsPointwiseUnit ∧ q.left = l ∧ q.right = r ∧
      q.restrict j = familyOfPairedMap b := by
  let q : Families C D K := ⟨l, r, decodeUnitArrow l r v ht⟩
  have hq : q.restrict j = familyOfPairedMap b := by
    apply Families.ext_of_unitArrows hl hr
    rw [unitArrowOfFamily_restrict]
    have he : unitArrowOfFamily q = v := unitArrow_decode l r v ht
    rw [he, hv]
  refine ⟨q, pointwiseUnit_of_restrict_surjective q j hVerts ?_, rfl, rfl, hq⟩
  rw [hq]
  exact familyOfPairedMap_isPointwiseUnit b

end HigherToposTheory.AdjointFunctorCategories
