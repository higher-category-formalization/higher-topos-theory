module

import all Examples.HomotopyCategorySheaves
import HigherToposTheory.Chapter7.DiscreteLocalizationTest
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# A discrete arrow separating the two points of the interval

On the walking arrow, take the topology in which `0 ⟶ 1` covers `1`. Evaluation at `0` inverts
the entire sheaf class. Some discrete monomorphism in the small test for this localization
fails to become an equivalence at `1`. We use the calculation of the two points in
`Examples.HomotopyCategorySheaves`.
-/

open CategoryTheory SSet
open HigherToposTheory.CoveringSievePlus (restrict)
open HigherToposTheory.HomotopyCategorySheaves
open HigherToposTheory.Examples.HomotopyCategorySheaves
open scoped Simplicial

namespace HigherToposTheory.Examples.DiscreteLocalizationTest

local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

/-- Some monomorphism between discrete presheaves is inverted by sheafification and by
evaluation at `0`, while its image at `1` is not an equivalence. -/
theorem interval_discrete_generator :
    ∃ w : (Δ[1] : SSet.{1}) ⟶ presheaves (nerve (Fin 2)),
      IsMonomorphism (edgeOfMap w) ∧ IsTruncatedObject 0 (edgeVertex w 0) ∧
      IsTruncatedObject 0 (edgeVertex w 1) ∧ w ∈ sheafClass (topology zeroClass) ∧
      w ∈ invertedArrows (restrict (pointAt (vertex 0))) ∧
      w ∉ invertedArrows (restrict (pointAt (vertex 1))) := by
  let J := topology zeroClass
  obtain ⟨L, adj, hTop⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
  have hL : IsTopologicalLocalization.{1, 0} L :=
    ⟨isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ adj, hTop⟩
  obtain ⟨S, -, hSL, hdisc, htest⟩ := hL.exists_small_discrete_monomorphisms
  have hY : IsInfinityTopos.{0, 1} (presheaves (Δ[0] : SSet.{0})) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  have hJ : invertedArrows L = sheafClass J :=
    invertedArrows_sheafification_eq_stronglySaturatedClosure J adj
  have point (i : Fin 2) :
      S ⊆ invertedArrows (restrict (pointAt (vertex i))) ↔ IsRetractOf zeroClass (vertex i) := by
    obtain ⟨p, hp, -⟩ := exists_restrict_rightAdjoint (pointAt (vertex i))
    refine (htest hY hp (isLeftExact_restrict _)).symm.trans ?_
    rw [hJ, sheafClass_subset_invertedArrows_iff_range_le J hp]
    exact range_le_sheavesOnSite_topology_iff zeroClass (vertex i) hp
  obtain ⟨w, hw, h₁⟩ := Set.not_subset.mp (mt (point 1).1 not_isRetractOf_one)
  obtain ⟨hm, hs, ht⟩ := hdisc w hw
  exact ⟨w, hm, hs, ht, hJ.le (hSL hw), (point 0).2 isRetractOf_zero hw, h₁⟩

end HigherToposTheory.Examples.DiscreteLocalizationTest
