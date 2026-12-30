module

import HigherToposTheory.Chapter6.NToposCoproductStability
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
Examples for `HigherToposTheory.Chapter6.NToposCoproductStability`.

1. For every Grothendieck topology `J` on a small quasicategory `C`, a monomorphism `w : R → j(c)`
   corresponding to a covering sieve is a local equivalence (`isSEquivalence_of_mem`), so
   `SiteSheaves.exists_comp_eq_of_isLocalEquivalence` extends maps from `R` to a sheaf `A` along
   `w`. This is the sheaf condition in the homotopy category, recovered from the general lemma.
2. A locally surjective monomorphism of presheaves satisfies both hypotheses of
   `SiteSheaves.isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt`: truncated
   maps of presheaves are pointwise truncated (`isTruncatedMorphism_functorSpaces_iff_forall`). The criterion then recovers
   `SiteSheaves.IsLocallySurjective.isLocalEquivalence_of_isMonomorphism`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace NToposCoproductStabilityExamples

universe u

/-- Maps from a covering subobject of `j(c)` to a sheaf extend to `j(c)`. -/
example (C : SSet.{u}) [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {R Y : (presheaves C) _⦋0⦌} (w : (presheaves C).Edge R Y)
    (hw : SSet.yonedaEquiv.symm w.edge ∈ SiteSheaves.coveringSubobjectMaps J)
    {A : (presheaves C) _⦋0⦌} (hA : A ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌))
    (ψ : HomotopyCategory.mk R ⟶ HomotopyCategory.mk A) :
    ∃ χ : HomotopyCategory.mk Y ⟶ HomotopyCategory.mk A, homMk w ≫ χ = ψ := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact SiteSheaves.exists_comp_eq_of_isLocalEquivalence w (isSEquivalence_of_mem hw)
    ((SiteSheaves.mem_sheavesOnSite_iff J A).1 hA) ψ

/-- The criterion for local equivalences recovers the case of locally surjective
monomorphisms. -/
example (C : SSet.{u}) [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {P Q : (presheaves C) _⦋0⦌} (φ : (presheaves C).Edge P Q)
    (hs : SiteSheaves.IsLocallySurjective J φ) (hm : IsMonomorphism φ) :
    LocalEquivalences.IsLocalEquivalence (SiteSheaves.coveringSubobjectMaps J)
      (SSet.yonedaEquiv.symm φ.edge) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact SiteSheaves.isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt hs
    fun d _ ↦ (isTruncatedMorphism_functorSpaces_iff_forall (by norm_num) φ).1 hm _

end NToposCoproductStabilityExamples
