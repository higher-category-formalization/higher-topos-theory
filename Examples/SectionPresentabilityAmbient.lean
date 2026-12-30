module

import HigherToposTheory.Chapter5.SectionPresentabilityAmbient
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal

/-!
# Examples for HTT Proposition 5.5.3.17 at the universe of `Pr^R`

The presheaf ∞-category `𝒫(A) = PresheafAmbient.presheaves.{u, u + 2} A` of a small simplicial
set `A` is a presentable quasicategory in `SSet.{u + 2}`, the universe of `Pr^R` (HTT
Remark 5.5.3.7). For small sets `S`, `T` of arrows of `𝒫(A)`:

1. **HTT Lemma 5.5.4.17.** The localization `L : 𝒫(A) ⟶ S⁻¹𝒫(A)` is left adjoint to the
   inclusion `ι`. The objects `d` of `S⁻¹𝒫(A)` with `ι d` local for `T` form a strongly reflective
   subcategory of `S⁻¹𝒫(A)`, and this subcategory is again local for a small set of arrows.
2. **HTT Lemma 5.5.4.18.** For a small family `T i`, the objects local for every `T i` form a
   strongly reflective subcategory of `𝒫(A)`.
3. **HTT Theorem 5.5.3.18** from HTT Proposition 5.5.3.3(1) and HTT Corollary 5.4.7.17 at the
   universe of `Pr^R`.
-/

open CategoryTheory Limits SSet
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u

namespace HigherToposTheory.SectionPresentabilityAmbientExamples

noncomputable section

/-- HTT Lemma 5.5.4.17 in `SSet.{u + 2}`: the inverse image of a strongly reflective subcategory
of `𝒫(A)` along the inclusion of the `S`-local presheaves, followed by the converse of HTT
Proposition 5.5.4.15. -/
example (A : SSet.{u})
    (S T : Set ((Δ[1] : SSet.{u + 2}) ⟶ PresheafAmbient.presheaves.{u, u + 2} A))
    [Small.{u} S] [Small.{u} T] :
    IsStronglyReflectiveSubcategory.{u, u + 2}
        ((localObjects T).inverseImage (mapHomotopyCategory (localSubcategory S).ι)) ∧
      ∃ U : Set ((Δ[1] : SSet.{u + 2}) ⟶ (localSubcategory S : SSet.{u + 2})), Small.{u} U ∧
        (localObjects T).inverseImage (mapHomotopyCategory (localSubcategory S).ι) =
          localObjects U := by
  have hC :=
    PresheafPresentabilityUniversal.isPresentableQuasicategory_ambientPresheaves.{u, u + 2} A
  obtain ⟨-, hD, L, hL, -⟩ := exists_smallSetLocalization.{u, u + 2} (S := S) hC
  have hT := isStronglyReflectiveSubcategory_localObjects.{u, u + 2} hC T
  have h := hT.inverseImage_rightAdjoint_ambient.{u, u + 2} hC hD hL
  exact ⟨h, IsStronglyReflectiveSubcategory.exists_small_isLocal_ambient.{u, u + 2} hD h⟩

/-- HTT Lemma 5.5.4.18 in `SSet.{u + 2}`: a small intersection of strongly reflective
subcategories of `𝒫(A)`. -/
example (A : SSet.{u})
    (T : ℕ → Set ((Δ[1] : SSet.{u + 2}) ⟶ PresheafAmbient.presheaves.{u, u + 2} A))
    [∀ n, Small.{u} (T n)] :
    IsStronglyReflectiveSubcategory.{u, u + 2} (fun x ↦ ∀ n, localObjects (T n) x) := by
  have hC :=
    PresheafPresentabilityUniversal.isPresentableQuasicategory_ambientPresheaves.{u, u + 2} A
  exact IsStronglyReflectiveSubcategory.iInf_ambient.{u, 0, u + 2} hC _
    fun n ↦ isStronglyReflectiveSubcategory_localObjects.{u, u + 2} hC (T n)

/-- HTT Theorem 5.5.3.18 from HTT Proposition 5.5.3.3(1) and HTT Corollary 5.4.7.17 at the
universe of `Pr^R`: every small diagram in `Pr^R` has a limit cone in `Ĉat∞` lying in `Pr^R`. -/
example (h3 : PresentableFibrationClassification.{u})
    (h : AmbientAccessibleSectionsStatement.{u, u + 2}) :
    IsClosedUnderSmallLimitDiagrams prR.{u} :=
  prR_isClosedUnderSmallLimitDiagrams_of_ambientAccessibleSections h3 h

end

end HigherToposTheory.SectionPresentabilityAmbientExamples
